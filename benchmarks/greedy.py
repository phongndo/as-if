"""Wire format and independent trajectory checks for the SmolLM2 experiment."""

import struct
import subprocess
from contextlib import contextmanager
from dataclasses import dataclass

from llama import BIN, MODEL
from matrix import greedy
from trial import digest

VOCAB = 49152
STRIDE = VOCAB * 4
EOG = {0, 2, 4}
PLAIN = "greedy-plain"
IMAGES = ("greedy", "greedy-alt")
SERIAL = ("S", "-", 1)
STOCK = ("0", "-", 1)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def words(tokens):
    return struct.pack(f"<{len(tokens)}I", *tokens)


def encode(prompt):
    kind, text = prompt
    return words(text) if kind == 2 else text.encode("utf-8")


def source(prompt, limit):
    return words([prompt[0], limit]) + encode(prompt)


def command(prompt, arm, limit, audit=False, guesses=()):
    mode, method, width = arm
    body = encode(prompt)
    length = len(body) // 4 if prompt[0] == 2 else len(body)
    return (
        words(
            [
                prompt[0],
                ord(mode),
                ord(method),
                width,
                limit,
                int(audit),
                length,
                len(guesses),
            ]
        )
        + body
        + words(guesses)
    )


def state_size(count):
    return 752 + 23052 * count


def check_state(kv, count):
    """Inspect all fields of this pin's single-sequence f16 KV serialization."""
    require(len(kv) == state_size(count), "unexpected KV size")
    require(struct.unpack_from("<4I", kv) == (0xAF143CD8, 0, 1, count), "KV header")
    at = 16
    for i in range(count):
        require(
            struct.unpack_from("<3I", kv, at) == (i, 1, 0), "KV position or sequence"
        )
        at += 12
    require(struct.unpack_from("<4I", kv, at) == (0, 30, 0, 0), "KV configuration")
    at += 16
    for _ in range(60):
        require(struct.unpack_from("<IQ", kv, at) == (1, 384), "KV type or row size")
        at += 12 + count * 384
    require(at == len(kv), "KV trailer")


def lookup(history, suffix, sizes):
    """Match token tuples directly, independent of the packed-key implementation."""
    for size in sizes:
        if len(history) <= size:
            continue
        pattern = suffix[-size:]
        hits = [
            j for j in range(size, len(history)) if history[j - size : j] == pattern
        ]
        if hits:
            return hits[-1], size
    return None, None


def simple(history, n, m):
    """Pinned ngram-simple excludes start 0 and needs at least n draft IDs."""
    committed = len(history) - 1
    if committed <= n + m + 1:
        return ()
    for start in reversed(range(1, committed - n)):
        if history[start : start + n] == history[-n:]:
            draft = history[start + n : min(start + n + m, committed)]
            return draft if len(draft) >= n else ()
    return ()


def propose(history, method, limit):
    if method == "-" or not limit or history[-1] in EOG:
        return ()
    if method == "N":
        return simple(history, 12, 48)[:limit]
    if method == "n":
        return simple(history, 2, 5)[:limit]
    if method == "B":
        return (history[-1],) * limit
    if method == "I":
        draft = ()
        for _ in range(limit):
            j, _ = lookup(history, history + draft, (4, 3, 2))
            if j is None:
                break
            draft += (history[j],)
        return draft
    require(method in ("L", "A"), "unknown lookup policy")
    j, size = lookup(history, history, (4, 3, 2))
    if j is None:
        return ()
    if method == "A":
        # Extend the latest match only. An older, longer match is not selected.
        size = max(i for i in range(size, j + 1) if history[j - i : j] == history[-i:])
        limit = min(limit, 2 if size == 2 else 5 if size < 5 else 8 if size < 8 else 11)
    pattern = history[j:]
    return (pattern * limit)[:limit]


def schedule(prompt_ids, generated, arm, limit, guesses=()):
    """Reconstruct what an online proposer can see at every commitment."""
    _, method, width = arm
    history, generated = tuple(prompt_ids), tuple(generated)
    require(
        0 <= len(generated) <= limit <= 128 and 0 < len(history) <= 128,
        "generation bounds",
    )
    require(all(0 <= t < VOCAB for t in history + generated), "token out of range")
    require(not EOG.intersection(generated[:-1]), "continued past an EOG")
    require(
        len(generated) == limit or (generated and generated[-1] in EOG), "early stop"
    )
    trace, pos = [], 0
    while pos < len(generated):
        first = generated[pos : pos + 1]
        room = min(width - 1, limit - pos - 1)
        if method == "F":
            offered = first + (tuple(guesses)[:room] if not pos else ())
        else:
            offered = first + propose(history + first, method, room)
        kept = 0
        for a, b in zip(offered, generated[pos:]):
            if a != b:
                break
            kept += 1
            if a in EOG:
                break
        require(
            1 <= kept <= len(offered) <= min(width, limit - pos), "bad commit count"
        )
        history += offered[:kept]
        pos += kept
        trace.append((offered, kept))
    return tuple(trace)


def coverage(prefix, mode, trace):
    # Full state after each forward call. For partial acceptance, two
    # further comparisons at the cutoff: actual trim and reference restore.
    sizes = list(range(1, prefix + 1)) if mode == "S" else [prefix]
    total, restored, at = prefix, 0, prefix
    for offered, kept in trace:
        sizes.append(at + len(offered))
        total += len(offered)
        at += kept
        if len(offered) != kept:
            sizes.extend([at, at])
            restored += 1
    return total, sum(map(state_size, sizes)), len(sizes), restored


@dataclass(frozen=True)
class Response:
    request_ns: int
    generation_ns: int
    prefill_ns: int
    wait_ns: int
    checks: tuple
    trace: tuple
    prefix: tuple
    generated: tuple
    stopped: int
    payload: bytes

    @property
    def logit_bytes(self):
        start = 4 * (len(self.prefix) + len(self.generated))
        return memoryview(self.payload)[
            start : start + (len(self.generated) + 1) * STRIDE
        ]

    @property
    def kv(self):
        count = len(self.prefix) + len(self.generated)
        at = 4 * count + (len(self.generated) + 1) * STRIDE
        return memoryview(self.payload)[at : at + state_size(count)]

    @property
    def text(self):
        n = len(self.prefix) + len(self.generated)
        return self.payload[
            4 * n + (len(self.generated) + 1) * STRIDE + state_size(n) :
        ]

    def observation(self):
        return (
            words([len(self.prefix), len(self.generated), self.stopped]) + self.payload
        )

    def fingerprint(self):
        return {
            "prompt": self.prefix,
            "generated": self.generated,
            "stopped": self.stopped,
            "logits": digest(self.logit_bytes),
            "state": digest(self.kv),
            "text": digest(self.text),
            "observation": digest(self.observation()),
        }

    def check(self, prompt, arm, limit, audit, guesses, reference):
        require(
            self.request_ns >= self.generation_ns + self.prefill_ns
            and self.prefill_ns > 0
            and (self.generation_ns > 0 or not limit),
            "bad clock values",
        )
        if prompt[0] == 2:
            require(self.prefix == tuple(prompt[1]), "different input IDs")
        require(
            self.stopped == int(bool(self.generated) and self.generated[-1] in EOG),
            "wrong termination",
        )
        require(
            self.trace == schedule(self.prefix, self.generated, arm, limit, guesses),
            "proposals or cutoff disagree with independent replay",
        )
        want = coverage(len(self.prefix), arm[0], self.trace) if audit else (0,) * 4
        require(self.checks == want, "unexpected shadow coverage")
        check_state(self.kv, len(self.prefix) + len(self.generated))
        if reference is None:
            choices = tuple(greedy(self.logit_bytes))[:-1]
            require(
                choices == self.generated,
                "score rows do not generate the reported tokens",
            )
        else:
            require(self.prefix == reference.prefix, "prompt changed")
            require(self.generated == reference.generated, "greedy token changed")
            require(self.stopped == reference.stopped, "stop status changed")
            if self.payload != reference.payload:
                for label in ("logit_bytes", "kv", "text"):
                    if getattr(self, label) != getattr(reference, label):
                        raise ValueError(f"changed {label}")
                raise ValueError("different payload")


@contextmanager
def driver(image, cpu, *, team=None):
    args = ["taskset", "-c", str(cpu), BIN / image, MODEL, str(cpu)]
    if team is not None:
        args.append(str(team.count))
    with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        stdin, stdout = proc.stdin, proc.stdout
        assert stdin is not None and stdout is not None

        def read(n):
            data = stdout.read(n)
            require(len(data) == n, f"{image}: truncated output, status {proc.poll()}")
            return data

        def run(prompt, arm, limit, *, audit=False, guesses=(), reference=None):
            data = command(prompt, arm, limit, audit, guesses)
            stdin.write(data)
            stdin.flush()
            h = struct.unpack("<8Q6I", read(88))
            prefix, size, calls, stopped, kv_bytes, chars = h[8:]
            require(
                1 <= prefix <= 128
                and calls <= size <= limit <= 128
                and 0 <= stopped <= 1
                and chars <= 16384
                and kv_bytes == state_size(prefix + size),
                "bad response header",
            )
            if team is not None:
                team.observe(read, proc.pid, h[0], h[3])
            trace = []
            for _ in range(calls):
                n, kept = struct.unpack("<2I", read(8))
                require(1 <= kept <= n <= 128, "bad proposal lengths")
                trace.append((struct.unpack(f"<{n}I", read(4 * n)), kept))
            payload = read(4 * (prefix + size) + (1 + size) * STRIDE + kv_bytes + chars)
            tokens = struct.unpack_from(f"<{prefix + size}I", payload)
            reply = Response(
                *h[:4],
                h[4:8],
                tuple(trace),
                tokens[:prefix],
                tokens[prefix:],
                stopped,
                payload,
            )
            reply.check(prompt, arm, limit, audit, guesses, reference)
            return reply

        try:
            require(
                read(VOCAB) == bytes(i in EOG for i in range(VOCAB)), "different EOGs"
            )
            yield run
            stdin.close()
            require(not stdout.read(1), "extra output")
            require(proc.wait() == 0, f"{image}: child failed")
        finally:
            # A malformed header can leave a large message in the pipe.
            if proc.poll() is None:
                proc.kill()
