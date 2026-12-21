"""Check the four independent parts of each cache intervention by byte offset."""

from carry import experiments
from controls import edit
from state import layout, require
from test_state import fixture, rejects


def flip(data, i):
    return data[:i] + bytes([data[i] ^ 1]) + data[i + 1 :]


def main():
    prefix = fixture(16, 1)
    state = fixture(17, 1)
    old, new = layout(prefix, 16), layout(state, 17)
    # Exercise the last time and channel of an edited slot, across
    # the stride change, next to a distinct newly written value.
    input_pos = old["V", 10].stop - 2
    pair = [prefix, edit(prefix, input_pos)]
    offsets = [
        new["K", 0].stop - 2048,
        new["V", 10].stop - 2,
        new["R", 13].stop - 1,
        new["V", 10].stop - 4,
    ]
    right = state
    for i in offsets:
        right = flip(right, i)
    for m, x in zip(range(16), experiments(pair, [state, right]), strict=True):
        expected = state
        for bit, i in enumerate(offsets):
            if m >> bit & 1:
                expected = flip(expected, i)
        require(x == expected, ("wrong cell or mix", m))

    def check(a, b):
        list(experiments(a, b))

    for i in (new["K", 0].stop - 2049, new["V", 10].stop - 3, new["V", 0].start):
        rejects(check, pair, [state, flip(right, i)])
        rejects(check, pair, [flip(state, i), flip(right, i)])
    rejects(check, pair, [state, state])
    rejects(check, [prefix, prefix], [state, right])
    rejects(check, pair, [right, state])
    print(
        "Inkling carry controls split K, V, recurrent and retained edits across a stride change"
    )


if __name__ == "__main__":
    main()
