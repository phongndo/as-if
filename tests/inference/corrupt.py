"""Model-independent mutations of the raw trace contract."""

import replay
import schedules


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return True
    return False


def main():
    # One live position, one padding position. All scores tie at +0.
    trace = bytes(4 * (1 + replay.VOCAB + 2 * 90 * 2 * 64))
    replay.controls(trace, 1, 2)
    schedules.normalize(trace, 1, 1, 2)
    failed = []
    for key in ("K", "V"):
        for word in (0x7F800000, 0x7FC00000, 0xFF800000, 0x7F800001):
            x = bytearray(trace)
            replay.planes(x, 1, 2)[key][0] = word
            if not rejects(replay.controls, x, 1, 2) or not rejects(
                schedules.normalize, x, 1, 1, 2
            ):
                failed.append((key, hex(word)))
        x = bytearray(trace)
        replay.planes(x, 1, 2)[key][-1] = 0x80000000
        if not rejects(schedules.normalize, x, 1, 1, 2):
            failed.append((key, "negative-zero padding"))
    for key, word in (("tokens", 1), ("logits", 0x7F800000)):
        x = bytearray(trace)
        replay.planes(x, 1, 2)[key][0] = word
        if not rejects(replay.controls, x, 1, 2):
            failed.append((key, hex(word)))
    if not rejects(replay.controls, trace[:-4], 1, 2):
        failed.append(("truncated", "trace"))
    if failed:
        raise ValueError(f"accepted corrupted trace: {failed}")
    print("trace mutation controls passed")


if __name__ == "__main__":
    main()
