"""Portable falsifiers for the CPU projection replay. No model required."""

from fractions import Fraction

from project import BLOCK, OUTPUT, binary, project, quantize, rn24
from state import require


def main():
    # A reduced block from the first affected projection. Other entries
    # affect the two divisions only through their maximum absolute value.
    scale = float.fromhex("0x1.86ff04p-2")
    cases = [("-0x1.5a5adep-2", -113), ("-0x1.5a5acep-2", -112)]
    for value, code in cases:
        _, q = quantize([scale, float.fromhex(value)] + [0] * 30)
        require(q == (127, code) + (0,) * 30, "boundary")
    # One division is not equivalent to a reciprocal of the rounded scale.
    v = float.fromhex("0x1.62c58cp-5")
    _, q = quantize([11, v, -v] + [0] * 29)
    alternate = binary(Fraction(v) * binary(Fraction(127, 11)))
    require(q[1:3] == (0, 0) and round(alternate) == 1, "division shortcut")
    # An exact tie rounds differently on neighboring even and odd cells.
    for sign in (1, -1):
        for n in range(1 << 24, (1 << 24) + 32):
            value = n * sign
            require(rn24(value) == 2 * round(Fraction(value, 2)), "integer RN24")
    require(binary(2.0**-150) == 0, "underflow tie")
    require(binary(3 * 2.0**-150) == 2.0**-148, "underflow odd tie")

    # 2047 * 2047 * 5 rounds to a multiple of two in binary32.
    # With -2^24 already in the accumulator, fused and split differ by 1.
    def block(s, v):
        return BLOCK.pack(s, v, *([0] * 31))

    row = block(4096, -1) + block(2047, 5) + block(0, 0) * 94
    acts = [
        (s << 24, (v,) + (0,) * 31) for s, v in [(4096, 1), (2047, 1)] + [(0, 0)] * 94
    ]
    expected = 5 * 2047**2 - 2**24
    require(rn24(5 * 2047**2) - 2**24 != expected, "split control")
    require(
        project(row * 2304, acts) == OUTPUT.pack(*([expected] * 2304)),
        "fused projection",
    )
    print("Inkling CPU projection replay rejected changed codes and split arithmetic")


if __name__ == "__main__":
    main()
