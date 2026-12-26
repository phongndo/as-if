"""Consume one tagged Lean record. The caller supplies the expected fields."""


def read(lines, kind):
    record = next(lines, "").split()
    if not record or record[0] != kind:
        raise ValueError(f"expected {kind}, got {record!r}")
    return tuple(map(int, record[1:]))


def expect(lines, kind, *known):
    actual = read(lines, kind)
    if actual != known:
        raise ValueError(f"{kind} got {actual}, expected {known}")
