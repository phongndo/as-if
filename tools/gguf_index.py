"""Read the tensor directory of a pinned GGUF v3 model or header slice.

Callers check the digest before parsing, identify required tensors and check
their extents against the bytes they use. No native loader is involved.
"""

import struct
from io import BytesIO


def _read(f, size):
    data = f.read(size)
    if len(data) != size:
        raise ValueError("short GGUF header")
    return data


def _string(f):
    (n,) = struct.unpack("<Q", _read(f, 8))
    return _read(f, n).decode("utf-8")


def _skip(f, vtype):
    fixed = {0: 1, 1: 1, 2: 2, 3: 2, 4: 4, 5: 4, 6: 4, 7: 1, 10: 8, 11: 8, 12: 8}
    if vtype in fixed:
        _read(f, fixed[vtype])
    elif vtype == 8:
        _string(f)
    elif vtype == 9:
        et, count = struct.unpack("<IQ", _read(f, 12))
        for _ in range(count):
            _skip(f, et)
    else:
        raise ValueError(f"unknown GGUF metadata type {vtype}")


def directory(data):
    """Return data offset and tensor entries (extents, type, relative offset)."""
    f = BytesIO(data)
    magic, version, count, keys = struct.unpack("<4sIQQ", _read(f, 24))
    if magic != b"GGUF" or version != 3:
        raise ValueError("expected GGUF v3")
    alignment = 32
    seen = set()
    for _ in range(keys):
        key = _string(f)
        if key in seen:
            raise ValueError(f"duplicate metadata key {key}")
        seen.add(key)
        (kind,) = struct.unpack("<I", _read(f, 4))
        if key == "general.alignment":
            if kind != 4:
                raise ValueError("alignment type")
            (alignment,) = struct.unpack("<I", _read(f, 4))
            if not alignment or alignment & (alignment - 1):
                raise ValueError("alignment")
        else:
            _skip(f, kind)
    tensors = {}
    for _ in range(count):
        name = _string(f)
        (rank,) = struct.unpack("<I", _read(f, 4))
        if not 1 <= rank <= 4 or name in tensors:
            raise ValueError(f"duplicate tensor or invalid rank {name}")
        dims = struct.unpack(f"<{rank}Q", _read(f, 8 * rank))
        dtype, rel = struct.unpack("<IQ", _read(f, 12))
        if rel % alignment or not all(dims):
            raise ValueError(f"invalid tensor {name}")
        tensors[name] = dims, dtype, rel
    offset = (f.tell() + alignment - 1) // alignment * alignment
    if offset > len(data):
        raise ValueError("missing header padding")
    return offset, tensors
