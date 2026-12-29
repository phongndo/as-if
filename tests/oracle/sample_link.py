"""Reproduce the live scalar and shift links independently of the checkout."""

import os
from contextlib import contextmanager

from scalar_words import require

# Each pair identifies a byte-for-byte reproduction of the archived executable
# and the same link with the development shell's unused output directory
# removed. Renew the pair together if the archived build changes.
LINKS = {
    "compare": (
        "96d9762503f8dd18e6f00dd7fd8198a3e2e63dfdd6891e72b954197c0b365514",
        "2450a16d6c5887ac6a802cffa163bcd858a59251ae01d44fd92c242639add641",
    ),
    "check": (
        "34abf3ca932981c141123dcbdd3dde09feb901afb1d39e4860e47ea4f0752ad5",
        "8e6fbf59b30c413e6dc30d38acd5a2fc8862110e49d3bd26d7aeaebecb7dc36e",
    ),
}


@contextmanager
def environment():
    """Drop only the leading -rpath $out/lib added by nix develop."""
    out = os.environ.get("out")
    flags = os.environ.get("NIX_LDFLAGS", "")
    prefix = f"-rpath {out}/lib"
    if not out or not (flags == prefix or flags.startswith(prefix + " ")):
        yield
        return
    os.environ["NIX_LDFLAGS"] = flags[len(prefix) :].lstrip()
    try:
        yield
    finally:
        os.environ["NIX_LDFLAGS"] = flags


def verify(built, archived, executable):
    original, relinked = LINKS[executable]
    require(archived.get(executable) == original, f"unreviewed {executable} link")
    require(built.keys() == archived.keys(), "changed sample file list")
    for name, expected in (archived | {executable: relinked}).items():
        require(built[name] == expected, f"changed {name}")
