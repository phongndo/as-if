"""Compare what a reader computes with what a page says."""

from pathlib import Path


def says(page, found):
    """Require each text on the page, a sentence or a line of a table, in any wrapping."""
    text = " ".join((Path(__file__).parents[1] / page).read_text().split())
    for part in found:
        if " ".join(part.split()) not in text:
            raise ValueError(f"{page} does not say: {part}")
