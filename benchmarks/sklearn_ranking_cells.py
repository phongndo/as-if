"""The comparisons of sklearn-ranking-plan.md and their parts. Needs no scikit-learn, so the reader can use it."""

SEEDS = (11, 29, 47)
LRAP = "label_ranking_average_precision_score"
LOSS = "label_ranking_loss"
SHORT = {
    LRAP: "lrap",
    LOSS: "loss",
    "dcg_score": "dcg",
    "ndcg_score": "ndcg",
    "coverage_error": "coverage",
}
# The limits in ranking.patch. NumPy's buffer, 8192 values unless a user sets it, is another.
ROWS, LRAP_LABELS, LOSS_LABELS = 8, 2047, 256
# Seconds for one call of both arms, roughly
PROGRAMS = {"importance": 0.121, "importance-forest": 0.291, "search": 0.06}
# Two processes for each comparison: nothing is compiled, so there are no two places for a loop.
ARMS = ("pass", "repeat")


def cells():
    """(function, rows, labels, kind of data, baseline)."""
    metrics = (LRAP, "dcg_score", "ndcg_score", LOSS)
    for function in metrics:  # the primary size
        yield function, 10000, 10, "ties", "stock"
    # Few rows, where a loss would show first. Below 8 the old loop runs, after a test.
    for function in metrics:
        for rows, labels in (
            *((1, 10), (2, 10), (5, 10), (8, 10), (20, 10)),
            *((1, 100), (5, 100), (8, 100), (20, 100)),
        ):
            yield function, rows, labels, "ties", "stock"
    for function in metrics:
        yield function, 1000, 100, "ties", "stock"
        if function != LRAP:  # "single" below has no ties either
            yield function, 1000, 10, "none", "stock"
    # Other inputs, and both sides of each limit
    for kind in ("single", "sparse", "empty", "weights"):
        yield LRAP, 200, 10, kind, "stock"
    # Rows without a relevant label are not ranked. With 0, 1 and 3 others, and a limit at 3
    for kind in ("ranked0", "ranked1", "ranked3"):
        yield LRAP, 8, 10, kind, "stock"
    yield "ndcg_score", 1000, 10, "one", "stock"
    yield "ndcg_score", 1000, 100, "top", "stock"
    yield LRAP, 20, LRAP_LABELS, "none", "stock"
    yield LRAP, 20, LRAP_LABELS + 1, "none", "stock"
    yield "ndcg_score", 20, 5000, "ties", "stock"
    for rows in (8, 20):
        yield LOSS, rows, LOSS_LABELS, "none", "stock"
    yield LOSS, 20, LOSS_LABELS + 1, "none", "stock"
    # Every row overflows, so main's loop runs after the new code: expected losses
    yield "dcg_score", 1000, 10, "overflow", "stock"
    yield "dcg_score", 8, 10, "overflow", "stock"
    yield "ndcg_score", 20, 5000, "overflow", "stock"
    # Whole programs, and a metric that the patch leaves alone
    yield "importance", 500, 10, "program", "stock"
    yield "importance-forest", 100, 10, "program", "stock"
    yield "search", 900, 10, "program", "stock"
    yield "coverage_error", 1000, 10, "ties", "stock"
    # What a user can write today with the same bits, and the draft pull request
    yield LRAP, 1000, 5, "none", "user"
    yield "ndcg_score", 1000, 10, "none", "user"
    yield LOSS, 1000, 10, "ties", "user"
    yield LOSS, 1000, 100, "ties", "user"
    for function in ("dcg_score", "ndcg_score"):
        yield function, 1000, 10, "ties", "draft"
        yield function, 1000, 100, "ties", "draft"


def path(cell):
    """Which code of the patched file a comparison runs: the new functions, the old loop
    after a test of the size, or none of both."""
    function, rows, labels, kind, _ = cell
    if kind == "program":
        return "new"
    if function == "coverage_error":
        return "none"
    if kind in ("ranked0", "ranked1"):
        return "old"
    limit = {LRAP: LRAP_LABELS, LOSS: LOSS_LABELS}.get(function, labels)
    return "new" if rows >= ROWS and labels <= limit else "old"


def title(cell):
    function, rows, labels, kind, _ = cell
    return f"{SHORT.get(function, function)}-{rows}x{labels}-{kind}"


def seconds(cell):
    """About how long a cell takes with all seeds, from a rehearsal. It only sets the parts."""
    function, rows, labels, _, base = cell
    fixed, slope = {LRAP: (36, 0.07), LOSS: (7, 0.025)}.get(function, (12, 0.055))
    if function in PROGRAMS:
        return 3 * 34 * PROGRAMS[function]
    old = 150e-6 + rows * (fixed + slope * labels) * 1e-6 * (base != "user")
    new = 150e-6 + rows * labels * 6e-8
    return 0.3 + 3 * 35 * (old + new) * max(1, 6e-4 / new)


def blocks(some):
    """The cells in blocks of at most 41 seconds: the longest first, each into the first
    block with room."""
    found = []
    for cell in sorted(some, key=seconds, reverse=True):
        for block in found:
            if sum(map(seconds, block)) + seconds(cell) <= 41:
                block.append(cell)
                break
        else:
            found.append([cell])
    return found


def plan(part=None):
    """Second arms with their cells: those of one part, or all."""
    every = list(cells())
    if part is None:
        return [(arm, every) for arm in ARMS]
    return [[(arm, block)] for arm in ARMS for block in blocks(every)][part]


PARTS = len(ARMS) * len(blocks(list(cells())))
