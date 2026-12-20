"""Fixed, locally authored requests. No expected responses or offline proposals."""

SEEDS = (11, 29, 47)
LIMIT = 64
# Pairs of input format (0 raw completion, 1 model chat template) and prompt.
PROMPTS = {
    "edit": (
        (
            1,
            """Change the variable total to subtotal in this Python function. Return only the updated code.
def invoice(prices, tax):
    total = 0
    for price in prices:
        if price > 0:
            total += price
    return round(total * (1 + tax), 2)""",
        ),
        (
            1,
            """Rewrite the following notice, replacing Friday with Monday. Keep all other words and punctuation unchanged.
The north reading room will be closed on Friday from 9 am to 3 pm for repairs to the windows. Please return books at the front desk or use the drop box beside the main entrance.""",
        ),
        (
            1,
            """Return this JSON with only the city changed to Berlin:
{
  "name": "River Station",
  "city": "London",
  "hours": {"open": "08:30", "close": "17:00"},
  "facilities": ["lockers", "ticket office", "bike racks"]
}""",
        ),
    ),
    "question": (
        (
            1,
            "Why does a metal spoon feel colder than a wooden spoon at the same room temperature?",
        ),
        (
            1,
            "A train travels 120 km in 90 minutes. What is its average speed in km/h? Show the calculation.",
        ),
        (
            1,
            "Give a one-sentence definition of a prime number, followed by the first five primes.",
        ),
    ),
    "code": (
        (
            1,
            "Write a Python function that removes duplicates from a list while keeping the first occurrence in order.",
        ),
        (
            0,
            'def longest_word(sentence: str) -> str:\n    """Return the longest whitespace-delimited word or an empty string."""\n    ',
        ),
        (
            1,
            "Write a SQL query to find the three customers with the highest total order amount. The orders table has customer_id, order_date and amount columns.",
        ),
    ),
    "pattern": (
        (0, "red green blue yellow " * 9 + "red green blue"),
        (0, "north,south,east,west\n" * 8 + "north,south,"),
        (0, "The clock ticks. The bell rings. " * 6 + "The clock ticks."),
    ),
}


# Each class assigns a different input to each randomization seed. The
# seed never changes the model, prompt formatting, or greedy decision.
def prompt(group, seed):
    return PROMPTS[group][SEEDS.index(seed)]


# Matrix policy, proposal method, maximum width including the known token.
ARMS = {
    "serial": ("S", "-", 1),  # token-at-a-time prefill and continuation
    "rows": ("2", "-", 1),  # forced ggml row calls
    "plain": ("U", "-", 1),  # fixed-pitch target only
    "simple": ("U", "N", 49),  # pinned ngram-simple, default n=12,m=48
    "short": ("U", "n", 6),  # same pinned code, n=2,m=5
    "three": ("U", "L", 3),
    "six": ("U", "L", 6),
    "twelve": ("U", "L", 12),
    "chain": ("U", "I", 6),
    "adjust": ("U", "A", 12),
    "forced": ("2", "A", 12),
    "tree": ("V", "A", 12),
    "repeat": ("U", "B", 6),
}

# A separate paired session for each question.
SUITES = {
    "edit": ("edit", "plain", "adjust"),
    "question": ("question", "plain", "adjust"),
    "code": ("code", "plain", "adjust"),
    "pattern": ("pattern", "plain", "adjust"),
    "default": ("edit", "simple", "adjust"),
    "compact": ("edit", "short", "adjust"),
    "narrow": ("edit", "three", "adjust"),
    "medium": ("edit", "six", "adjust"),
    "wide": ("edit", "twelve", "adjust"),
    "iterative": ("edit", "chain", "adjust"),
    "serial": ("edit", "serial", "adjust"),
    "fallback": ("edit", "rows", "plain"),
    "kernels": ("edit", "forced", "adjust"),
    "compiler": ("edit", "tree", "adjust"),
    "rejection": ("question", "plain", "repeat"),
    "periodic": ("pattern", "short", "adjust"),
}
