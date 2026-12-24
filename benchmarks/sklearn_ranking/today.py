"""What a user can write today instead of scikit-learn's ranking metrics.

Each function says where its result has the same bits. They take valid arrays, check
nothing and know no weights.
"""

import numpy as np
from scipy.stats import rankdata


def _gains(y_true, y_score):
    discount = 1 / (np.log(np.arange(y_true.shape[1]) + 2) / np.log(2))
    ranked = np.take_along_axis(y_true, np.argsort(-y_score, axis=1), axis=1)
    return discount, (ranked * np.diff(np.cumsum(discount), prepend=0)).sum(axis=1)


def dcg_score(y_true, y_score):
    """The same bits if no row has two equal scores. With ties it is wrong."""
    return float(np.average(_gains(y_true, y_score)[1]))


def ndcg_score(y_true, y_score):
    """The same bits if no row has two equal scores. With ties it is wrong."""
    discount, gain = _gains(y_true, y_score)
    best = np.take_along_axis(y_true, np.argsort(y_true)[:, ::-1], axis=1)
    ideal = discount.dot(best.T)
    gain[ideal == 0] = 0
    gain[ideal != 0] /= ideal[ideal != 0]
    return float(np.average(gain))


def label_ranking_loss(y_true, y_score):
    """The same bits. It compares all pairs of labels, so it needs few of them."""
    true = y_true.astype(bool)
    wrong = y_score[:, :, np.newaxis] <= y_score[:, np.newaxis, :]
    wrong &= true[:, :, np.newaxis] & ~true[:, np.newaxis, :]
    count = true.sum(axis=1)
    pairs = (true.shape[1] - count) * count
    zero = np.zeros(len(true))
    return float(
        np.average(np.divide(wrong.sum(axis=(1, 2)), pairs, out=zero, where=pairs != 0))
    )


def label_ranking_average_precision_score(y_true, y_score):
    """The same bits for binary64 scores and at most 7 labels. NumPy adds longer rows in
    another order when it skips no label, so there the last bits can differ."""
    true = y_true.astype(bool)
    rank = rankdata(-y_score, "max", axis=1)
    among = rankdata(np.where(true, -y_score, np.inf), "max", axis=1)
    count = true.sum(axis=1)
    mean = np.where(true, among / rank, 0).sum(axis=1) / np.maximum(count, 1)
    mean[(count == 0) | (count == true.shape[1])] = 1
    return float(np.cumsum(mean)[-1] / len(true))
