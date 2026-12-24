"""Window bounds of all groups at once for pandas' groupby.rolling, expanding and ewm.

pandas makes one indexer and about ten arrays for every group, and again for every column. The bounds of
a group are the bounds of one long column, moved by the start of the group and cut at its edges.
"""

import collections

import numpy as np
from pandas._libs.window.indexers import calculate_variable_window_bounds
from pandas.core.indexers import objects
from pandas.core.window import rolling

GROUPED = (
    objects.FixedWindowIndexer,
    objects.VariableWindowIndexer,
    objects.ExpandingIndexer,
    objects.ExponentialMovingWindowIndexer,
)
old_bounds = objects.GroupByIndexer.get_window_bounds
old_validate = rolling.RollingGroupBy._validate_datetimelike_monotonic
used = collections.Counter()


def group_sizes(groups):
    return np.fromiter(map(len, groups), dtype=np.int64, count=len(groups))


def get_window_bounds(
    self, num_values=0, min_periods=None, center=None, closed=None, step=None
):
    """Stand in for GroupByIndexer.get_window_bounds, with the old one for the rest."""
    kept = self.__dict__.get("_kept")
    if kept is not None and kept[0] == (center, closed, step):
        used["kept"] += 1
        return kept[1]
    kind, window = self.window_indexer, self.window_size
    groups = self.groupby_indices.values()
    sizes = group_sizes(groups)
    if (
        kind not in GROUPED
        or self.indexer_kwargs
        or step is not None
        # The old function raises if a narrow integer or a huge window overflows
        or not isinstance(window, (int, np.int64))
        or window > 2**62
        or (kind is objects.VariableWindowIndexer and self.index_array is None)
        # A category without rows raises an IndexError in the old function
        or len(sizes) == 0
        or not sizes.all()
        # It takes the times of each group, also for windows that do not use them, and
        # raises if there are too few
        or self.index_array is not None
        and (rows := np.concatenate(list(groups))).max() >= len(self.index_array)
    ):
        used["old"] += 1
        return old_bounds(self, num_values, min_periods, center, closed, step)
    used[kind.__name__] += 1
    stops = sizes.cumsum()
    starts = stops - sizes
    if kind is objects.ExponentialMovingWindowIndexer:
        bounds = starts, stops
    elif kind is objects.ExpandingIndexer:
        bounds = np.repeat(starts, sizes), np.arange(1, stops[-1] + 1, dtype=np.int64)
    elif kind is objects.FixedWindowIndexer:
        bounds = fixed_bounds(starts, stops, sizes, window, center, closed)
    else:
        index = self.index_array.take(rows)
        del rows
        # In place, because every temporary column of a large table costs new pages of memory
        start = np.empty(len(index), dtype=np.int64)
        end = np.empty(len(index), dtype=np.int64)
        for first, stop in zip(starts.tolist(), stops.tolist(), strict=True):
            part = slice(first, stop)
            low, high = calculate_variable_window_bounds(
                stop - first, window, min_periods, center, closed, index[part]
            )
            np.add(low, first, out=start[part])
            np.add(high, first, out=end[part])
        if (np.minimum.reduceat(end, starts) < starts).any():
            # Times more than 2**63 units apart overflow in pandas' loop. Its end of -1
            # then means the end of the group in the old function.
            used["overflow"] += 1
            return old_bounds(self, num_values, min_periods, center, closed, step)
        bounds = start, end
    # For the next column. The bounds do not depend on the other two arguments: no indexer in
    # GROUPED reads min_periods, and num_values is not used because groups have their own sizes.
    self._kept = (center, closed, step), bounds
    return bounds


def fixed_bounds(starts, stops, sizes, window, center, closed):
    """FixedWindowIndexer over all rows, but cut at the edges of each group."""
    offset = (window - 1) // 2 if center or window == 0 else 0
    end = np.arange(1 + offset, stops[-1] + 1 + offset, dtype=np.int64)
    start = end - window
    if closed in ["left", "both"]:
        start -= 1
    if closed in ["left", "neither"]:
        end -= 1
    low = np.repeat(starts, sizes)
    if offset == 0 and window > 0:
        # No end is outside of its group
        return np.maximum(start, low, out=start), end
    high = np.repeat(stops, sizes)
    return np.clip(start, low, high, out=start), np.clip(end, low, high, out=end)


def validate_datetimelike_monotonic(self):
    """Stand in for RollingGroupBy._validate_datetimelike_monotonic."""
    values = self._index_array
    groups = self._grouper.indices.values()
    if (
        values is None
        or self._on.hasnans
        or len(groups) == 0
        # Times of another length are an error, and which one depends on the groups
        or len(values) != len(self.obj)
    ):
        used["old validate"] += 1
        return old_validate(self)
    used["validate"] += 1
    values = values.take(np.concatenate(list(groups)))
    group = np.repeat(np.arange(len(groups)), group_sizes(groups))
    before, after, same = values[:-1], values[1:], group[:-1] == group[1:]
    falls = group[1:][(after < before) & same]
    if len(falls):
        rises = group[1:][(after > before) & same]
        if np.isin(falls, rises).any():
            return old_validate(self)
    return None


def on():
    """Use the new functions in the pandas of this process."""
    objects.GroupByIndexer.get_window_bounds = get_window_bounds
    rolling.RollingGroupBy._validate_datetimelike_monotonic = (
        validate_datetimelike_monotonic
    )


def off():
    """Go back to those that pandas came with."""
    objects.GroupByIndexer.get_window_bounds = old_bounds
    rolling.RollingGroupBy._validate_datetimelike_monotonic = old_validate


def counts():
    """How often each path ran."""
    return dict(used)
