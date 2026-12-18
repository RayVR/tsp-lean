"""Find a proper cut with the fewest dirty vertices for strict two-edge exchange."""

from itertools import combinations

import numpy as np


def violation(c, left, right):
    """Return one quartet that fails strict exchange, or None."""
    if len(left) > len(right):
        left, right = right, left
    within = c[np.ix_(right, right)]
    for a, b in combinations(left, 2):
        slack = c[a, right, None] + c[b, right] - c[a, b] - within
        np.fill_diagonal(slack, 2**61)
        i, j = np.unravel_index(slack.argmin(), slack.shape)
        if slack[i, j] <= 0:
            return a, b, right[i], right[j]
    return None


def _repair(c, left, right, fixed, limit):
    if len(left) < 3 or len(right) < 3:
        return None
    bad = violation(c, left, right)
    if bad is None:
        return left, right
    if limit:
        for vertex in bad:
            if vertex not in fixed:
                result = _repair(c, left[left != vertex], right[right != vertex],
                                 fixed, limit - 1)
                if result is not None:
                    return result
    return None


def _prefixes(c, a, b, limit):
    # For clean anchors a,b on opposite sides, strict exchange puts all
    # clean left scores below all clean right scores. Dirty scores are free.
    indices = np.arange(len(c))
    others = indices[(indices != a) & (indices != b)]
    order = others[np.argsort((c[a] - c[b])[others], kind="stable")]
    left = c[a, order, None] + c[b, order]
    bad = (left >= left.T) | (left >= c[a, b] + c[np.ix_(order, order)])
    m = len(order)
    index = np.arange(m)
    if not limit:
        # A prefix is impossible if an anchor quartet fails across it.
        last = np.maximum.accumulate(np.max(np.where(bad, index, -1), axis=1))
        for cut in np.flatnonzero(last <= index) + 1:
            if 2 <= cut <= m - 2:
                yield np.r_[a, order[:cut]], np.r_[b, order[cut:]], 0
        return
    # A city with more than 'limit' conflicting partners must be dirty.
    far = np.partition(np.where(bad, index, -1), m - limit - 1, axis=1)[:, m - limit - 1]
    near = np.partition(np.where(bad, index[:, None], m), limit, axis=0)[limit, :]
    cuts = np.arange(2, m - 1)
    first = (index < cuts[:, None]) & (far >= cuts[:, None])
    last = (index >= cuts[:, None]) & (near < cuts[:, None])
    forced = first | last
    counts = forced.sum(axis=1)
    for i in np.flatnonzero(counts <= limit):
        cut = cuts[i]
        keep = ~forced[i]
        yield (np.r_[a, order[:cut][keep[:cut]]], np.r_[b, order[cut:][keep[cut:]]],
               int(counts[i]))


def minimum_cut(c, budget):
    """Search every cut up to the budget. Keep three clean cities on each side.

    At least one of the first k+1 anchors is clean. For that anchor,
    try each possible opposite anchor and each split of the sorted scores.
    A failed quartet requires deletion of one of its non-anchor vertices.
    """
    n = len(c)
    for k in range(min(budget, n - 6) + 1):
        best = None
        for a in range(k + 1):
            # All smaller anchors were dirty if a is the first clean anchor.
            cities = np.arange(a, n)
            costs = c[a:, a:]
            for b in range(1, n - a):
                for l, r, used in _prefixes(costs, 0, b, k - a):
                    pair = _repair(costs, l, r, (0, b), k - a - used)
                    if pair is None:
                        continue
                    left, right = sorted((cities[x] for x in pair), key=len)
                    if best is None or len(left) > len(best[0]):
                        best = left, right
                    if k or len(left) == n // 2:
                        return best
        if best is not None:
            return best
    return None
