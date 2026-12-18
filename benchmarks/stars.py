"""Evaluate both orientations of each star on the original integer costs."""

import numpy as np


def margins(removed, added):
    """Yield the minimum gain at each edge for each possible witness city.

    The maximum of added[b,y] - removed[x,y] must omit a, b and x.
    The two largest values in each row suffice for all choices of a.
    """
    if removed.dtype != np.int64 or added.dtype != np.int64:
        raise ValueError("Use signed 64-bit integer tables")
    if any(c.min() <= -(2**59) or c.max() >= 2**59 for c in (removed, added)):
        raise OverflowError("The gain can exceed the integer limit")
    n = len(removed)
    cities = np.arange(n)
    omit = -(2**62)
    for x in cities:
        difference = added - removed[x, :]
        np.fill_diagonal(difference, omit)
        difference[:, x] = omit
        first = difference.argmax(axis=1)
        maximum = difference[cities, first]
        difference[cities, first] = omit
        second = difference.max(axis=1)
        gain = removed - added[:, x, None] - maximum[None, :]
        gain[first, cities] = removed[first, cities] - added[first, x] - second
        gain = np.minimum(gain, gain.T)
        gain[x, :] = gain[:, x] = omit
        np.fill_diagonal(gain, omit)
        yield gain


def ceiling(c):
    """Return all exact star witnesses and the best minimum gain at each edge."""
    gains = margins(c, c)
    best = np.full_like(c, -(2**62))
    city = np.zeros_like(c)
    mask = np.empty((len(c), *c.shape), dtype=bool)
    for x, gain in enumerate(gains):
        city[gain > best] = x
        np.maximum(best, gain, out=best)
        mask[x] = gain > 0
    return mask, city, best


def local(c, surrogate, scale, mask):
    """Test |gain(c) - gain(s)| < gain(s) for both orientations.

    This is equivalent to positive gains on c and on 2s-c at the same star.
    """
    if scale <= 0 or surrogate.dtype != np.int64 or not np.array_equal(surrogate, surrogate.T):
        raise ValueError("Invalid surrogate")
    if (int(c.max()) * scale >= 2**56 or surrogate.min() <= -(2**56)
            or surrogate.max() >= 2**56):
        raise OverflowError("The scaled costs are too large")
    difference = 2 * surrogate - scale * c
    result = np.full(c.shape, -1, dtype=np.int64)
    for x, gain in enumerate(margins(difference, difference)):
        result[mask[x] & (gain > 0)] = x
    return result


def ordinary(c, projected, scale):
    """Use projected lengths p and radii R=c-p in the one-sided test.

    For t²=c²-p², the inflation inequality holds with equality.
    Only the two removed edges use p in the resulting test.
    """
    if (scale <= 0 or int(c.max()) * scale >= 2**56 or projected.dtype != np.int64
            or not np.array_equal(projected, projected.T)
            or projected.min() < 0 or np.any(projected > scale * c)):
        raise ValueError("Invalid projected lengths")
    result = np.full(c.shape, -1, dtype=np.int64)
    for x, gain in enumerate(margins(projected, scale * c)):
        result[gain > 0] = x
    return result
