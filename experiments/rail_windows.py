"""Check the path witnesses on two batches of the three-rail construction."""

from collections import Counter
from itertools import pairwise, product


# The two complementary paths through each block run from left to right.
BLOCK = ((0, 5, 1, 6, 2, 7, 3, 4), (1, 4, 2, 5, 3, 6, 0, 7))


def rail(layer, index, height, side):
    """Return the city order along one rail, from A to the specified height."""
    return [(layer, index, j, v) for j in range(height + 1) for v in BLOCK[side]]


def distance(length, u, v):
    """Compute the sum of site distances over all projections."""
    a, i, j, _ = u
    b, k, l, _ = v
    if a != b:
        return j + l
    if i == k:
        return abs(j - l)
    return min(j + l, 2 * length - j - l)


def cost(length, path):
    """Sum the site costs before the scale factor and unit charges."""
    return sum(distance(length, u, v) for u, v in pairwise(path))


def check_windows(length, n, p):
    """Check the support and window counts modulo layer translation."""
    visits, ends, edges = Counter(), Counter(), Counter()
    support = set()
    for i in range(3):
        row = rail(0, i, length, 0)
        row += [(0, (i + 1) % 3, j, v) for j in reversed(range(length + 1)) for v in BLOCK[1]]
        size = len(row)
        assert size * 3 == 2 * n and p % size == 0
        assert len(set(row)) == size
        nxt = (1, *row[0][1:])
        assert cost(length, row + [nxt]) == 2 * length
        for u, v in pairwise(row + [nxt]):
            assert (u[3] < 4) != (v[3] < 4)
            support.add(frozenset((u[1:], v[1:])))
        for start in range(size):
            # Each position represents its own translate in every layer.
            window = [row[j % size][1:] for j in range(start, start + p)]
            visits.update(window)
            ends.update((window[0], window[-1]))
            edges.update(frozenset(edge) for edge in pairwise(window))
    assert len(visits) == n and len(support) == 2 * n
    assert visits == Counter(dict.fromkeys(visits, 2 * p))
    assert ends == Counter(dict.fromkeys(visits, 4))
    assert edges == Counter(dict.fromkeys(support, p - 1))


def check_fractional(length, n, p):
    """Check six paths of weight one half on two batches."""
    s = 3 * p // (2 * n)
    visits = Counter()
    for batch, i in product(range(2), range(3)):
        path = rail(batch * s + i, i, length - 1, 0)[::-1]
        for j in range(s):
            if j == i:
                continue
            layer = batch * s + j
            path += rail(layer, i, length, 0)
            if j < 3:
                path += [(layer, (i + 2) % 3, length, v) for v in range(8)]
            path += rail(layer, (i + 1) % 3, length, 1)[::-1]
        path += rail((1 - batch) * s + i, (i + 1) % 3, length - 1, 1)
        assert len(set(path)) == len(path) == p
        assert cost(length, path) == 2 * s * length - 2
        visits.update(path)
    assert len(visits) == 2 * s * n and set(visits.values()) == {2}


def check_partition(length, n, p):
    """Check one path on an entire group of layers."""
    group = p // n
    path = []
    for layer in range(group):
        order = rail(layer, 0, length, 0)
        order += [(layer, 2, length, v) for v in range(8)]
        order += rail(layer, 1, length, 1)[::-1]
        order += rail(layer, 2, length - 1, 0)
        if layer == 0:
            order.reverse()
        elif layer != group - 1:
            # Reserve one city at A for the return from the third rail.
            order.append(order.pop(0))
        path += order
    assert len(set(path)) == len(path) == p
    assert cost(length, path) == group * (4 * length - 2) - 2 * (length - 1)


def check(length):
    """Compare the exact costs with the additive allowance."""
    n = 24 * (length + 1)
    p = 8 * n * length
    m, h = p * p // n, p // (2 * length)
    assert m % (3 * p // n) == 0 and m % (p // n) == 0
    check_windows(length, n, p)
    check_fractional(length, n, p)
    check_partition(length, n, p)
    reference = p * p + 3 * length * h * m
    fractional = reference - p - 2 * h * p
    integral = p * p - p + h * (m * (4 * length - 2) - 2 * p * (length - 1))
    assert integral - fractional == h * (length - 2) * (m - 2 * p)
    assert (integral - p * p) * p > reference * (p - 1)
    print(length, p, reference, fractional, integral)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for size in (3, 4, 5, 9):
        check(size)
