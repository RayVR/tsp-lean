"""Compute the exact cost of uniform trees and minimum odd joins on rings of pairs."""

from collections import Counter
from fractions import Fraction
from functools import cache


def tile(mask):
    """Return the two vertex parity masks and the edge count parity of a tile."""
    left = (mask & 3).bit_count() % 2 + 2 * ((mask >> 2).bit_count() % 2)
    right = (mask & 5).bit_count() % 2 + 2 * ((mask & 10).bit_count() % 2)
    return left, right, mask.bit_count() % 2


# A tree cannot take all four edges. Use one representative per first tile orbit.
TILES = [tile(mask) for mask in range(15)]
FIRST = ((0, 1), (1, 4), (3, 2), (5, 2), (6, 2), (7, 4))
LAST_HISTOGRAM = 200
WIDTH = 4 * LAST_HISTOGRAM + 2
ZERO = (0, 0, 0, 0, 0)


@cache
def glue(part, mask, final):
    """Join components at the first and current pairs. Reject cycles and lost components."""
    labels = list(part) if final else [*part, 4, 5]
    for k in range(4):
        if mask & (1 << k):
            a, b = labels[2 + k // 2], labels[(0 if final else 4) + k % 2]
            if a == b:
                return None
            labels = [a if v == b else v for v in labels]
    if final:
        return () if len(set(labels)) == 1 else None
    keep = labels[:2] + labels[4:]
    if set(labels) != set(keep):
        return None
    return tuple(keep.index(a) for a in keep)


def charge(incoming, outgoing, covered, odd):
    """Return the carry, the positive difference indicator and the sum of both costs."""
    pay = int((incoming ^ outgoing) == 3 and not covered)
    return pay, odd ^ pay, 1 + 2 * pay


@cache
def choices(state, closing):
    """Count tree extensions by state and cost. Check the initial carry at closure."""
    part, previous, carry = state
    groups = Counter()
    for mask, (left, right, odd) in enumerate(TILES):
        part_next = glue(part, mask, closing is not None)
        if part_next is None:
            continue
        paid, positive, cost = charge(previous, left, carry, odd)
        if closing is None:
            groups[((part_next, right, paid), positive, cost)] += 1
        else:
            first, seed = closing
            start, _, parity = TILES[first]
            last, sign, extra = charge(right, start, paid, parity)
            if last == seed:
                groups[((), positive + sign, cost + extra)] += 1
    return tuple(groups.items())


def advance(states, closing):
    """Update the count, total cost, two difference moments and packed histogram."""
    result = {}
    for state, (n, total, d, square, hist) in states.items():
        for (dest, plus, cost), m in choices(state, closing):
            delta = 2 * plus - 1 - int(closing is not None)
            a, b, c, e, f = result.get(dest, ZERO)
            result[dest] = (
                a + m * n,
                b + m * (total + cost * n),
                c + m * (d + delta * n),
                e + m * (square + 2 * delta * d + delta**2 * n),
                f + ((m * hist) << (plus * WIDTH)),
            )
    return result


def check_moments(r, trees, total, square):
    """Verify the two closed forms at an even ring size."""
    assert trees == r * 2 ** (3 * r - 2)
    assert Fraction(total, trees) == Fraction(14 * r + 3, 10) - Fraction(
        72 * r - 56, 5 * 4**r
    )
    assert Fraction(square, trees) == Fraction(9 * r - 8, 25) - Fraction(
        1080 * r * r - 4576 * r + 4592, 25 * 4**r
    )


def check_load(r, trees, total, d, square, hist):
    """Recover the exact minimum cost and compare the mean load with two thirds."""
    counts = [(hist >> (i * WIDTH)) % (1 << WIDTH) for i in range(r + 1)]
    assert sum(counts) == trees
    assert sum((2 * i - r) * v for i, v in enumerate(counts)) == d
    assert sum((2 * i - r) ** 2 * v for i, v in enumerate(counts)) == square
    absolute = sum(abs(2 * i - r) * v for i, v in enumerate(counts))
    assert (total - absolute) % 2 == 0
    joins = (total - absolute) // 2
    load = Fraction(joins + (2 * r - 1) * trees, 4 * r * trees)
    assert (load > Fraction(2, 3)) == (r >= 96)
    if r in (4, 6, 8, 10, 50, 94, 96, 100, 200):
        print(2 * r, f"{float(load):.12f}", load)


def verify():
    """Check enough even sizes for the recurrence and all sizes below the analytic bound."""
    trials = {}
    for mask, multiplicity in FIRST:
        part = glue((0, 1, 0, 1), mask, False)
        for seed in range(2):
            state = part, TILES[mask][1], seed
            trials[mask, seed] = {state: (multiplicity, 0, 0, 0, multiplicity)}

    # Four moments on at most 15 * 4 * 2 states. The closed forms add seven terms.
    order = 4 * 15 * 4 * 2 + 7
    for r in range(2, 4 + 2 * order):
        if r >= 4 and r % 2 == 0:
            rows = [
                advance(states, key).get((), ZERO) for key, states in trials.items()
            ]
            n, total, d, square, hist = map(sum, zip(*rows, strict=True))
            check_moments(r, n, total, square)
            if r <= LAST_HISTOGRAM:
                check_load(r, n, total, d, square, hist)
        for key, states in trials.items():
            if r == LAST_HISTOGRAM:
                states = {s: (n, a, b, c, 0) for s, (n, a, b, c, _) in states.items()}
            trials[key] = advance(states, None)
    print(
        f"Verified {order} even sizes and {LAST_HISTOGRAM // 2 - 1} exact histograms."
    )


if __name__ == "__main__":
    verify()
