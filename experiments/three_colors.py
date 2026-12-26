"""Check three connected rows on all triples of short cyclic words."""

from functools import cache
from itertools import combinations, permutations, product

from three_caps import canonical, constant, sides, triples


@cache
def palettes(size):
    """Allow one extra position for each pair of equal consecutive colors."""
    return tuple(
        colors
        for tail in product(range(4), repeat=size - 1)
        for colors in [(0,) + tail]
        if size + sum(a == b for a, b in sides(colors)) <= 5
    )


@cache
def shifts(colors):
    """Return the three row masks for each translation and choice of doubled sides."""
    masks = []
    for offset in range(4):
        for doubled in product(range(1, 4), repeat=colors.count(offset)):
            choices = iter(doubled)
            omissions = tuple(
                1 << (color ^ offset) if color != offset else 14 ^ (1 << next(choices))
                for color in colors
            )
            masks.append(tuple(
                sum(1 << j for j, omit in enumerate(omissions) if omit & 1 << row)
                for row in range(1, 4)
            ))
    return masks


def row_failures(n, word):
    """Record unconnected cuts for all three rows as one bit set."""
    width = 1 << (n - 1)
    equal = [constant(n, i, j) for i, j in sides(word)]
    cuts = []
    for omitted in range(1 << len(word)):
        mask = constant(n, 0, 0)
        for j, same in enumerate(equal):
            if not omitted & 1 << j:
                mask &= same
        cuts.append(mask)
    return [
        sorted({
            cuts[a] | cuts[b] << width | cuts[c] << (2 * width)
            for a, b, c in shifts(colors)
        }, key=int.bit_count)
        for colors in palettes(len(word))
    ]


def verify(n, words):
    """Cover all third palettes for each fixed pair of palettes."""
    a, b, c = sorted(words, key=len)
    third = row_failures(n, c)
    full = (1 << len(third)) - 1

    @cache
    def compatible(mask):
        return sum(1 << i for i, states in enumerate(third)
                   if any(mask & s == 0 for s in states))

    first, second = row_failures(n, a), row_failures(n, b)
    for i, left in enumerate(first):
        for j, right in enumerate(second):
            ok = 0
            for u, v in product(left, right):
                ok |= compatible(u & v)
                if ok == full:
                    break
            else:
                k = (full ^ ok).bit_length() - 1
                raise ArithmeticError((a, b, c), tuple(
                    palettes(len(w))[t] for w, t in zip((a, b, c), (i, j, k))
                ))
    return len(first) * len(second) * len(third)


def pairs(n):
    """List overlapping short cycles that miss at most two labels each."""
    seen = set()
    for length in range(max(2, n - 2), min(5, n) + 1):
        for other in range(max(2, n - 2), length + 1):
            if length + other <= n:
                continue
            # The interval of shared labels contains the first label of the second word.
            k = length + other - n
            for x, y in product(permutations(range(1, length)), permutations(range(length - k + 1, n))):
                key = canonical(((0,) + x, (length - k,) + y))
                if key not in seen:
                    seen.add(key)
                    yield tuple(sorted(key, key=len, reverse=True))


@cache
def partitions(n):
    """Compute the constant cuts of each graph on n labels by addition of one edge at a time."""
    family = {constant(n, 0, 0)}
    for i, j in combinations(range(n), 2):
        mask = constant(n, i, j)
        family.update({s & mask for s in family})
    return sorted(family, key=int.bit_count, reverse=True)


def exteriors(n, words):
    """Keep maximal sets of constant cuts that avoid all two-side cuts."""
    equal = [constant(n, i, j) for w in words for i, j in sides(w)]
    small = sum(
        1 << c for c in range(1, 1 << (n - 1))
        if sum((s >> c) & 1 == 0 for s in equal) < 4
    )
    kept = []
    for mask in partitions(n):
        if mask & small or any(mask & old == mask for old in kept):
            continue
        kept.append(mask)
        yield mask


def verify_pair(n, words):
    """Choose the first state before the second colors. Leave at most two requests in distinct rows."""
    width = 1 << (n - 1)
    first, second = (row_failures(n, w) for w in words)
    total = 0
    for mask in exteriors(n, words):
        forbidden = mask | mask << width | mask << (2 * width)

        def permitted(x):
            if x & forbidden or x.bit_count() > 2:
                return False
            return all(((x >> (r * width)) & ((1 << width) - 1)).bit_count() <= 1
                       for r in range(3))

        for i, left in enumerate(first):
            if not any(all(any(permitted(u & v) for v in right) for right in second)
                       for u in left):
                raise ArithmeticError(words, mask, palettes(len(words[0]))[i])
        total += 1
    return total, total * len(first) * len(second)


if __name__ == "__main__":
    for size in range(2, 8):
        checks = [verify_pair(size, words) for words in pairs(size)]
        print("pairs", size, len(checks), sum(m for m, _ in checks), sum(t for _, t in checks))
    for size in range(2, 8):
        cases = [verify(size, words) for words in triples(size)]
        print("triples", size, len(cases), sum(cases))
