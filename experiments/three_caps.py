"""Certify the joint component bound for three cyclic words of length at most five."""

from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement, pairwise, permutations, product
from operator import and_

from scipy.optimize import linprog

from triple_hull import integer_scale


def sides(word):
    """Return the successive pairs, with the last pair across the start."""
    return pairwise(word + word[:1])


@cache
def frames(word):
    """Allow both directions and all starting positions."""
    return {x[i:] + x[:i] for x in (word, word[::-1]) for i in range(len(x))}


def canonical(words):
    """Minimize over word orders and frames. Number the labels in order of first visits."""
    candidates = [((), words)]
    best = []
    while candidates[0][1]:
        extensions = defaultdict(list)
        for prefix, rest in candidates:
            for i, w in enumerate(rest):
                for x in frames(w):
                    labels = {v: j for j, v in enumerate(dict.fromkeys(prefix + x))}
                    key = tuple(labels[v] for v in x)
                    extensions[key].append((prefix + x, rest[:i] + rest[i + 1:]))
        best.append(min(extensions))
        candidates = extensions[best[-1]]
    return tuple(best)


@cache
def constant(n, i, j):
    """Bit s records equality at i and j on the nonempty shore s without vertex n-1."""
    return sum(1 << s for s in range(1, 1 << (n - 1)) if ((s >> i) ^ (s >> j)) & 1 == 0)


def deficit(mask):
    """A graph with c components admits 2^(c-1) minus one nonzero constant shores."""
    return mask.bit_count().bit_length()


def triples(n):
    """Enumerate compressed simple words with each cut of size at least four."""
    def cycles(vertices):
        start, *tail = vertices
        for order in permutations(tail):
            if order <= order[::-1]:
                yield (start,) + order

    seen = set()
    for lengths in combinations_with_replacement(range(2, min(n, 5) + 1), 3):
        # Each label must occur in at least two words. The three omitted sets are disjoint.
        if sum(lengths) < 2 * n:
            continue
        vertices = tuple(range(n))
        groups = []
        start = 0
        for m in lengths:
            stop = start + n - m
            groups.append(cycles(vertices[:start] + vertices[stop:]))
            start = stop
        for words in product(*groups):
            key = canonical(words)
            if key in seen:
                continue
            seen.add(key)
            sides_all = [constant(n, i, j) for w in words for i, j in sides(w)]
            if all(sum(1 for z in sides_all if (z >> i) & 1 == 0) >= 4
                   for i in range(1, 1 << (n - 1))):
                yield key


@cache
def selections(n, w):
    """Record the change positions and constant shores for each flip."""
    rows = []
    for tail in product(range(2), repeat=len(w) - 1):
        bits = (0,) + tail
        allowed = [constant(n, 0, 0)] * 2
        changes = sum(1 << j for j in range(len(w)) if bits[j] != bits[j - 1])
        for b, (i, j) in zip(bits, sides(w)):
            allowed[b] &= constant(n, i, j)
        rows.append((changes, tuple(allowed)))
    return rows


def scores(n, words, quotient=None):
    """Sum the four deficits for each parity, also on the specified quotient if present."""
    choices = [selections(n, w) for w in words]
    for (i, a), (j, b), (k, c) in product(*choices):
        changes = i | (j << len(words[0])) | (k << (len(words[0]) + len(words[1])))
        total = [0, 0]
        projected = [0, 0]
        for r, s, u in product(range(2), repeat=3):
            mask = a[r] & b[s] & c[u]
            total[r ^ s ^ u] += deficit(mask)
            if quotient is not None:
                projected[r ^ s ^ u] += deficit(mask & quotient)
        yield changes, total, projected


def certified(values, h, short):
    """Use exact prices on the short positions to bound three times the mean deficit sum."""
    if all(3 * x <= h for _, x in values):
        return True
    if not short:
        return False
    # Each column has mean zero. Only the final integer inequalities certify the result.
    A = [[3 * ((mask >> i) & 1) - 2 for i in short] for mask, _ in values]
    b = [h - 3 * score for _, score in values]
    fit = linprog([0] * len(short), A_ub=A, b_ub=b, bounds=(None, None))
    if not fit.success:
        return False
    weights, scale = integer_scale(fit.x)
    return all(
        sum(x * w for x, w in zip(row, weights, strict=True)) <= right * scale
        for row, right in zip(A, b, strict=True)
    )


def short_runs(words):
    """List the minimal sets of single positions in runs of a word of length five."""
    groups = []
    start = 0
    for w in words:
        k = len(w)
        groups.append(list(combinations(range(start, start + k), max(0, 2 * k - 5))))
        start += k
    for a, b, c in product(*groups):
        yield a + b + c


def expansions(w, required):
    """Restore the loops. A required position stays single."""
    for breaks in combinations(range(1, 5), len(w) - 1):
        runs = [j - i for i, j in pairwise((0,) + breaks + (5,))]
        if all(runs[i] == 1 for i in required):
            yield tuple(x for i, x in enumerate(w) for _ in range(runs[i]))


def unresolved(n, words):
    """Discard only cases with an integer certificate for either parity on each row."""
    h = sum(map(len, words))
    values = [(mask, max(total)) for mask, total, _ in scores(n, words)]
    if 3 * max(s for _, s in values) <= h:
        return
    # A single mandatory change rate often suffices.
    good = set()
    for i in range(h):
        fixed = [x for mask, x in values if not (mask >> i & 1)]
        changed = [x for mask, x in values if mask >> i & 1]
        # A short position must admit each state to have the required rate.
        if not fixed or not changed or max(fixed) + 2 * max(changed) <= h:
            good.add(i)
    for short in short_runs(words):
        if good.intersection(short) or certified(values, h, short):
            continue
        start = 0
        groups = []
        for w in words:
            required = [x - start for x in short if start <= x < start + len(w)]
            groups.append(expansions(w, required))
            start += len(w)
        for expanded in product(*groups):
            yield canonical(expanded)


def triangle(n, words):
    """Find the doubled triangle. Label each part by its absent word."""
    for q in product(range(3), repeat=n):
        for i, w in enumerate(words):
            image = tuple(q[x] for x in w)
            if i in image or min(Counter(image).values()) < 2:
                break
            if sum(x != y for x, y in sides(image)) != 2:
                break
        else:
            return reduce(and_, (constant(n, i, j) for i in range(n) for j in range(i)
                                 if q[i] == q[j]), constant(n, 0, 0))
    return None


# Only these four triples have a separate proof for refinements.
interlaced = {
    "00123 00425 11435",
    "00123 04225 11435",
    "00123 04255 11435",
    "00123 04256 14356",
}


def check(n):
    """Verify all triples on n labels and report the cases that require a choice of parity."""
    count = 0
    candidates = set()
    for words in triples(n):
        count += 1
        candidates.update(unresolved(n, words))
    exceptions = []
    triangles = 0
    for words in sorted(candidates):
        h = sum(i != j for w in words for i, j in sides(w))
        values = [(mask, max(total)) for mask, total, _ in scores(n, words)]
        if certified(values, h, range(15)):
            continue
        anchor = triangle(n, words)
        if anchor is None:
            name = " ".join("".join(map(str, w)) for w in words)
            if name not in interlaced:
                raise ArithmeticError(words)
            exceptions.append(name)
            # The seven-label exception has just one pair of parallel sides.
            anchor = constant(n, 5, 6) if n == 7 else constant(n, 0, 0)
        else:
            triangles += 1
        values = [
            (mask, max(x for x, y in zip(total, smaller) if y == min(smaller)))
            for mask, total, smaller in scores(n, words, anchor)
        ]
        if not certified(values, h, range(15)):
            raise ArithmeticError(words)
    print(n, count, triangles, len(exceptions))
    for name in exceptions:
        print(name)


if __name__ == "__main__":
    for size in range(3, 8):
        check(size)
