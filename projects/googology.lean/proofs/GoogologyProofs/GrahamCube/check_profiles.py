"""Reproduce the external five-cube data for the conditional 109-bit estimate.

This is a numerical cross-check, not a Lean proof of ProfileBounds.
Requires python-sat; does not read the six-cube proof files.
"""
from collections import Counter
from itertools import combinations
from math import comb, factorial

from pysat.solvers import Solver


def five():
    ids = {}

    def edge(x, y):
        x, y = sorted((x, y))
        key = (x & (x ^ y), y & (x ^ y))
        return ids.setdefault(key, len(ids) + 1)

    boxes = set()
    for x in range(32):
        for a, b in combinations(range(1, 32), 2):
            if a & b:
                continue
            points = (x, x ^ a, x ^ b, x ^ a ^ b)
            boxes.add(tuple(sorted({edge(i, j) for i, j in combinations(points, 2)})))
    assert (len(ids), len(boxes)) == (121, 330)
    clauses = [[sign * i for i in box] for box in sorted(boxes) for sign in (1, -1)]
    short, long, nine = [], [], []
    for (x, y), i in ids.items():
        w = ((x ^ y) & 15).bit_count()
        if (x ^ y) & 16:
            if w <= 1:
                nine.append(i)
        elif w == 2:
            short.append(i)
        elif w > 2:
            long.append(i)
    assert (len(short), len(long), len(nine)) == (12, 24, 9)
    return edge, clauses, short, long, nine


def project(rules, variables, name):
    with Solver(name=name, bootstrap_with=rules) as solver:
        while solver.solve():
            model = set(solver.get_model())
            result = tuple(i if i in model else -i for i in variables)
            assert all(i in model for i in result)
            solver.add_clause([-i for i in result])
            yield result
        assert solver.get_status() is False


def enumerate_profiles(name):
    edge, cnf, short, long, nine = five()
    profiles = {}
    pairs = [(edge(0, 1 | (1 << j)), edge(1, 1 << j)) for j in range(1, 4)]
    for m in (2, 3, 4):
        # Majority first. Reflect axes against axis zero, sort the resulting
        # pairs inside each colour class, leaving the first axis fixed.
        rules = cnf + [[edge(0, 1 << i) * (1 if i < m else -1)] for i in range(4)]
        rules.extend([[-a, b] for a, b in pairs])
        for j in (1, 2):
            if j + 1 != m:
                rules.extend([[-a, b] for a, b in zip(pairs[j - 1], pairs[j])])
        for prefix in project(rules, short, name):
            assert m != 2, 'the factor of two below would overcount balanced axes'
            sub = rules + [[v] for v in prefix]
            sizes = [sum(i in prefix for i in pair) for pair in pairs]
            copies = 2 * comb(4, m)
            for group in (sizes[:m - 1], sizes[m - 1:]):
                copies *= factorial(len(group)) * (2 ** group.count(1))
                for n in Counter(group).values():
                    copies //= factorial(n)
            k = sum(1 for _ in project(sub, long, name))
            r = len(set(project(sub, nine, name)))
            profiles[m, prefix] = (copies, k, r)
    return profiles


def main():
    first = enumerate_profiles('cadical195')
    second = enumerate_profiles('glucose4')
    if len(first) != 67 or first != second:
        raise ValueError('five-cube projections disagree')
    counts = Counter()
    for copies, k, r in first.values():
        counts[r] += copies * k
    base = capacity = 0
    print('records, tables, weight, intercept')
    for r, count in sorted(counts.items()):
        w, a = min([(330, 3960), (110, 5280), (55, 6600), (22, 9240), (5, 17160)],
                   key=lambda pair: pair[1] * 2**84 + pair[0] * r**3 * 2**75)
        print(r, count, w, a)
        base += a * count
        capacity += w * r**3 * count
    assert sum(counts.values()) == 6341952
    assert sum(count * r**3 for r, count in counts.items()) == 745939194912
    assert (base, capacity) == (49790505600, 7977044589888)
    gap = 1980 * 2**109 - (1980 * 2**40 + base * 2**84 + capacity * 2**75)
    print('base, capacity, gap:', base, capacity, gap)
    assert gap > 0


if __name__ == '__main__':
    main()
