"""Check the asymmetric six-cube lemma and count repeatable four-cube profiles."""
import argparse
from collections import Counter
from itertools import combinations
from math import comb, factorial

from pysat.solvers import Solver


def check(test, message):
    if not test:
        raise ValueError(message)


def cube(dimension, horizontal=1, vertical=0):
    # Low bits 0..3 form the common four-cube. Bit 4 selects the row,
    # bit 5 the column. A parallel direction normally forgets every
    # common bit; in dimension six two kinds of edges can retain one.
    ids, edges, constraints = {}, {}, set()
    vertices = range(1 << dimension)
    for x, y in combinations(vertices, 2):
        flip = x ^ y
        mask = flip
        if dimension == 6:
            weight = (flip & 15).bit_count()
            if flip & 48 == 16 and weight > horizontal:
                mask |= 32
            if flip & 48 == 32 and weight > vertical:
                mask |= 16
        key = x & mask, y & mask
        edges[x, y] = ids.setdefault(key, len(ids) + 1)

    def edge(x, y):
        return edges[min(x, y), max(x, y)]

    count = 0
    # x and y are opposite corners. Enumerate the other diagonal u,v
    # with x the least vertex of the four and u < v.
    for x, y in combinations(vertices, 2):
        flip = x ^ y
        sub = (flip - 1) & flip
        while sub:
            u, v = x ^ sub, y ^ sub
            if x < u < v:
                count += 1
                row = {edge(a, b) for a, b in combinations((x, y, u, v), 2)}
                constraints.add(tuple(sorted(row)))
            sub = (sub - 1) & flip
    cnf = []
    for row in sorted(constraints):
        cnf.extend([list(row), [-a for a in row]])
    check(count == (1 << dimension) * (3**dimension - 2**(dimension+1) + 1) // 8,
          'wrong rectangle count')
    return ids, count, cnf, edge


def normalize(edge, m):
    # Put the majority color first, reflect axes 1..3 relative to 0,
    # then sort within each axis color class, leaving axis 0 in place.
    def pair(j):
        return edge(0, 1 | (1 << j)), edge(1, 1 << j)

    clauses = [[edge(0, 1 << i) * (1 if i < m else -1)] for i in range(4)]
    clauses += [[-p, q] for p, q in map(pair, range(1, 4))]
    for i in (1, 2):
        if i + 1 != m:
            clauses.extend([[-p, q] for p, q in zip(pair(i), pair(i+1))])
    return clauses


def witness():
    # Bit j-1 gives the color of the j-th class in lexicographic first-edge order.
    word = int('ac2802ee64074044003f3322720625a2052545613845e03a47b84545c00b48aa'
               '618a9861a21a00da20440a50384c1888c40a018711140605e878bbf3474f4c0f4cb', 16)
    ids, count, cnf, edge = cube(6, horizontal=0, vertical=0)
    check((len(ids), len(cnf)) == (524, 4630), 'wrong relaxed counts')
    color = lambda a, b: (word >> (edge(a, b) - 1)) & 1
    # Independent rectangle enumeration by two disjoint flips; do not use the clauses.
    seen = 0
    for p, q in combinations(range(1, 64), 2):
        if p & q:
            continue
        for x in range(64):
            square = (x, x ^ p, x ^ q, x ^ p ^ q)
            if x == min(square):
                colors = {color(i, j) for i, j in combinations(square, 2)}
                check(len(colors) == 2, 'monochromatic rectangle in relaxed witness')
                seen += 1
    check(seen == count == 4816, 'incomplete enumeration')
    print('1+1 witness:', seen, 'rectangles, none monochromatic')


def lemma(name):
    ids, count, cnf, edge = cube(6)
    check((len(ids), count, len(cnf)) == (516, 4816, 4622), 'wrong six-cube counts')
    for m in (2, 3, 4):
        with Solver(name=name, bootstrap_with=cnf + normalize(edge, m)) as sat:
            check(sat.solve() is False, f'unexpected result for m={m}')
            print(name, 'm =', m, 'UNSAT', flush=True)


def enumerate_on(clauses, variables, name):
    # Only the chosen projection is blocked, regardless of the extension.
    with Solver(name=name, bootstrap_with=clauses) as sat:
        while True:
            result = sat.solve()
            if result is False:
                return
            check(result is True, 'unknown SAT result')
            model = sat.get_model()
            selected = [model[v - 1] for v in variables]
            check([abs(x) for x in selected] == variables, 'unordered model')
            sat.add_clause([-x for x in selected])
            yield selected


def multiplicity(edge, m, selected):
    weights = [int(edge(0, 1 | (1 << j)) in selected) + int(edge(1, 1 << j) in selected)
               for j in range(1, 4)]
    factor = 2 * comb(4, m)
    for part in (weights[:m-1], weights[m-1:]):
        perms = factorial(len(part))
        for n in Counter(part).values():
            perms //= factorial(n)
        factor *= perms * (1 << part.count(1))
    return factor


def profiles(name):
    ids, count, cnf, edge = cube(5)
    check((len(ids), count, len(cnf)) == (121, 720, 660), 'wrong five-cube counts')
    short, long, nine = [], [], []
    for (x, y), var in ids.items():
        weight = ((x ^ y) & 15).bit_count()
        if (x ^ y) & 16:
            if weight <= 1:
                nine.append(var)
        elif weight == 2:
            short.append(var)
        elif weight >= 3:
            long.append(var)
    check((len(short), len(long), len(nine)) == (12, 24, 9), 'wrong projections')
    total = capacity = 0
    for m in (2, 3, 4):
        cases = normalized = restored = limit = 0
        rules = cnf + normalize(edge, m)
        for fixed in enumerate_on(rules, short, name):
            cases += 1
            extended = rules + [[v] for v in fixed]
            k = sum(1 for _ in enumerate_on(extended, long, name))
            r = sum(1 for _ in enumerate_on(extended, nine, name))
            copies = multiplicity(edge, m, fixed)
            normalized += k
            restored += k * copies
            limit += k * copies * r**3
        print(m, cases, normalized, restored, limit, flush=True)
        total += restored
        capacity += limit
    check((total, capacity) == (6341952, 745939194912), 'wrong profile counts')
    check_budget(total, capacity, 25, 86)


def check_budget(k, capacity, a, b):
    rows, cols = 1 << a, 1 << b
    q, r = divmod(rows, k)
    per_column = k * comb(q, 3) + r * comb(q, 2)
    lower = (cols - 2**40) * per_column
    upper = comb(rows, 3) * capacity
    print(a, b, per_column, lower, upper, flush=True)
    check(lower > upper, 'pigeonhole estimate failed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('task', choices=['lemma', 'profiles', 'witness'])
    parser.add_argument('--solver', choices=['cadical195', 'glucose4'], default='cadical195')
    args = parser.parse_args()
    if args.task == 'witness':
        witness()
    elif args.task == 'lemma':
        lemma(args.solver)
    else:
        profiles(args.solver)
