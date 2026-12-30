"""Optional regeneration for Grid*.bin, Grid.cnf and Grid.wit.

Requires python-sat 1.9.dev28, Python 3.12 and rustc. The ordinary Lean
build only reads the checked-in data. Output is written to a fresh directory.
"""

import argparse
from itertools import combinations, permutations
from pathlib import Path
import subprocess
import sys

from pysat.solvers import Solver


def grid():
    # First-occurrence order on unordered edges. Drop common bits except
    # when the 9+1 hypothesis explicitly allows the two colours to differ.
    ids, labels, boxes = {}, {}, {}
    for x, y in combinations(range(64), 2):
        flip = mask = x ^ y
        weight = (flip & 15).bit_count()
        if flip & 48 == 16 and weight > 1:
            mask |= 32
        if flip & 48 == 32 and weight > 0:
            mask |= 16
        labels[x, y] = ids.setdefault((x & mask, y & mask), len(ids) + 1)

    def edge(x, y):
        return labels[min(x, y), max(x, y)]

    for x in range(64):
        for a, b in combinations(range(1, 64), 2):
            if a & b:
                continue
            points = (x, x ^ a, x ^ b, x ^ a ^ b)
            row = tuple(sorted({edge(i, j) for i, j in combinations(points, 2)}))
            boxes.setdefault(row, points)
    assert (len(ids), len(boxes)) == (516, 2311)
    return edge, {v: k for k, v in ids.items()}, boxes


def perm(x, p, t):
    return sum(((x >> i) & 1) << p[i] for i in range(4)) ^ t


def prefixes(edge, inv):
    order = [edge(0, 1 << i) for i in range(4)]
    pairs = list(combinations(range(4), 2))
    for i, j in pairs:
        order.extend([edge(0, (1 << i) + (1 << j)), edge(1 << i, 1 << j)])
    moves, cuts = [], {}
    for p in permutations(range(4)):
        for t in range(8):
            dest = [edge(perm(x, p, t), perm(y, p, t)) for x, y in (inv[i] for i in order)]
            for sign in [1, -1]:
                moves.append(([sign * i for i in dest], (p, t, sign, dest)))

    def visit(vals):
        k = len(vals)
        known = dict(zip(order, vals))
        for tr, witness in moves:
            for i, b in enumerate(vals):
                j = tr[i]
                if abs(j) not in known:
                    break
                if b != known[abs(j)] * (1 if j > 0 else -1):
                    if b < 0:
                        cuts[tuple(-a * b for a, b in zip(order, vals))] = witness
                        return
                    break
        if k == 16:
            return
        for b in [1, -1]:
            # Already forbidden by a two-axis rectangle.
            if k >= 5 and k % 2 and vals[-1] == b and all(vals[i] == b for i in pairs[(k - 5) // 2]):
                continue
            visit(vals + [b])

    visit([])
    assert len(cuts) == 322
    return order, cuts


def mask(clause):
    return tuple(sum(1 << abs(i) for i in set(clause) if sign * i > 0) for sign in [1, -1])


def pack(values, bits):
    return sum(v << (i * bits) for i, v in enumerate(values))


def premises(out):
    edge, inv, boxes = grid()
    order, cuts = prefixes(edge, inv)
    rules = []
    with (out / 'Grid.wit').open('w', encoding='ascii', newline='\n') as fp:
        print(pack([0] + [x + 64 * y for x, y in inv.values()], 12), file=fp)
        for row, points in sorted(boxes.items()):
            for sign in [1, -1]:
                rules.append([sign * v for v in row])
                print(int(sign > 0), *points, *(edge(i, j) for i, j in combinations(points, 2)), file=fp)
        for clause, (p, t, sign, dest) in cuts.items():
            rules.append(clause)
            code = pack([p.index(i) for i in range(4)], 2)
            print(2, code, t, int(sign < 0), *dest, file=fp)
    with (out / 'Grid.cnf').open('w', encoding='ascii', newline='\n') as fp:
        for c in rules:
            print(*mask(c), file=fp)
    return order, rules


def emit(buf, x):
    while x >= 128:
        buf.append((x & 127) + 128)
        x >>= 7
    buf.append(x)


def encode(rules, trace):
    # Keep actual resolvents even when strictly stronger than learned clauses.
    db = [(0, 0)] + list(map(mask, rules))
    ren = {i: i for i in range(len(db))}
    buf = bytearray()
    steps = 0
    for line in trace:
        i, *items = map(int, line.split())
        if not items:
            continue
        start = ren[items[0]]
        a, b = db[start]
        ops = []
        for k, p in zip(items[1::2], items[2::2], strict=True):
            j = ren[k]
            u, v = db[j]
            t = 1 << abs(p)
            if p > 0:
                if not b & t:
                    continue
                if not u & t:
                    a, b, start, ops = u, v, j, []
                    continue
                a |= u ^ t
                b = (b ^ t) | v
            else:
                if not a & t:
                    continue
                if not v & t:
                    a, b, start, ops = u, v, j, []
                    continue
                a = (a ^ t) | u
                b |= v ^ t
            ops.append((j, abs(p) * 2 + int(p < 0)))
        if not ops:
            ren[i] = start
            continue
        ren[i] = len(db)
        db.append((a, b))
        emit(buf, start)
        emit(buf, len(ops))
        for j, pivot in ops:
            emit(buf, j)
            emit(buf, pivot)
        steps += len(ops)
    assert db[-1] == (0, 0)
    print(len(db) - len(rules) - 1, 'learned clauses;', steps, 'resolutions', flush=True)
    return buf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir()
    exe = out / ('extract.exe' if sys.platform == 'win32' else 'extract')
    subprocess.run(['rustc', '--edition=2021', '-O', Path(__file__).with_name('extract_grid.rs'), '-o', exe],
                   check=True)
    order, common = premises(out)
    for m in [2, 3, 4]:
        rules = common + [[i * (1 if k < m else -1)] for k, i in enumerate(order[:4])]
        path = out / f'grid{m}.drat'
        with Solver(name='g3', bootstrap_with=rules, with_proof=True) as sat:
            if sat.solve() is not False:
                raise ValueError('expected UNSAT')
            with path.open('w', encoding='ascii') as fp:
                for c in rules:
                    print(*c, 0, file=fp)
                print('s', file=fp)
                for line in sat.get_proof():
                    print(line, file=fp)
        subprocess.run([exe, path, '516' if m == 3 else '8'], check=True)
        with Path(str(path) + '.ops').open(encoding='ascii') as trace:
            (out / f'Grid{m}.bin').write_bytes(encode(rules, trace))


if __name__ == '__main__':
    main()
