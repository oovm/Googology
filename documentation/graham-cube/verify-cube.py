"""Independent finite checks for the two cube bounds. See graham-cube-matching-slices.md."""
import argparse
import gzip
import hashlib
from itertools import combinations, product
from pathlib import Path


def directions():
    from pysat.solvers import Solver

    def canonical(a):
        return max(a, tuple(-v for v in a))

    reps = sorted({canonical(d) for d in product((-1, 0, 1), repeat=6) if any(d)})
    index = {a: i for i, a in enumerate(reps, 1)}
    clauses = []
    for a, b in combinations(reps, 2):
        if any(x * y for x, y in zip(a, b)):
            continue
        c = canonical(tuple(x + y for x, y in zip(a, b)))
        d = canonical(tuple(x - y for x, y in zip(a, b)))
        row = [index[x] for x in (a, b, c, d)]
        clauses.extend([row, [-v for v in row]])
    if (len(index), len(clauses)) != (364, 3542):
        raise ValueError('unexpected direction or constraint count')
    print('variables:', len(index), 'clauses:', len(clauses), flush=True)
    for name in ('cadical195', 'glucose4'):
        with Solver(name=name, bootstrap_with=clauses) as sat:
            if sat.solve() is not False:
                raise RuntimeError(f'{name}: expected UNSAT')
            print(name, 'UNSAT', flush=True)


def coloring(path):
    import numpy as np

    raw = gzip.decompress(path.read_bytes())
    digest = '08777d6c5a165a0770601d4ac9ff2140c8be64a677d81ee2e532a150c7688b0f'
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError('expected the uncompressed det.c3wrc4.12 matrix')
    n = 12
    size = 1 << n
    c = np.frombuffer(raw, dtype=np.uint8).reshape(size, size + 1)[:, :size].copy()
    if not (np.array_equal(c, c.T) and (c.diagonal() == ord('*')).all()
            and ((c == ord('0')) | (c == ord('1'))).sum() == size * (size - 1)):
        raise ValueError('not a symmetric two-color matrix')
    vertices = np.arange(size, dtype=np.int32)
    masks = [vertices[(vertices >= 2**i) & (vertices < 2**(i+1))] for i in range(n)]
    checked = bad = 0
    # Choose the highest set bits of two disjoint flip masks in increasing order.
    # Zeroing both bits in x picks the smallest of the four vertices, uniquely.
    for i, j in combinations(range(n), 2):
        x = vertices[(vertices & ((1 << i) | (1 << j))) == 0]
        a, b = np.nonzero((masks[i][:, None] & masks[j][None, :]) == 0)
        p, q = masks[i][a], masks[j][b]
        checked += len(p) * len(x)
        for start in range(0, len(p), 192):
            left, right = p[start:start+192, None], q[start:start+192, None]
            y, z = x ^ left, x ^ right
            w = y ^ right
            u, v = np.nonzero((c[x, y] == c[x, z]) & (c[x, y] == c[x, w]))
            color = c[x[v], y[u, v]]
            yy, zz, ww = y[u, v], z[u, v], w[u, v]
            bad += int(((color == c[yy, zz]) & (color == c[yy, ww])
                        & (color == c[zz, ww])).sum())
    print('rectangles:', checked, 'monochromatic:', bad)
    if checked != size * (3**n - 2 * size + 1) // 8 or bad:
        raise RuntimeError('the lower-bound check failed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    tasks = parser.add_subparsers(dest='mode', required=True)
    tasks.add_parser('directions')
    tasks.add_parser('coloring').add_argument('archive', type=Path)
    args = parser.parse_args()
    if args.mode == 'directions':
        directions()
    else:
        coloring(args.archive)
