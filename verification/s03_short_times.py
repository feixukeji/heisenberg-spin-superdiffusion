"""Lemma 3.2 by exact diagonalisation: <Y, J(s)> equals 1/8 until the light cone reaches the
cut-off.  The cut-off is that of equation (3.2)."""
import numpy as np
from common_spin import *


def run(N, l, ts):
    s = spins(N); sp = lambda x: s[x % N]
    b = max(1, l // 3); rmax = l + 3 * b - 2
    assert 2 * rmax + 2 < N
    _, w = cutoff(l, rmax)
    J = sum(cross3(sp(x), sp(x + 1)) for x in range(N)).toarray()
    Y = sum(w[r] * cross3(sp(x), sp(x + r)) for x in range(N) for r in range(1, rmax + 1)).toarray()
    e, U = np.linalg.eigh(ham(s, N).toarray()); f = lambda A: U.conj().T @ A @ U
    X = (f(Y).conj() * f(J)).real / 2**N / N; d = e[:, None] - e[None, :]
    out = [(X * np.cos(d * t)).sum() for t in ts]
    print(f"N={N} l={l} " + " ".join(f"phi({t})={v:.6f}" for t, v in zip(ts, out)))
    return out


ts = [0, .25, .5, 1, 1.5, 2, 3]
res = [run(N, l, ts) for N, l in ((7, 1), (9, 2), (11, 3))]
assert all(abs(r[0] - .125) < 1e-12 for r in res)
dev = [abs(r[2] - .125) for r in res]
print("deviation at s=0.5 for l=1,2,3:", " ".join(f"{d:.2e}" for d in dev))
assert dev[0] > dev[1] > dev[2]
print("PASS")
