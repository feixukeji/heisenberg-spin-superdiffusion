"""Lemma 8.4 by exact diagonalisation: <Y, J(s)> stays near sqrt(2) until the light cone
reaches the cut-off."""
import numpy as np
from common_sun import *


def run(N, L, l, ts):
    K, phi = setup(N); d = N**L; k = [[site(A, x, L, N) for A in K] for x in range(L)]
    rmax = l + 3 * max(1, l // 3) - 2
    assert rmax <= (L - 1) // 2
    _, w = cutoff(l, rmax)
    J = sum(np.sqrt(2) * cr(phi, 0, k[x], k[(x + 1) % L]) for x in range(L)).toarray()
    Y = sum(w[r] * cr(phi, 0, k[x], k[(x + r) % L]) for x in range(L) for r in range(1, rmax + 1)).toarray()
    H = sum(perm(x, (x + 1) % L, L, N) for x in range(L)).toarray(); e, U = np.linalg.eigh(H)
    f = lambda A: U.conj().T @ A @ U
    X = (f(Y).conj() * f(J)).real / d / L; D = e[:, None] - e[None, :]
    v = [(X * np.cos(D * t)).sum() for t in ts]
    print(f"N={N} L={L} l={l}: " + " ".join(f"{t}:{x/np.sqrt(2):.6f}" for t, x in zip(ts, v)) + "   (divided by sqrt 2)")
    return v


ts = [0, .1, .2, .3, .5, .75, 1]
for N, L, l in ((2, 9, 2), (3, 7, 1), (4, 5, 1)):
    v = run(N, L, l, ts)
    assert abs(v[0] - np.sqrt(2)) < 1e-10 and abs(v[1] / np.sqrt(2) - 1) < .02
print("PASS")
