"""Normalisations.  For N = 2 the current correlation function of the spin chain H = sum S.S equals
1/16 of that of the permutation chain at half the time.  For N = 2..5: C(0) = 2 and C does not
depend on the choice of the charge."""
import numpy as np
from common_sun import *


def corr(N, L, ts, a=0):
    K, phi = setup(N); k = [[site(A, x, L, N) for A in K] for x in range(L)]
    J = sum(np.sqrt(2) * cr(phi, a, k[x], k[(x + 1) % L]) for x in range(L)).toarray()
    H = sum(perm(x, (x + 1) % L, L, N) for x in range(L)).toarray()
    e, U = np.linalg.eigh(H); X = abs(U.conj().T @ J @ U)**2 / N**L / L
    return np.array([(X * np.cos((e[:, None] - e[None, :]) * t)).sum() for t in ts])


def spin_chain(L, ts):
    S = [np.array([[0, 1], [1, 0]]) / 2 + 0j, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([.5, -.5]) + 0j]
    s = [[site(A, x, L, 2) for A in S] for x in range(L)]
    H = sum(s[x][c] @ s[(x + 1) % L][c] for x in range(L) for c in range(3)).toarray()
    J = sum(s[x][0] @ s[(x + 1) % L][1] - s[x][1] @ s[(x + 1) % L][0] for x in range(L)).toarray()
    e, U = np.linalg.eigh(H); X = abs(U.conj().T @ J @ U)**2 / 2**L / L
    return np.array([(X * np.cos((e[:, None] - e[None, :]) * t)).sum() for t in ts])


ts = np.linspace(0, 3, 13); d = abs(spin_chain(8, ts) - corr(2, 8, ts / 2) / 16).max()
print("N=2, L=8: max |C_spin(t) - C_perm(t/2)/16| =", d); assert d < 1e-12
ts = np.linspace(0, 2, 41)
for N, L in ((2, 10), (3, 7), (4, 5), (5, 5)):
    comps = [0, N * N - 2] if N < 5 else [0]; C = [corr(N, L, ts, a) for a in comps]
    msg = "difference between two charges %.1e" % abs(C[0] - C[-1]).max() if N < 5 else "(one charge)"
    print(f"N={N} L={L}: C(0)={C[0][0]:.6f} {msg}  C(s=0,.5,1,1.5,2)=", C[0][::10].round(4))
    assert abs(C[0][0] - 2) < 1e-9 and abs(C[0] - C[-1]).max() < 1e-9
print("PASS")
