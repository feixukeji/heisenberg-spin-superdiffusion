"""Lemma 2.1 for the permutation chain (N = 2, 3): the bound
||alpha^{k+1}_t(j) - alpha^k_t(j)||_2 <= ||j||_2 (4t)^{k+1}/(k+1)!, computed exactly."""
import math
import numpy as np
from common_sun import *
for N, kmax in ((2, 4), (3, 2)):
    L = 2 * kmax + 2; K, phi = setup(N); c = kmax
    j = np.sqrt(2) * cr(phi, 0, [site(A, c, L, N) for A in K], [site(A, c + 1, L, N) for A in K]).toarray()

    def al(k, t):
        H = sum(perm(x, x + 1, L, N) for x in range(c - k, c + k + 1)).toarray()
        e, U = np.linalg.eigh(H); u = (U * np.exp(1j * e * t)) @ U.conj().T
        return u @ j @ u.conj().T

    for t in (.1, .25, .5):
        A = [al(k, t) for k in range(kmax + 1)]
        r = [np.sqrt(ip(A[k + 1] - A[k], A[k + 1] - A[k], N**L).real) / (np.sqrt(2) * (4 * t)**(k + 1) / math.factorial(k + 1))
             for k in range(kmax)]
        print(f"N={N} t={t}: actual/bound =", " ".join(f"{x:.3f}" for x in r)); assert max(r) <= 1
print("PASS")
