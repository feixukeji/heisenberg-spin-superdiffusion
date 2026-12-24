"""Lemma 8.1 and Lemma 8.3 for N = 2..5: the basis K^a, the structure constants, the formula for
the permutation, the three identities, and the equation of motion with random weights
(all components for N <= 3, three components for N = 4, 5)."""
import numpy as np
from scipy.sparse import identity
from common_sun import *
rng = np.random.default_rng(1)
for N, L in ((2, 7), (3, 6), (4, 5), (5, 5)):
    K, phi = setup(N); n = N * N - 1; d2 = N * N
    g = np.sqrt(2) * N * phi
    e = [abs(np.array([[np.trace(A @ B) / N for B in K] for A in K]) - np.eye(n)).max(),
         max(abs(comm(K[a], K[b]) - 1j * sum(g[a, b, c] * K[c] for c in range(n))).max() for a in range(n) for b in range(n)),
         abs(np.einsum('abc,dbc->ad', phi, phi) - np.eye(n)).max()]
    P = perm(0, 1, 2, N); k0 = [site(A, 0, 2, N) for A in K]; k1 = [site(A, 1, 2, N) for A in K]
    e.append(smax(P - (identity(d2) + sum(A @ B for A, B in zip(k0, k1))) / N))
    j = [np.sqrt(2) * cr(phi, a, k0, k1) for a in range(n)]
    e.append(max(smax(1j * comm(P, k0[a]) + j[a]) for a in range(n)))                    # i[P,K_x] = -j_x
    e.append(max(smax(j[a] + 1j * P @ (k0[a] - k1[a])) for a in range(n)))               # j = -iP(K_x - K_{x+1})
    e.append(max(smax(1j * comm(P, cr(phi, a, k0, k1)) - np.sqrt(2) * (k0[a] - k1[a])) for a in range(n)))
    G = np.array([[ip(A, B, d2) for B in j] for A in j]); e.append(abs(G - 2 * np.eye(n)).max())
    nj = max(np.linalg.norm(A.toarray(), 2) for A in j)
    print(f"N={N}: tr(KK) {e[0]:.1e}; [K,K] {e[1]:.1e}; sum phi^2 {e[2]:.1e}; P=(1+K.K)/N {e[3]:.1e}; "
          f"i[P,K_x]=-j_x {e[4]:.1e}; j=-iP(K-K') {e[5]:.1e}; contact identity {e[6]:.1e}; "
          f"tr(j^a j^b)=2 delta {e[7]:.1e}; max||j||/sqrt(2N)={nj/np.sqrt(2*N):.3f}")
    assert max(e) < 1e-12 and nj <= 2 * np.sqrt(N) + 1e-9
    k = [[site(A, x, L, N) for A in K] for x in range(L)]; H = sum(perm(x, (x + 1) % L, L, N) for x in range(L))
    R = L - 2; D = lambda A: 1j * comm(H, A)
    w = np.zeros(L + 2); w[1:R + 1] = rng.random(R); v = np.zeros(L + 2); v[1:R + 1] = w[1:R + 1] - w[2:R + 2]
    comps = range(n) if N <= 3 else [0, 1, n - 1]
    J = [[np.sqrt(2) * cr(phi, a, k[x], k[(x + 1) % L]) for a in range(n)] for x in range(L)]
    m = [[sum(v[r] * (k[(x + r + 1) % L][c] + k[(x - r) % L][c]) for r in range(1, R + 1)) for c in range(n)] for x in range(L)]
    e = [max(smax(D(k[x][a]) - J[(x - 1) % L][a] + J[x][a]) for x in range(L) for a in comps)]
    big = 0; bad = 0
    for a in comps:
        Y = sum(w[r] * cr(phi, a, k[x], k[(x + r) % L]) for x in range(L) for r in range(1, R + 1))
        Fm = sum(cr(phi, a, J[x], m[x]) for x in range(L))
        bad = max(bad, smax(D(Y) - Fm)); big = max(big, smax(Fm))
    a = comps[-1]; h = (L - 1) // 2
    Y = sum(w[r] * cr(phi, a, k[x], k[(x + r) % L]) for x in range(L) for r in range(1, h + 1))
    JJ = sum(J[x][a] for x in range(L)); d = N**L
    e += [bad, abs(ip(Y, Y, d) / L - (w[1:h + 1]**2).sum()), abs(ip(Y, JJ, d) / L - np.sqrt(2) * w[1])]
    print(f"   ring L={L}: continuity {e[0]:.1e}; i[H,Y_w] {e[1]:.1e} (largest entry {big:.2f}); "
          f"||Y||^2 - sum w^2 {e[2]:.1e}; <Y,J> - sqrt2 w(1) {e[3]:.1e}")
    assert max(e) < 1e-11
print("PASS")
