"""Section 8.3 for N = 3: the identity (5.1) for the SU(N) charge, the Schur property of covariant
families (Lemma 8.2(i)), and the norm formulas ||(P*K_y)^a|| = ||P||, ||(R*j_y)^a|| = sqrt2 ||R||."""
import numpy as np
from scipy.sparse import identity
from common_sun import *
N, L = 3, 6; K, phi = setup(N); n = N * N - 1; d = N**L; aa = (0, 7)
k = [[site(A, x, L, N) for A in K] for x in range(L)]
H = sum(perm(x, (x + 1) % L, L, N) for x in range(L)).toarray(); e, U = np.linalg.eigh(H); D = e[:, None] - e[None, :]
f = lambda A: U.conj().T @ (A.toarray() if hasattr(A, 'toarray') else A) @ U        # energy basis
ev = lambda A, t: np.exp(1j * D * t) * A


def ker(t):
    with np.errstate(all='ignore'):
        return np.where(abs(D) > 1e-10, (np.exp(1j * D * t) - 1) / (1j * D), t)


kE = [[f(A) for A in k[x]] for x in range(L)]
j = [[np.sqrt(2) * cr(phi, a, kE[x], kE[(x + 1) % L]) for a in range(n)] for x in range(L)]
w = np.array([0, 1, .6, 0, 0, 0]); v = np.array([0] + [w[r] - w[r + 1] for r in range(1, 5)])
R = 2
m = [[sum(v[r] * (kE[(x + r + 1) % L][c] + kE[(x - r) % L][c]) for r in range(1, R + 1)) for c in range(n)] for x in range(L)]
md = [[sum(v[r] * (j[(x + r) % L][c] - j[(x + r + 1) % L][c] + j[(x - r - 1) % L][c] - j[(x - r) % L][c])
           for r in range(1, R + 1)) for c in range(n)] for x in range(L)]
t = .7; a = 7
Y = sum(w[r] * cr(phi, a, kE[x], kE[(x + r) % L]) for x in range(L) for r in range(1, R + 1))
kt = ker(t); Ft = sum(cr(phi, a, [kt * q for q in j[x]], [ev(q, t) for q in m[x]]) for x in range(L))
xs, ws = np.polynomial.legendre.leggauss(7); xs = (xs + 1) * t / 2; ws = ws * t / 2; G = 0
for u, wt in zip(xs, ws):
    ku = ker(u); G = G + wt * sum(cr(phi, a, [ku * q for q in j[x]], [ev(q, u) for q in md[x]]) for x in range(L))
err = abs(ev(Y, t) - Y - Ft + G).max()
print("Y(t) - Y = F(t) - int G:", err, "  size of Y(t) - Y:", abs(ev(Y, t) - Y).max()); assert err < 1e-9
rng = np.random.default_rng(0)


def cov(sites, LL):
    """a random covariant family on the given sites, built from permutations and K"""
    ps = [identity(N**LL, format='csr')]; g = [perm(x, y, LL, N) for i, x in enumerate(sites) for y in sites[i + 1:]]
    ps += g + [p @ q for p in g for q in g]; kk = [[site(A, x, LL, N) for A in K] for x in sites]
    cs = [(rng.normal() + 1j * rng.normal(), p, w) for p in ps for w in range(len(sites))]
    out = []
    for b in range(n):
        A = sum(c * (p @ kk[w][b]) for c, p, w in cs); out.append((A + A.conj().T) / 2)
    return out


LL = 6; dd = N**LL; q = [[site(A, x, LL, N) for A in K] for x in range(LL)]; n2 = lambda A: ip(A, A, dd).real
P = {y: cov([y - 3, y - 2, y - 1], LL) for y in (3, 4)}
g = np.array([[ip(A, B, dd) for B in P[3]] for A in P[3]])
dev = abs(g - g[0, 0] * np.eye(n)).max() / abs(g[0, 0])
print("Gram matrix of a covariant family, distance from a multiple of 1:", dev); assert dev < 1e-9
for a in aa:
    s = n2(sum(cr(phi, a, P[y], q[y]) for y in P)); r = sum(n2(P[y][a]) for y in P)
    print(f"component {a}: (P*K_y) {abs(s-r)/r:.1e}", end="; "); assert abs(s - r) < 1e-9 * r
    jj = {y: [np.sqrt(2) * cr(phi, c, q[y], q[y + 1]) for c in range(n)] for y in P}
    s = n2(sum(cr(phi, a, P[y], jj[y]) for y in P)); r = 2 * sum(n2(P[y][a]) for y in P)
    print(f"(P*j_y) {abs(s-r)/r:.1e}"); assert abs(s - r) < 1e-9 * r
print("PASS")
