"""Section 5: the identity Y(t) - Y = F(t) - int_0^t G (equation (5.1)) on a ring of 8 sites,
and the two norm formulas for orthogonal terms, with random operators on the left."""
import numpy as np
from common_spin import *
N = 8; s = spins(N); sp = lambda x: s[x % N]; H = ham(s, N).toarray()
e, U = np.linalg.eigh(H); d = e[:, None] - e[None, :]


def ev(A, t):
    return U @ (np.exp(1j * d * t) * (U.conj().T @ A @ U)) @ U.conj().T


def integ(A, t):
    with np.errstate(all='ignore'):
        K = np.where(abs(d) > 1e-10, (np.exp(1j * d * t) - 1) / (1j * d), t)
    return U @ (K * (U.conj().T @ A @ U)) @ U.conj().T


j = [[A.toarray() for A in cross(sp(x), sp(x + 1))] for x in range(N)]
S = [[A.toarray() for A in s[x]] for x in range(N)]
w = np.array([0, 1, .8, .3, 0, 0]); v = np.array([w[r] - w[r + 1] if 0 < r < 5 else 0 for r in range(5)])
Y = sum(w[r] * cross3(S[x], S[(x + r) % N]) for x in range(N) for r in range(1, 4))
m = [[sum(v[r] * (S[(x + r + 1) % N][c] + S[(x - r) % N][c]) for r in range(1, 4)) for c in range(3)] for x in range(N)]
md = [[sum(v[r] * (j[(x + r) % N][c] - j[(x + r + 1) % N][c] + j[(x - r - 1) % N][c] - j[(x - r) % N][c])
           for r in range(1, 4)) for c in range(3)] for x in range(N)]
t = .8
at = lambda x, u: [integ(j[x][c], u) for c in range(3)]
Ft = sum(cross3(at(x, t), [ev(A, t) for A in m[x]]) for x in range(N))
xs, ws = np.polynomial.legendre.leggauss(10); xs = (xs + 1) * t / 2; ws = ws * t / 2
G = sum(wt * cross3(at(x, u), [ev(A, u) for A in md[x]]) for u, wt in zip(xs, ws) for x in range(N))
e1 = abs(ev(Y, t) - Y - Ft + G).max()
print("Y(t) - Y = F(t) - int G:", e1, "  size of Y(t) - Y:", abs(ev(Y, t) - Y).max())
rng = np.random.default_rng(0); n2 = lambda A: (abs(A)**2).sum() / 2**N


def rnd(y):
    """random Hermitian operators on the sites y-3, y-2, y-1"""
    out = []
    for c in range(3):
        g = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8)); g = g + g.conj().T
        out.append(np.kron(np.kron(np.eye(2**(y - 3)), g), np.eye(2**(N - y))))
    return out


P = {y: rnd(y) for y in range(3, N)}
lhs = n2(sum(cross3(P[y], S[y]) for y in P)); rhs = sum((n2(P[y][0]) + n2(P[y][1])) / 4 for y in P)
e2 = abs(lhs - rhs) / rhs
print("norm of sum (P_y x S_y)^3:", e2)
lhs = n2(sum(cross3(P[y], j[y]) for y in P if y + 1 < N)); rhs = sum((n2(P[y][0]) + n2(P[y][1])) / 8 for y in P if y + 1 < N)
e3 = abs(lhs - rhs) / rhs
print("norm of sum (P_y x j_y)^3:", e3)
assert max(e1, e2, e3) < 1e-10
print("PASS")
