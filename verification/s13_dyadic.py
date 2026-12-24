"""Proposition 13.3: the identity for the averaged overlap at times tau and 2 tau, on a ring of
8 sites."""
import numpy as np
N = 8; d = 2**N
s1 = [np.array([[0, 1], [1, 0]]) / 2 + 0j, np.array([[0, -1j], [1j, 0]]) / 2, np.diag([.5, -.5]) + 0j]


def site(x, a):
    return np.kron(np.kron(np.eye(2**x), a), np.eye(2**(N - x - 1)))


S = [[site(x, s1[c]) for c in range(3)] for x in range(N)]
cr = lambda a, b: a[0] @ b[1] - a[1] @ b[0]
H = sum(S[x][c] @ S[(x + 1) % N][c] for x in range(N) for c in range(3)).real + 0j
w, U = np.linalg.eigh(H); E = np.subtract.outer(w, w)


def ev(X, t):
    return U @ (np.exp(1j * t * E) * (U.conj().T @ X @ U)) @ U.conj().T


def integ(X, t):
    f = np.where(abs(E) < 1e-12, t, (np.exp(1j * t * E) - 1) / np.where(abs(E) < 1e-12, 1, 1j * E))
    return U @ (f * (U.conj().T @ X @ U)) @ U.conj().T


tr = lambda A, B: np.vdot(A, B) / d
W = lambda r: max(0, 1 - (r - 1) / 3)
Y = sum(W(r) * cr(S[x], S[(x + r) % N]) for x in range(N) for r in range(1, 4))
J = sum(cr(S[x], S[(x + 1) % N]) for x in range(N))
a = lambda t: tr(Y, integ(J, t)).real / (N * t)
e1 = max(abs(a(2 * t) - a(t) - tr(ev(Y, -t) - Y, integ(J, t)).real / (2 * t * N)) for t in (.3, 1., 2.7))
print("identity, largest error %.1e;  value at t -> 0: %.8f (1/8)" % (e1, a(1e-4)))
assert e1 < 1e-13 and abs(a(1e-4) - .125) < 1e-9
print("PASS")
