"""Proposition 10.2: <j_0 M X_a> by exact traces on small rings, and as a product of layer maps
on a ring of 400 sites, compared with b_a."""
import numpy as np
from common_transfer import *
X = 0.5                                    # lambda_a = a/2
print("exact traces on small rings")
ps = [(2, X * 2), (2, .3), (3, X * 3)]; prev = np.inf
for N in (5, 7, 9):
    H, M, j = chain(N); tr = lambda A: np.trace(A) / 2**N; Xs = []
    for a, l in ps:
        T, Th = ring_ops(a, l, N); Xs.append(T.conj().T @ Th)
    eb = max(abs(tr(j[0] @ M @ Q) - b_exact(a, l)) for Q, (a, l) in zip(Xs, ps))
    print(f"  N={N}  max |b_N - b| = {eb:.2e}"); assert eb < prev; prev = eb


def ring_b(a, NN):
    """<j_0 M X_a> on a ring of NN sites; the positions of Lhat and of S^z are recorded by
    truncated polynomials"""
    L, Lh = lax(a, X * a); n = a * a; e = np.eye(2, k=-1); one = np.eye(2); P = [g / 2 for g in SG]
    S = lambda O: np.kron(one, layer(O, L, L)) + np.kron(e, layer(O, L, Lh))
    W = lambda O: np.kron(one, S(O)) + np.kron(e, S(O @ P[2]))
    B = np.linalg.matrix_power(W(np.eye(2)), NN - 2) @ (W(P[1]) @ W(P[0]) - W(P[0]) @ W(P[1]))
    blk = B[2 * n:, :2 * n]
    return np.trace(blk[n:, :n]).real


print("ring of 400 sites")
for a in (2, 3, 4, 5):
    v, w = ring_b(a, 400), b_exact(a, X * a)
    print(f"  a={a}  <j_0 M X_a> = {v:.10f}   b_a = {w:.10f}"); assert abs(v - w) < 1e-8
print("PASS")
