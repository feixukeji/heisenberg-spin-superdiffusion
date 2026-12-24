"""Lemma 11.1.  For each of the main inequalities of the proof, the supremum of (left side)/(right
side) over all traceless Z is computed as a generalised eigenvalue problem; it must be <= 1.
Also the actual norm gap of the map F compared with the bound of the lemma."""
import numpy as np
import scipy.linalg as sl
from common_transfer import *
print("(a,b)   min d    bound 1/(4n^5) | Z^o  [w0w0*]  Z'-Zd  [Zd,wc]  Zd-Zs  [Zs,wc]  z_l-z_{l-1}  Zs   (suprema, <= 1)")
for a, b in [(2, 2), (2, 3), (3, 3), (2, 4), (3, 4), (2, 5), (4, 4), (2, 7), (3, 5)]:
    Sa = [np.kron(s, np.eye(b)) for s in spin(a)]; Sb = [np.kron(np.eye(a), s) for s in spin(b)]; n = a * b; q = n * n
    W = lax(a, a / 2, Sa)[0] @ lax(b, b / 2, Sb)[0]; w = W.reshape(2, n, 2, n)
    wm = [np.einsum('st,tisj->ij', g, w) / 2 for g in [np.eye(2)] + SG]
    I = np.eye(n); Lm = lambda A: np.kron(A, I); Rm = lambda A: np.kron(I, A.T)      # Z -> AZ, Z -> ZA
    J2 = sum((x + y) @ (x + y) for x, y in zip(Sa, Sb)); ev, V = np.linalg.eigh(J2)
    js = [abs(a - b) / 2 + i for i in range(min(a, b))]
    P = [V[:, abs(ev - j * (j + 1)) < 1e-6] for j in js]; P = [v @ v.conj().T for v in P]
    F0 = layer(np.eye(2), W, W); one = I.reshape(-1) / np.sqrt(n); T = np.eye(q) - np.outer(one, one)
    U = sl.null_space(one[None, :].conj())                                  # traceless subspace
    Dl = np.eye(q) - F0.conj().T @ F0                                       # d^2(Z) = <Z, Dl Z>
    G = U.conj().T @ Dl @ U; Gi = sl.inv(sl.sqrtm(G))
    dmin = np.sqrt(np.linalg.eigvalsh(G)[0])
    sup = lambda B: np.linalg.norm(B @ U @ Gi, 2)
    pd = sum(Lm(p) @ Rm(p) for p in P); off = np.eye(q) - pd
    ps = sum(np.outer(p.reshape(-1), p.reshape(-1).conj()) / np.trace(p).real for p in P)
    c = [lambda A, w=w_: (Rm(w) - Lm(w)) @ A for w_ in wm[1:]]; w2 = wm[0] @ wm[0].conj().T
    d2 = 1.1 * n**2; d3 = 2.8 * n * d2
    r = [sup(off) / (.5 * n**1.5), sup(Rm(w2) - Lm(w2)) / 2, sup(F0 - pd) / (.75 * n**2),
         max(sup(f(pd)) for f in c) / d2, sup(pd - ps) / (1.23 * n * d2), max(sup(f(ps)) for f in c) / d3,
         max(np.linalg.norm(((P[i].reshape(-1).conj() / np.trace(P[i]).real
                              - P[i - 1].reshape(-1).conj() / np.trace(P[i - 1]).real)[None, :]) @ U @ Gi)
             for i in range(1, len(P))) / (3.5 * n**2.5 * d2),
         sup(ps) / (3.5 * n**3 * d2)]
    print(f"({a},{b})  {dmin:.4f}     {1/(4*n**5):.1e}   |", *(f"{v:.1e}" for v in r))
    assert dmin >= 1 / (4 * n**5) and max(r) <= 1
print("norm gap of F on traceless operators, times max(a,b)^2")
for a in range(2, 7):
    for b in range(a, 7):
        Sa = [np.kron(s, np.eye(b)) for s in spin(a)]; Sb = [np.kron(np.eye(a), s) for s in spin(b)]; p = a * b
        W = lax(a, a / 2, Sa)[0] @ lax(b, b / 2, Sb)[0]; one = np.eye(p).reshape(-1)
        R = layer(np.eye(2), W, W) - np.outer(one, one) / p
        g = 1 - np.sqrt(np.linalg.eigvalsh(R.conj().T @ R)[-1])
        print(f"  (a,b)=({a},{b})  {g*max(a,b)**2:.3f}")
        assert g >= 1 / (32 * (a * b)**10)
print("PASS")
