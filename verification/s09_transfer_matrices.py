"""Sections 9, 11 and 12: unitarity of L, the exchange relation (Lemma 9.1), the formula for
omega_l (Lemma 11.2), the left invariant functional r and r(S.S') = F_ab (Proposition 12.2),
and on a ring of 6 sites the commutation of all transfer matrices with each other, H and M."""
import numpy as np
from common_transfer import *
rng = np.random.default_rng(1); worst = 0


def rec(name, v):
    global worst
    worst = max(worst, v); print(f"{name:58s} max error {v:.1e}")


for a, b in [(2, 2), (2, 3), (3, 3), (3, 4), (2, 5), (4, 4)]:
    Sa = [np.kron(s, np.eye(b)) for s in spin(a)]; Sb = [np.kron(np.eye(a), s) for s in spin(b)]; p = a * b
    l, m = rng.uniform(.2, 3, 2); L, Lh = lax(a, l, Sa); Lp, Lph = lax(b, m, Sb)
    e = np.abs(L.conj().T @ L - np.eye(2 * p)).max()
    J2 = sum((x + y) @ (x + y) for x, y in zip(Sa, Sb)); w, V = np.linalg.eigh(J2)
    js = [abs(a - b) / 2 + i for i in range(min(a, b))]
    P = [V[:, abs(w - j * (j + 1)) < 1e-6] for j in js]; P = [v @ v.conj().T for v in P]
    nu = l - m; rho = [1 + 0j]
    for j in js[1:]:
        rho.append(rho[-1] * (nu + 1j * j) / (nu - 1j * j))
    R = sum(r * q for r, q in zip(rho, P)); RR = np.kron(np.eye(2), R)
    e2 = np.abs(Lp @ L @ RR - RR @ L @ Lp).max()
    wl = max(abs(sum(np.trace(P[i] @ s @ P[i - 1] @ s) for s in Sa).real
                 - (js[i]**2 - (a - b)**2 / 4) * ((a + b)**2 / 4 - js[i]**2) / (4 * js[i])) for i in range(1, len(js)))
    A = np.kron(rng.normal(size=(a, a)) + 1j * rng.normal(size=(a, a)), np.eye(b))
    B = np.kron(np.eye(a), rng.normal(size=(b, b)) + 1j * rng.normal(size=(b, b)))
    I2 = lambda Z: np.kron(np.eye(2), Z); Ri = np.linalg.inv(RR)
    lhs = np.trace(L.conj().T @ I2(A) @ L @ RR @ Lp.conj().T @ I2(B) @ Lp @ Ri) / 2 / p
    rhs = np.trace(A @ R @ B @ np.linalg.inv(R)) / p
    F1 = sum(np.trace(x @ R @ y @ np.linalg.inv(R)) for x, y in zip(Sa, Sb)).real / p
    rec(f"(a,b)=({a},{b}) unitarity/exchange/omega/invariance/F", max(e, e2, wl, abs(lhs - rhs), abs(F1 - F(a, b, nu))))
N = 6; H, M, j = chain(N); ops = [ring_ops(a, l, N) for a, l in [(2, .7), (3, -.4), (4, 1.3)]]
allop = [o for t in ops for o in t] + [o.conj().T for t in ops for o in t]
cm = lambda A, B: np.abs(A @ B - B @ A).max()
rec("N=6: T, That and adjoints commute pairwise", max(cm(A, B) for A in allop for B in allop))
rec("N=6: they commute with H and M", max(max(cm(A, H), cm(A, M)) for A in allop))
rec("j_0 (S^z_0 + S^z_1) = 0", np.abs(j[0] @ (op(N, {0: SG[2]}) + op(N, {1: SG[2]}))).max())
assert worst < 1e-9
print("PASS")
