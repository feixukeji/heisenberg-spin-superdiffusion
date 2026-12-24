"""Section 12.  (i) The limit of <X_a^* X_b>/L computed from the layer maps, compared with the closed
form of Proposition 12.2.  (ii) Proposition 12.1 by exact diagonalisation on a ring of 9 sites.
(iii) 4 <M^2 X_a^* X_b>/L^2 on large rings (Proposition 12.3).  (iv) The bound for K_A."""
import numpy as np
from common_transfer import *
X = 0.5
print("(i) limit from layer maps versus closed form")
bad = 0
for a in range(2, 7):
    for b in range(a, 7):
        Sa = [np.kron(s, np.eye(b)) for s in spin(a)]; Sb = [np.kron(np.eye(a), s) for s in spin(b)]; p = a * b
        l, m = X * a, X * b; L, Lh = lax(a, l, Sa); Lp, Lph = lax(b, m, Sb); W = L @ Lp
        one = np.eye(p).reshape(-1); I = np.eye(2)
        R = layer(I, W, W) - np.outer(one, one) / p
        k = (one @ layer(I, Lh @ Lp, L @ Lph) @ one
             + one @ layer(I, W, L @ Lph) @ np.linalg.solve(np.eye(p * p) - R, layer(I, Lh @ Lp, W) @ one)) / p
        err = abs(k - k_exact(a, l, b, m)); bad = max(bad, err)
print("    a, b <= 6, largest error", f"{bad:.1e}"); assert bad < 1e-10
print("(ii) N = 9, Q = sum_{a<=A} c_a X_a")
N = 9; H, M, j = chain(N); E, U = np.linalg.eigh(H); jt = U.conj().T @ sum(j) @ U; G = np.abs(jt)**2 / 2**N / N


def DN(t):
    w = E[:, None] - E[None, :]
    f = np.where(abs(w) < 1e-9, t, 2 * (1 - np.cos(w * t)) / np.where(abs(w) < 1e-9, 1, w)**2 / t)
    return (G * f).sum()


for A in (2, 3, 4):
    Q = 0
    for a in range(2, A + 1):
        T, Th = ring_ops(a, X * a, N); Q = Q + Dd(a, X * a) / (a * a - 1) * T.conj().T @ Th
    b = np.trace(j[0] @ M @ Q) / 2**N; K = np.linalg.norm(M @ Q)**2 / 2**N / N**2
    vals = [(t, DN(t), t / N * abs(b)**2 / K) for t in (1, 4, 20, 200)]
    print(f"  A={A}: " + "  ".join(f"t={t}: D={d:.4f} >= {r:.4f}" for t, d, r in vals))
    assert all(d >= r - 1e-12 for t, d, r in vals)
print("(iii) large rings: 4 <M^2 X_a^* X_b>/L^2 versus k_ab")


def big(a, b, Ns):
    Sa = [np.kron(s, np.eye(b)) for s in spin(a)]; Sb = [np.kron(np.eye(a), s) for s in spin(b)]
    L, Lh = lax(a, X * a, Sa); Lp, Lph = lax(b, X * b, Sb); q = (a * b)**2
    n = [np.eye(3, k=-i) for i in range(3)]; e = [np.eye(2), np.eye(2, k=-1)]      # truncated polynomials
    B = 0
    for h, O in ((0, np.eye(2)), (1, SG[2]), (2, np.eye(2) / 2)):
        for i, W1 in ((0, L @ Lp), (1, Lh @ Lp)):
            for k, W2 in ((0, L @ Lp), (1, L @ Lph)):
                B = B + np.kron(np.kron(np.kron(n[h], e[i]), e[k]), layer(O, W1, W2))
    out = []
    for NN in Ns:
        P = np.linalg.matrix_power(B, NN); blk = P[-q:, :q]; out.append(float(2 * np.trace(blk).real / NN**2))
    return out


for a, b in ((2, 2), (2, 3), (3, 3)):
    vals = big(a, b, (25, 100, 400, 1600)); lim = k_exact(a, X * a, b, X * b)
    print(f"  (a,b)=({a},{b})", [round(v, 6) for v in vals], "limit", round(lim, 6))
    err = [abs(v - lim) for v in vals]
    assert err[3] < err[2] < err[1] and err[3] < 1e-2
print("(iv) K_A <= (3/4 + 2 h_A)/6 and the quotient (h_A/12)^2 / K_A")
for A in (2, 3, 5, 10, 30, 100):
    a = np.arange(2, A + 1); g = 1 / (a * a - 1.); h = (1 / a).sum()
    FF = np.array([[F(u, v, X * (u - v)) for v in a] for u in a])
    mn = np.minimum.outer(a, a); assert (FF <= 2 / 3 * (mn**2 - 1) + 1e-9).all()
    K = g @ FF @ g / 4
    print(f"  A={A:4d}  K_A={K:.4f} <= {(.75+2*h)/6:.4f}   quotient={(h/12)**2/K:.4f}")
    assert K <= (.75 + 2 * h) / 6
print("PASS")
