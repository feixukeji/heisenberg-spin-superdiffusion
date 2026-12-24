"""Remark 10.3: <j_0 X_a(lambda)> in the product state exp(hM)/Z with small magnetisation
x = tanh(h/2), divided by x, compared with (a^2-1) lambda / (6 D^2), on a ring of 4000 sites.
This is the leading term conjectured in Eq. (73) of the supplemental material of
arXiv:1702.04677, and equals 2 |b_a(lambda)|."""
import numpy as np
from common_transfer import SG as P


def spin(a):
    s = (a - 1) / 2; m = np.arange(s, -s - 1, -1); Sp = np.zeros((a, a), complex)
    for i in range(a - 1):
        Sp[i, i + 1] = np.sqrt(s * (s + 1) - m[i + 1] * (m[i + 1] + 1))
    Sm = Sp.conj().T
    return [(Sp + Sm) / 2, (Sp - Sm) / 2j, np.diag(m).astype(complex)]


def overlap(a, l, x, N=4000):
    S = spin(a); X = sum(np.kron(P[c], S[c]) for c in range(3)); D = l * l + a * a / 4
    L = ((l + .5j) * np.eye(2 * a) + 1j * X) / np.sqrt(D); Lh = X @ L / D
    rho = np.diag([1 + x, 1 - x]) / 2; T = lambda W: W.reshape(2, a, 2, a); n = a * a
    lay = lambda O, W: np.einsum('pq,qirk,rlpj->ijkl', rho @ O, T(L.conj().T), T(W)).reshape(n, n)

    def blk(O):
        e = lay(O, L)
        return np.block([[e, lay(O, Lh)], [np.zeros((n, n)), e]])    # upper right block: one Lhat

    sx, sy = P[0] / 2, P[1] / 2
    J = blk(sy) @ blk(sx) - blk(sx) @ blk(sy)
    return np.trace((np.linalg.matrix_power(blk(np.eye(2)), N - 2) @ J)[:n, n:])


worst = 0
for a in range(2, 8):
    for l in (0.37, a / 2, 1.9 * a):
        x = 1e-3; D = l * l + a * a / 4; v = overlap(a, l, x) / x; f = (a * a - 1) * l / (6 * D * D)
        worst = max(worst, abs(abs(v) / f - 1)); print(f"a={a} lambda={l:.3f}  computed {v.real:+.8f}  formula {f:.8f}")
print("largest relative deviation", worst, "(order x^2)"); assert worst < 1e-3
print("PASS")
