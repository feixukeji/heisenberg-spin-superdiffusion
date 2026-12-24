"""Lax operators, transfer matrices and layer maps (Sections 9-12).
J = 1, S = sigma/2, auxiliary dimension a, D = lambda^2 + a^2/4,
L_a(lambda) = (lambda + i/2 + i sigma.S)/sqrt(D) (unitary), Lhat = (sigma.S/D) L.
All traces <.> are normalised."""
import numpy as np

SG = [np.array([[0, 1], [1, 0]], complex),
      np.array([[0, -1j], [1j, 0]]),
      np.diag([1., -1.]).astype(complex)]


def spin(d):
    S = (d - 1) / 2; m = S - np.arange(d); sp = np.zeros((d, d), complex)
    for i in range(1, d):
        sp[i - 1, i] = np.sqrt(S * (S + 1) - m[i] * (m[i] + 1))
    return [(sp + sp.conj().T) / 2, (sp - sp.conj().T) / 2j, np.diag(m).astype(complex)]


def Dd(a, l):
    return l * l + a * a / 4


def lax(a, l, S=None):
    """L and Lhat on C^2 (x) V; S may be spin operators embedded in a larger auxiliary space"""
    S = spin(a) if S is None else S
    dot = sum(np.kron(SG[c], S[c]) for c in range(3)); I = np.eye(dot.shape[0])
    L = ((l + .5j) * I + 1j * dot) / np.sqrt(Dd(a, l))
    return L, dot / Dd(a, l) @ L


def F(a, b, nu):
    """F_ab(nu) of Section 12"""
    s = 0.; J = abs(a - b) / 2 + 1
    while J < (a + b) / 2 - .25:
        s += J * (J * J - (a - b)**2 / 4) * ((a + b)**2 / 4 - J * J) / (nu * nu + J * J); J += 1
    return s / (a * b)


def k_exact(a, l, b, m):
    return F(a, b, l - m) / Dd(a, l) / Dd(b, m)


def b_exact(a, l):
    """b_a of Proposition 10.2"""
    return -l * (a * a - 1) / 12 / Dd(a, l)**2


def layer(O, W1, W2):
    """matrix of Z -> tau_0[ O W1^dagger Z W2 ] (Z flattened row by row)"""
    p = W1.shape[0] // 2
    w1 = (W1 @ np.kron(O.conj().T, np.eye(p))).reshape(2, p, 2, p); w2 = W2.reshape(2, p, 2, p)
    return (np.einsum('skri,slrj->ijkl', w1.conj(), w2) / 2).reshape(p * p, p * p)


def op(N, dic):
    m = np.eye(1)
    for x in range(N):
        m = np.kron(m, dic.get(x, np.eye(2)))
    return m


def ring_ops(a, l, N):
    """exact matrices T_a, That_a on a ring of N sites"""
    ten = lambda W: W.reshape(2, a, 2, a).transpose(1, 3, 0, 2)
    L, Lh = map(ten, lax(a, l)); A, B = L, Lh
    f = lambda P, Q: np.einsum('abij,bckl->acikjl', P, Q).reshape(a, a, 2 * P.shape[2], 2 * P.shape[2])
    for _ in range(N - 1):
        A, B = f(A, L), f(B, L) + f(A, Lh)
    return np.einsum('aaij->ij', A), np.einsum('aaij->ij', B)


def chain(N):
    """Hamiltonian, magnetisation and currents of the ring of N spins"""
    s = [g / 2 for g in SG]
    H = sum(op(N, {x: s[c], (x + 1) % N: s[c]}) for x in range(N) for c in range(3))
    M = sum(op(N, {x: s[2]}) for x in range(N))
    j = [op(N, {x: s[0], (x + 1) % N: s[1]}) - op(N, {x: s[1], (x + 1) % N: s[0]}) for x in range(N)]
    return H, M, j
