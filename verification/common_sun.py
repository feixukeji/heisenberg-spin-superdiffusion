"""SU(N) permutation chains (Section 8).  K^a: traceless Hermitian with tr(K^a K^b) = delta_ab
for the normalised trace; phi^{abc} as in Section 8, so that sum_{bc} phi^2 = 1."""
import numpy as np
from scipy.sparse import csr_matrix, identity, kron


def gens(N):
    T = []
    for i in range(N):
        for j in range(i + 1, N):
            A = np.zeros((N, N), complex); A[i, j] = A[j, i] = .5; T.append(A)
            A = np.zeros((N, N), complex); A[i, j] = -.5j; A[j, i] = .5j; T.append(A)
    for k in range(1, N):
        T.append(np.diag([1.] * k + [-k] + [0] * (N - k - 1)).astype(complex) / np.sqrt(2 * k * (k + 1)))
    return T                                   # Tr(T^a T^b) = delta/2


def setup(N):
    T = gens(N); n = len(T)
    f = np.array([[[(-2j * np.trace((T[a] @ T[b] - T[b] @ T[a]) @ T[c])).real
                    for c in range(n)] for b in range(n)] for a in range(n)])
    K = [np.sqrt(2 * N) * t for t in T]
    return K, f / np.sqrt(N)


def site(op, x, L, N):
    return kron(kron(identity(N**x), csr_matrix(op)), identity(N**(L - x - 1)), format='csr')


def perm(x, y, L, N):
    """permutation of the states at sites x and y"""
    d = N**L; I = np.arange(d)
    a = (I // N**(L - 1 - x)) % N; b = (I // N**(L - 1 - y)) % N
    J = I + (b - a) * N**(L - 1 - x) + (a - b) * N**(L - 1 - y)
    return csr_matrix((np.ones(d), (J, I)), shape=(d, d))


def cr(phi, a, A, B):
    """(A * B)^a = sum phi^{abc} A^b B^c, order preserved"""
    out = 0
    for b, c in zip(*np.nonzero(abs(phi[a]) > 1e-14)):
        out = out + phi[a, b, c] * (A[b] @ B[c])
    return out


def comm(A, B):
    return A @ B - B @ A


def smax(A):
    A = abs(A)
    return A.max() if A.shape[0] else 0.


def ip(A, B, d):
    """normalised trace of A^dagger B"""
    if hasattr(A, 'multiply'):
        return A.conj().multiply(B).sum() / d
    return (A.conj() * B).sum() / d


def cutoff(l, rmax):
    """weights v(r), w(r) of equation (3.2) for r = 0..rmax+1 (index 0 unused)"""
    b = max(1, l // 3)
    r = np.arange(rmax + 2)
    v = sum(np.maximum(b - np.abs(r - l - b - j), 0.) for j in range(b)) / b**3
    v[0] = 0
    w = np.cumsum(v[::-1])[::-1]
    w[0] = 0
    return v, w
