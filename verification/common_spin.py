"""Spin-1/2 operators on small rings and chains, and the cut-off of Section 3."""
import numpy as np
from scipy.sparse import csr_matrix, identity, kron

S1 = [np.array([[0, 1], [1, 0]]) / 2 + 0j,
      np.array([[0, -1j], [1j, 0]]) / 2,
      np.diag([.5, -.5]) + 0j]


def site(op, x, n):
    return kron(kron(identity(2**x), csr_matrix(op)), identity(2**(n - x - 1)), format='csr')


def spins(n):
    return [[site(S1[c], x, n) for c in range(3)] for x in range(n)]


def ham(s, n):
    return sum(s[x][c] @ s[(x + 1) % n][c] for x in range(n) for c in range(3))


def cross(a, b):
    """operator cross product, order preserved"""
    return [a[(c + 1) % 3] @ b[(c + 2) % 3] - a[(c + 2) % 3] @ b[(c + 1) % 3] for c in range(3)]


def cross3(a, b):
    return a[0] @ b[1] - a[1] @ b[0]


def comm(a, b):
    return a @ b - b @ a


def smax(a):
    return abs(a).max()


def window(b, z):
    """triangular window f_b"""
    return np.maximum(b - np.abs(z), 0.)


def cutoff(l, rmax):
    """weights v(r), w(r) of equation (3.2) for r = 0..rmax+1 (index 0 unused)"""
    b = max(1, l // 3)
    r = np.arange(rmax + 2)
    v = sum(window(b, r - l - b - j) for j in range(b)) / b**3
    v[0] = 0
    w = np.cumsum(v[::-1])[::-1]
    w[0] = 0
    return v, w
