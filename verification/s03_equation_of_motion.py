"""Lemma 3.1 on a ring of 9 sites with random weights w: continuity equation, cancellation of
the contact terms, i[H, Y_w] = sum_x (j_x x m_x)^3, the formula for i[H, m_x], the norm of Y_w
and its overlap with the current.  Then the comparison of Y_1 with the charge of Prosen
(arXiv:1310.8629, Eq. (11)) on an open chain."""
import numpy as np
from common_spin import *
N = 9; s = spins(N); H = ham(s, N); sp = lambda x: s[x % N]
j = [cross(sp(x), sp(x + 1)) for x in range(N)]; jj = lambda x: j[x % N]
D = lambda A: 1j * comm(H, A)
err = []
err.append(max(smax(D(s[x][c]) - (jj(x - 1)[c] - jj(x)[c])) for x in range(N) for c in range(3)))
print("continuity equation                     ", err[-1])
a = cross(sp(0), jj(0)); b = cross(jj(0), sp(1))
err.append(max(smax(a[c] - b[c] - (s[0][c] - s[1][c]) / 2) for c in range(3)))
print("contact term                            ", err[-1])
rng = np.random.default_rng(1); R = 3
w = np.zeros(N + 2); w[1:R + 1] = rng.random(R); v = np.zeros(N + 2); v[1:R + 1] = w[1:R + 1] - w[2:R + 2]
Y = sum(w[r] * cross3(sp(x), sp(x + r)) for x in range(N) for r in range(1, R + 1))
m = [[sum(v[r] * (sp(x + r + 1)[c] + sp(x - r)[c]) for r in range(1, R + 1)) for c in range(3)] for x in range(N)]
F = sum(cross3(j[x], m[x]) for x in range(N))
err.append(smax(D(Y) - F))
print("i[H,Y_w] = sum (j x m)^3                ", err[-1], "  (largest entry of the right side", smax(F), ")")
md = [[sum(v[r] * (jj(x + r)[c] - jj(x + r + 1)[c] + jj(x - r - 1)[c] - jj(x - r)[c]) for r in range(1, R + 1))
       for c in range(3)] for x in range(N)]
err.append(max(smax(D(m[x][c]) - md[x][c]) for x in range(N) for c in range(3)))
print("i[H,m_x]                                ", err[-1])
J = sum(jj(x)[2] for x in range(N))
ip = lambda A, B: (A.conj().multiply(B)).sum() / 2**N / N
err.append(abs(ip(Y, Y) - (w[1:R + 1]**2).sum() / 8))
print("||Y_w||^2 - sum w^2 / 8                 ", err[-1])
err.append(abs(ip(Y, J) - w[1] / 8))
print("<Y_w, J> - w(1)/8                       ", err[-1])
n = 6; s = spins(n); splus = [s[x][0] + 1j * s[x][1] for x in range(n)]; smin = [s[x][0] - 1j * s[x][1] for x in range(n)]
Z = sum(splus[x] @ smin[y] for x in range(n) for y in range(x + 1, n)); Q = 1j * (Z - Z.conj().T)
Y1 = sum(cross(s[x], s[y])[2] for x in range(n) for y in range(x + 1, n))
err.append(smax(Q - 2 * Y1))
print("open chain: Q(Prosen) - 2 Y_1           ", err[-1])
assert max(err) < 1e-12
print("PASS")
