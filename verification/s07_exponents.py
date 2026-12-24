"""Choice of exponents in the proofs of Theorems 1.4 and 13.5, the values b_zeta of
Section 13, and the example of Proposition 13.7."""
import numpy as np
b0 = 2 - 3**.5
print("2 - sqrt(3) = %.6f   1/(1-2b) = %.4f" % (b0, 1 / (1 - 2 * b0)))


def root(z):
    B = 4 - 2 * z
    return (B - (B * B - 4)**.5) / 2


for z in (0, .1, .2, .25, 1 / 3):
    b = root(z); r = (2 - 2 * z) * b - (1 - b)**2
    print("zeta=%.3f  b_zeta=%.4f  residual %.0e" % (z, b, r)); assert abs(r) < 1e-12
okA = okC = True
for b in np.linspace(.2, b0 - 1e-4, 60):
    for th in np.linspace(1 / (1 - 2 * b) + 1e-4, 6, 60):
        lo = max((1 + b + 2 / th) / 3, (1 + b) / (2 - b)); la = (lo + 1 - b) / 2
        okA &= lo < 1 - b and max(2 / th, (1 + b) * la) + 1 + b < 3 * la and 2 - la > 1 + b and 2 / th <= 1 + b
for z in np.linspace(0, 1 / 3, 40):
    for b in np.linspace(1e-3, root(z) - 1e-4, 60):
        lo = (1 + b - 2 * z) / (2 - 2 * z - b); la = (lo + 1 - b) / 2
        okC &= 0 < lo < 1 - b and 1 + b - 2 * z - la * (2 - 2 * z - b) < 0
print("exponents of Theorems 1.4 and 13.5 admissible on a grid:", okA, okC); assert okA and okC
b = b0; r = (1 - b) / 2


def E(t):
    x = np.linspace(0, np.log1p(t), 400001); s = np.expm1(x); f = (t - s) * (1 + s * s)**(-r) / 8 * (1 + s)
    return 2 * np.sum((f[1:] + f[:-1]) / 2 * np.diff(x))


for t in (1e2, 1e4, 1e6, 1e8):
    q = E(t) / (t**(1 + b) / (4 * b * (1 + b))); print("t=%.0e  E(t)/asymptotic = %.4f" % (t, q))
assert abs(q - 1) < .01
# the inequality of Proposition 13.7 without G_t: 65 l E(t)/t^2 at the smallest admissible l
w = []
for t in (1e3, 1e4, 1e5, 1e6, 1e7, 1e8):
    e = E(t); lo, hi = 44., 44 * t
    for _ in range(40):
        l = (lo * hi)**.5
        if E(l / 44) * e <= l**3:
            hi = l
        else:
            lo = l
    w.append(65 * hi * e / t**2)
print("65 l E(t)/t^2 at the smallest admissible l, t = 1e3..1e8:", np.round(w, 2))
assert min(w[3:]) >= 1
print("PASS")
