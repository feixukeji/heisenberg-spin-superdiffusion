"""Section 4 and the cut-off (3.2): the autocorrelation of the triangular window (Lemma 4.1),
the properties of the weight v, and the comparison of two window widths (Lemma 4.2, without
error terms) on random positive-definite kernels of finite range."""
import numpy as np
from common_spin import window as f
for b in (1, 2, 5, 12, 31):
    x = np.arange(-3 * b, 3 * b + 1); al = (2 * b**3 + b) / 3
    for z in range(-b, b + 1):
        assert abs((f(b, x) * f(b, x + z)).sum() - (al - b * z * z + (abs(z)**3 - abs(z)) / 2)) < 1e-6
    assert al <= b**3 + 1e-9 and abs(f(b, x).sum() - b * b) < 1e-9
print("autocorrelation formula and sum f_b = b^2: ok")
for l in (12, 40, 133):
    b = l // 3; r = np.arange(0, 2 * l + 2)
    v = lambda r: sum(f(b, r - l - b - j) for j in range(b)) / b**3
    w = v(r)
    assert abs(w.sum() - 1) < 1e-12 and w[:l + 1].max() == 0 and w[l + 3 * b - 1:].max() == 0 and w.min() >= 0
    assert abs(v(r - 1) - w - (f(b, r - l - 2 * b) - f(b, r - l - b)) / b**3).max() < 1e-12
print("weight v (total mass 1, support in (l, l+3b-1), differences of two windows): ok")
rng = np.random.default_rng(0); worst = -np.inf


def q(b, c):
    """sum_{x,y} f_b(x) f_b(y) c(x-y)"""
    k = (len(c) - 1) // 2; w = f(b, np.arange(-b, b + 1))
    return (np.convolve(np.pad(w, k), c, 'same') * np.pad(w, k)).sum()


for _ in range(400):
    k = int(rng.integers(2, 25)); g = rng.normal(size=k) * np.exp(-rng.random() * np.arange(k) / k * 4)
    if rng.random() < .6:
        g -= g.mean()                                   # kernel with E = 0, the hardest case
    c = np.correlate(g, g, 'full'); E = c.sum(); bb = k + int(rng.integers(0, 5))     # range < k <= b'
    for m in (2, 3, 7, 20):
        b = m * bb + int(rng.integers(0, bb))
        d = q(b, c) / b**3 - E - 8 * (bb / b)**2 * q(2 * bb, c) / (2 * bb)**3
        worst = max(worst, d / c[k - 1])
print("max [v_b - E - 8 (b'/b)^2 v_{2b'}] / c(0) =", worst, "(must be <= 0)")
assert worst <= 1e-9
print("PASS")
