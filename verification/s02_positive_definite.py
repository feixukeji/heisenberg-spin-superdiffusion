"""Lemma 2.4(b)-(d): subadditivity of E^(1/2), the average bound with constant 1/32,
and the two bounds for E*, tested on random spectral measures."""
import numpy as np
rng = np.random.default_rng(1)
g = np.linspace(0, 60, 6001)
bad = 0; low = np.inf
for _ in range(300):
    k = rng.integers(1, 8); om = np.exp(rng.uniform(-4, 2, k)); w = np.exp(rng.uniform(-3, 3, k))
    e = (2 * w * (1 - np.cos(np.outer(g, om))) / om**2).sum(1); M = np.maximum.accumulate(e)
    p = np.sqrt(e)
    for z in rng.integers(50, 3000, 10):
        Z = g[z]
        bad += (p[z:2 * z] > p[:z] + p[z] + 1e-9).sum()
        bad += ((M > 2 * M[z] + 2 * (g / Z)**2 * e[z] + 1e-9)[z:]).sum()
        bad += (M > np.ceil(g / Z - 1e-12)**2 * M[z] + 1e-9)[1:].sum()
        low = min(low, e[z:2 * z + 1].mean() / M[z])
print("violations of the inequalities (b), (d):", bad)
print("min over samples of average_[T,2T] E / E*(T) =", low, "(must be >= 1/32 = 0.03125)")
assert bad == 0 and low >= 1 / 32
print("PASS")
