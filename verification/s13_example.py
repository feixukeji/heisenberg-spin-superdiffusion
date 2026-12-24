"""Proposition 13.6: the example T_1 = 16, T_{j+1} = T_j^2, C(s) = sum T_j^{-1/2} ln T_j cos(2 pi s/T_j),
for times up to 2^62.  Residues t mod T_j are computed exactly with integers."""
import numpy as np
T = [16]
while len(T) < 7:
    T.append(T[-1]**2)


def E(ts):
    out = np.zeros(len(ts))
    for Tj in T:
        w = np.exp(-.5 * np.log(float(Tj))) * np.log(float(Tj))
        r = np.array([float(t % Tj) / float(Tj) for t in ts])
        out += 2 * w * (float(Tj) / (2 * np.pi))**2 * 2 * np.sin(np.pi * r)**2
    return out


rng = np.random.default_rng(0)
ts = set(int(np.exp(x)) for x in np.linspace(np.log(16), np.log(2.0**62), 60000))
for Tj in T[:4]:
    ts |= {n * Tj + d for n in list(range(1, 200)) + [int(np.exp(x)) for x in np.linspace(5, 20, 2000)]
           for d in (0, 1, -1) if n * Tj < 2**62}
ts = sorted(t for t in ts if t >= 16); t = np.array([float(x) for x in ts]); e = E(ts)
M = np.maximum.accumulate(e); D = e / t
print("min D(t)/ln t =", (D / np.log(t)).min(), "(at least 1/5)")
assert (D / np.log(t)).min() >= .2
for Tj in T[:5]:
    r = E([Tj])[0] / Tj / np.log(float(Tj))
    print("T_j = %d   D(T_j)/ln T_j = %.3f (at most 3)" % (Tj, r)); assert r <= 3
worst = np.inf
for i in rng.choice(len(t), 3000, replace=False):
    if t[i] <= 16:
        continue
    l = np.exp(np.linspace(np.log(44. * 16), np.log(44 * t[i]), 400))
    Ml = M[np.searchsorted(t, l / 44, side='right') - 1]; ok = l[Ml * M[i] <= l**3]
    if len(ok):
        worst = min(worst, e[i] * 65 * ok.min() / t[i]**2)
print("min over admissible l of 65 l E(t)/t^2 =", worst, "(at least 1; G_t omitted)")
assert worst >= 1
print("PASS")
