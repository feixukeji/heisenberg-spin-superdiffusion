# Lean 4 formalisation

Lean 4.33.0 with Mathlib v4.33.0 (commit `db584cd6d46c92f209a44c0f1c829460d327499d`), pinned in `lean-toolchain` and `lake-manifest.json`.

This project proves the power-law results of the paper for the infinite spin-1/2 Heisenberg chain. It does not cover the logarithmic lower bound (Theorem 1.1) or the SU(N) chains (Theorem 1.5).

## Build and audit

```sh
lake exe cache get      # prebuilt Mathlib
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the axioms used by each final statement and by every declaration of the project. The expected output is in `audit-output.txt`: only `propext`, `Classical.choice` and `Quot.sound` occur, and the project declares no axioms.

To check that the formal statements say what the paper says, read `Superdiffusion/Defs.lean` (the definition of `D(t)`) and `Superdiffusion/Main.lean` (the theorems).

## Conventions

`J = 1`. `Dinf t` is `D(t)`, `tD D t` is `E(t) = t D(t)`, `Dstar` and `Estar` are the running maxima, `GT T` is `exp (12 sqrt (ln T))`, and `CC s` is the current correlation function `C(s)`. The infinite-chain correlations `corrInf x s` are limits of open chains (`corrk`). "For all large `T`" is stated as the existence of a threshold `T0`. Powers `T ^ a` are real powers. The declarations live in the namespace `Superdiffusion`.

## Statements of the paper

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.2 (power-law bounds) | `theorem_1_2` | Main |
| Theorem 1.3(a) (exceptional times are sparse) | `theorem_1_3a` | Main |
| Theorem 1.3(b) (after an exceptional time) | `theorem_1_3b` | Main |
| Theorem 1.3(c) (long intervals) | `theorem_1_3c` | Main |
| Theorem 1.4 (larger exponent along a sequence) | `theorem_1_4`, `theorem_1_4_limsup` | Main |
| Theorem 6.1 (key inequality) | `theorem_6_1` | Main |
| Theorem 13.1 (bounds at sparse times suffice) | `theorem_13_1` | Main |
| Corollary 13.2 (monotonicity conditions) | `corollary_13_2`, `corollary_13_2_special` | Main, Extra |
| Proposition 13.6 (example) | `proposition_13_6_log`, `proposition_13_6_small`, `proposition_13_6_key`, `exC_continuous`, `exC_posdef`, `exE_eq_integral` | Example |
| Reduction to `J = 1` (Section 1.2) | `DJ_eq` | Extra |

## Steps of the proofs

| Paper | Lean | File |
| --- | --- | --- |
| Lemma 2.1 (light cone) | `SpinRing.lightCone`, `SpinRing.duhamel` | LightCone |
| Lemma 2.2 (correlation function) | `corrk_tendsto`, `corrInf_summable`, `CC_sub_CN`, `CC_continuous`, `CC_even`, `CC_posdef`, `CC_zero`, `abs_CC_le` | Limit, GreenKubo, ChainFacts |
| Lemma 2.4 (positive definiteness) | `adm_Dinf`, `Adm.avg`, `Adm` | GreenKubo, Conseq |
| Lemma 3.1 (equation of motion) | `SpinRing.comm_H_Y`, `SpinRing.ip_Y_Y`, `SpinRing.ip_Y_J` | Eom, Orth |
| The cut-off (3.2) | `wt`, `wS` | Weight, RingKey |
| Lemma 3.2, Corollary 3.3 (short times) | `SpinRing.short_time_overlap`, `SpinRing.ring_one` | ShortTime, RingEv |
| Lemmas 4.1, 4.2 (triangular window) | `corr_eq`, `sum_corr`, `window_lemma` | Tri |
| Proposition 4.3 (window variance) | `SpinRing.vv_bound` | Window |
| Proposition 5.1 (change of the charge) | `SpinRing.norm_Y_sub_le` | Delta |
| Theorem 6.1 on the ring | `SpinRing.key_one`, `SpinRing.key_two`, `SpinRing.ring_two` | RingKey, RingEv |
| Section 7 (consequences) | `Adm.*` | Conseq, Conseq2, Conseq3 |

The proofs of the inequalities on the ring use an abstract structure `SpinRing` (`Basic.lean`) that records the algebra of the spin operators, a trace inner product and two symmetries. `Model.lean` constructs it from matrices.

The following are not formalised: the identity (1.2) for the mean-square displacement, Theorem 1.1, Theorem 1.5 and Sections 8 to 12, and in Section 13 the Propositions 13.3 and 13.7 and Theorems 13.4 and 13.5.
