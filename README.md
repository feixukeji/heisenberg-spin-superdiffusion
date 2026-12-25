# Power-law lower bounds for spin superdiffusion in the Heisenberg chain

Xulei Sun

**Setting.** The isotropic spin-1/2 Heisenberg chain H = Σ S_x·S_{x+1} at infinite temperature and zero magnetisation. D(t) is the finite-time Green–Kubo integral of the spin current, and t D(t) = Σ_x x² tr(S^z_x(t) S^z_0) is the second moment of the spin correlation function.

**Results.**

- D(t) ≥ 2·10⁻⁵ ln t for all sufficiently large t. Hence D(t) → ∞: the spin diffusion constant is infinite.
- For every δ > 0 and every large T: max over 0 < t ≤ T of D(t) is at least T^(1/4−δ), and the average of D over [T, 2T] is at least T^(1/5−δ).
- For 0 < ε < 1/5 the times in (0, T] with D(t) < t^ε have total length at most T^(3/4+5ε/4+δ).
- For every b < 2−√3 there are arbitrarily large times with D(t) ≥ t^b.
- The power-law bounds hold for every SU(N) permutation chain.

The paper is [main.pdf](main.pdf) (source [main.tex](main.tex)). All statements have written proofs. The power-law results for the spin-1/2 chain are also formalised in Lean 4; the logarithmic bound and the SU(N) chains are not. Section 1.4 of the paper describes the relation to earlier and recent work.

## Layout

| Path | Contents |
| --- | --- |
| `main.tex`, `main.pdf` | The paper |
| `lean/` | Lean 4.33.0 / Mathlib project, with a table relating the paper to the declarations ([lean/README.md](lean/README.md)) |
| `verification/` | Numerical checks of identities used in the proofs, with reference output ([verification/README.md](verification/README.md)) |

## Build the paper

```sh
pdflatex main && pdflatex main && pdflatex main
```

TeX Live 2024 was used.

## Build the formal proof

This needs the Lean toolchain manager (elan), network access for the Mathlib cache, and about 10 GB of disk space.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

With the prebuilt Mathlib cache, `lake build` compiled the project from scratch in 6 minutes and `Audit.lean` took 1 minute, on one core; the largest process used 3.4 GB of memory.

The final theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Run the numerical checks

```sh
cd verification
bash run_all.sh 4      # number of parallel jobs
```

This needs Python 3 with NumPy and SciPy (reference run: Python 3.11.11, NumPy 2.3.5, SciPy 1.17.1). On one core of an AMD EPYC 9575F the 18 scripts took 1.6 minutes in total, the longest 27 seconds, with a peak memory of 1.9 GB. With more jobs the run is shorter and needs more memory.

## Changes in version 3

- Section 1.4 describes two manuscripts of F.-Y. Kuang and H.-M. Yu, public since 22 December 2026 ([PC-2169](https://github.com/fykuang02/PC-2169), [PC-2263](https://github.com/fykuang02/PC-2263)). They contain power-law lower bounds with the exponents 6/5 and 3−√3 for averages and maxima of t D(t), and the bound D(t) ≥ c ln t. The statement of what is new is revised accordingly, and the open problems mention their upper bound.
- The preprint of T. Tanaka ([Hexagon:2612.04305](https://hexagonmath.org/abs/2612.04305)) is cited.

The results and proofs are unchanged.

## Changes in version 2

- New title. Version 1 was called "Spin superdiffusion in the infinite-temperature Heisenberg chain: the diffusion constant is infinite".
- Section 1.4 describes further statements in the archive of the research notes doi:10.5281/zenodo.24648804: an outlined derivation of a logarithmic lower bound, and an upper bound for the spectral measure of the current. The statement of what is new, and the open problems, are revised accordingly.
- The proofs for SU(N) chains (Lemmas 8.4 to 8.6) are written out with their error bounds.
- Theorem 1.2 is stated for every δ > 0, and some wording is corrected.

The results are unchanged.

## License

Copyright 2026 Xulei Sun.

- The code (`lean/` and `verification/`) is licensed under the [Apache License 2.0](LICENSE).
- The paper (`main.tex` and `main.pdf`) is licensed under [CC BY 4.0](LICENSE-paper.md).
