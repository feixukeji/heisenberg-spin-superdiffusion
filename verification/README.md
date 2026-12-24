# Numerical checks

These scripts test identities and inequalities used in the paper on small systems. No statement of the paper depends on them.

```sh
bash run_all.sh 4      # number of parallel jobs
```

Requirements: Python 3 with NumPy and SciPy. The output of each script is written to `output/`; the output of the reference run is in `reference_output/`. Each script ends with `PASS` if all its assertions hold.

The prefix of a file name is the section of the paper.

| Script | What it checks |
| --- | --- |
| `s02_positive_definite.py` | Lemma 2.4(b)–(d) on random spectral measures |
| `s03_equation_of_motion.py` | Lemma 3.1, and the comparison with the charge of Prosen |
| `s03_short_times.py` | Lemma 3.2 by exact diagonalisation |
| `s04_window.py` | the cut-off (3.2), Lemmas 4.1 and 4.2 |
| `s05_integration_by_parts.py` | identity (5.1) and the norms of orthogonal terms |
| `s07_exponents.py` | exponents in Theorems 1.4 and 13.5, Proposition 13.7 |
| `s08_algebra.py` | Lemmas 8.1 and 8.3 for N = 2,…,5 |
| `s08_short_times.py` | Lemma 8.4 |
| `s08_integration_by_parts.py` | identity (5.1) for SU(3), Lemma 8.2 |
| `s08_light_cone.py` | Lemma 2.1 for the permutation chain |
| `s08_normalisation.py` | N = 2 against the spin chain; independence of the charge |
| `s09_transfer_matrices.py` | Lemmas 9.1, 9.2, 11.2 and the functional used in Proposition 12.2 |
| `s10_overlap.py` | Proposition 10.2 |
| `s10_magnetisation.py` | Remark 10.3 |
| `s11_spectral_gap.py` | the inequalities in the proof of Lemma 11.1 |
| `s12_gram_matrix.py` | Propositions 12.1–12.3 and Lemma 12.4 |
| `s13_dyadic.py` | the identity in Proposition 13.3 |
| `s13_example.py` | Proposition 13.6 |
