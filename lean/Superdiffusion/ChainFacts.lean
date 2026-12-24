import Superdiffusion.GreenKubo

/-!
# The current correlation function `C(s)` of the infinite chain

`C` is positive definite, `C(0) = 1/8` and `|C(s)| ≤ 1/8` (paper: Lemma 2.2).
-/

open Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Superdiffusion

open SpinRing

lemma CN_tendsto (s : ℝ) : Tendsto (fun n => CN (Nn n) s) atTop (𝓝 (CC s)) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ (err_tendsto.comp h1)
  filter_upwards [eventually_ge_atTop ⌈|s|⌉₊] with n hn
  rw [Real.dist_eq, abs_sub_comm]
  have h2 := Nat.le_ceil |s|
  have h3 : (⌈|s|⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
  exact CC_sub_CN' (by unfold Nn; omega) (T := (n : ℝ) + 1)
    (by unfold Nn; push_cast; linarith) (by linarith)

/-- a Gram matrix is positive -/
lemma SpinRing.gram_nonneg {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]
    (R : SpinRing N 𝒜) {ι : Type*} (S : Finset ι) (c : ι → ℝ) (v : ι → 𝒜) :
    0 ≤ ∑ i ∈ S, ∑ k ∈ S, c i * c k * R.ip (v i) (v k) := by
  have e : ∑ i ∈ S, ∑ k ∈ S, c i * c k * R.ip (v i) (v k) = ‖∑ i ∈ S, c i • v i‖ ^ 2 := by
    rw [← R.ip_self]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [R.ip_comm]; ring
  rw [e]; positivity

/-- the ring correlation `C_N` is positive definite -/
lemma CN_posdef {N : ℕ} [NeZero N] (hN : 3 ≤ N) {ι : Type*} (S : Finset ι) (c s : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ k ∈ S, c i * c k * CN N (s i - s k) := by
  have hsk := skI hN Finset.univ
  rw [H_eq] at hsk
  have e : ∀ i k, CN N (s i - s k)
      = (Rm N).ip (evol (Complex.I • (Rm N).H) (s i) (Rm N).J)
        (evol (Complex.I • (Rm N).H) (s k) (Rm N).J) / (N * 2 ^ N) := by
    intro i k
    have h := hsk.ip_evol (s i) (Rm N).J (evol (Complex.I • (Rm N).H) (-(s i - s k)) (Rm N).J)
    rw [← evol_add, show s i + -(s i - s k) = s k by ring] at h
    rw [CN_eq, h]
  have h := (Rm N).gram_nonneg S c fun i => evol (Complex.I • (Rm N).H) (s i) (Rm N).J
  have e2 : ∑ i ∈ S, ∑ k ∈ S, c i * c k * CN N (s i - s k)
      = (∑ i ∈ S, ∑ k ∈ S, c i * c k * (Rm N).ip (evol (Complex.I • (Rm N).H) (s i) (Rm N).J)
        (evol (Complex.I • (Rm N).H) (s k) (Rm N).J)) / (N * 2 ^ N) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e, mul_div_assoc]
  rw [e2]
  exact div_nonneg h (by positivity)

/-- `C` is positive definite (paper: Lemma 2.2) -/
theorem CC_posdef {ι : Type*} (S : Finset ι) (c s : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ k ∈ S, c i * c k * CC (s i - s k) := by
  have h : Tendsto (fun n => ∑ i ∈ S, ∑ k ∈ S, c i * c k * CN (Nn n) (s i - s k)) atTop
      (𝓝 (∑ i ∈ S, ∑ k ∈ S, c i * c k * CC (s i - s k))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => (CN_tendsto _).const_mul _
  exact ge_of_tendsto h (Eventually.of_forall fun n =>
    CN_posdef (by unfold Nn; omega) S c s)

namespace SpinRing
variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

/-- currents on different bonds are orthogonal -/
lemma ip_j_j (hN : 3 ≤ N) {x y : ZMod N} (h : x ≠ y) : R.ip (R.j x 2) (R.j y 2) = 0 := by
  have aux : ∀ x y : ZMod N, x + 1 ≠ y → x + 1 ≠ y + 1 → R.ip (R.j y 2) (R.j x 2) = 0 := by
    intro x y h1 h2
    have ht : R.Triv (x + 1) (R.j y 2) := R.triv_j h1 h2 2
    have hx := (ne_succ hN x).symm
    generalize R.j y 2 = X at ht ⊢
    rw [SpinRing.j, map_sub, R.ip_triv_mul_S ht (R.triv_S hx _),
      R.ip_triv_mul_S ht (R.triv_S hx _), sub_zero]
  by_cases h1 : x + 1 = y
  · refine aux y x (fun h2 => ?_) (fun h2 => h (add_right_cancel h2).symm)
    rw [← h1] at h2
    have h3 : x + ((2 : ℤ) : ZMod N) = x + ((0 : ℤ) : ZMod N) := by
      push_cast; rw [add_zero, ← one_add_one_eq_two, ← add_assoc]; exact h2
    have := site_inj (by simp; omega) h3
    omega
  · rw [R.ip_comm]; exact aux x y h1 fun h2 => h (add_right_cancel h2)

end SpinRing

lemma corrInf_zero (x : ℤ) : corrInf x 0 = if x = 0 then 1 / 8 else 0 := by
  refine tendsto_nhds_unique (corrk_tendsto x 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop x.natAbs] with k hk
  have hNZ : NeZero (2 * k + 4) := ⟨by omega⟩
  have hx := Int.abs_eq_natAbs x
  rw [corrk_eq (N := 2 * k + 4) (by omega) (by omega) (by omega), uu, neg_zero, evol_zero]
  split_ifs with h
  · subst h
    rw [Int.cast_zero, SpinRing.ip_self, norm_j_sq _ (ne_succ (by omega)), Rm_d]
    field_simp
  · rw [ip_j_j _ (by omega), zero_div]
    intro h1
    have h2 : ((x : ℤ) : ZMod (2 * k + 4)) = ((0 : ℤ) : ZMod (2 * k + 4)) := by
      rw [h1, Int.cast_zero]
    exact h (zcast_inj (by rw [sub_zero]; push_cast; omega) h2)

/-- `C(0) = 1/8` -/
theorem CC_zero : CC 0 = 1 / 8 := by
  rw [CC, tsum_eq_single 0 fun x hx => by rw [corrInf_zero, if_neg hx], corrInf_zero, if_pos rfl]

/-- `|C(s)| ≤ 1/8` -/
theorem abs_CC_le (s : ℝ) : |CC s| ≤ 1 / 8 := by
  have h : ∀ e : ℝ, 0 ≤ (1 + e ^ 2) * (1 / 8) + 2 * e * CC s := by
    intro e
    have := CC_posdef (Finset.univ : Finset (Fin 2)) ![1, e] ![s, 0]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero,
      zero_sub, CC_even, CC_zero] at this
    linarith
  rw [abs_le]
  constructor
  · have := h 1; linarith
  · have := h (-1); linarith

end Superdiffusion
