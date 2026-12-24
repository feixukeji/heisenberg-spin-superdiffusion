import Superdiffusion.Current

/-!
# The overlap of `𝒴_w` with the current (paper: Lemma 3.2) and the linear lower bound
-/

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Superdiffusion
namespace SpinRing
variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

lemma norm_j (hN : 3 ≤ N) (x : ZMod N) (c : Fin 3) : ‖R.j x c‖ = Real.sqrt (R.d / 8) := by
  rw [← R.norm_j_sq (ne_succ hN) x c, Real.sqrt_sq (norm_nonneg _)]

lemma norm_cr_S_le (u : Fin 3 → 𝒜) (y : ZMod N) {β : ℝ} (h : ∀ c, ‖u c‖ ≤ β) :
    ‖cr u (R.S y)‖ ≤ β := by
  unfold cr
  refine (norm_sub_le _ _).trans ?_
  rw [R.norm_mul_S, R.norm_mul_S]
  linarith [h 0, h 1]

/-- A product of `j_p` with a spin far from `p` is orthogonal to every operator whose support is
an interval too short to contain both. -/
lemma ip_far_zero (hN : 3 ≤ N) {μ : ℕ} {p y y' : ZMod N} {δ : ℤ} (hy : y = p + (δ : ZMod N))
    (h1 : 2 * (μ : ℤ) + 2 < |δ|) (h2 : |δ| + 2 * μ + 2 < N) {X : 𝒜} (hX : R.Supp y' μ X) :
    R.ip (cr (R.j p) (R.S y)) X = 0 := by
  have hyp : y ≠ p := fun h => by
    have := site_inj (N := N) (x := p) (a := δ) (b := 0) (by rw [sub_zero]; omega)
      (by rw [← hy, h]; simp)
    rw [this] at h1; simp at h1; omega
  have hyp1 : y ≠ p + 1 := fun h => by
    have := site_inj (N := N) (x := p) (a := δ) (b := 1)
      (by have := abs_sub δ 1; rw [abs_one] at this; omega) (by rw [← hy, h]; simp)
    rw [this] at h1; simp at h1; omega
  have hp1 := ne_succ hN p
  by_cases hA : ∀ i : ℤ, -(μ : ℤ) ≤ i → i ≤ μ + 1 → y ≠ y' + (i : ZMod N)
  · have hXy := hX y hA
    simp only [cr, map_sub, sub_apply]
    rw [R.ip_mul_S_triv hXy (R.triv_j hyp hyp1 0), R.ip_mul_S_triv hXy (R.triv_j hyp hyp1 1),
      sub_zero]
  · push Not at hA
    obtain ⟨i, hi1, hi2, hi⟩ := hA
    have hXp : R.Triv p X := hX p fun k hk1 hk2 hk => by
      have e : y' + ((i : ℤ) : ZMod N) = y' + ((k + δ : ℤ) : ZMod N) := by
        rw [← hi, hy, hk]; push_cast; ring
      have hab : |i - k| ≤ 2 * μ + 1 := by rw [abs_le]; constructor <;> omega
      have := site_inj (N := N) (x := y')
        (by
          have h3 := abs_sub (i - k) δ
          have h4 : i - (k + δ) = i - k - δ := by ring
          rw [h4]; omega) e
      have h5 : δ = i - k := by omega
      rw [h5] at h1; omega
    have key : ∀ a b c : Fin 3, R.ip (R.S p a * R.S (p + 1) b * R.S y c) X = 0 := fun a b c => by
      have : R.S p a * R.S (p + 1) b * R.S y c = R.S (p + 1) b * R.S y c * R.S p a := by
        rw [mul_assoc, mul_assoc]
        have e1 := R.S_comm p (p + 1) a b hp1
        have e2 := R.S_comm p y a c hyp.symm
        rw [← mul_assoc, e1, mul_assoc, e2]
      rw [this]
      exact R.ip_mul_S_triv hXp ((R.triv_S hp1 b).mul (R.triv_S hyp.symm c)) a
    simp only [cr, j, sub_mul, map_sub, sub_apply, key, sub_zero]

variable [CompleteSpace 𝒜] [NeZero N]

/-- `|⟨∑_x (j_x × m_x), 𝖩(-s)⟩|` is exponentially small inside the light cone -/
lemma abs_ip_F_J_le (hN : 3 ≤ N) {v : ℕ → ℝ} {M μ : ℕ} (hμ : 2 * μ + 4 ≤ N)
    (hM : M + 2 * μ + 3 < N) (hv : ∀ r, v (r + 1) ≠ 0 → 2 * μ + 2 < r + 1) {s : ℝ} (hs : 0 ≤ s) :
    |R.ip (R.F v M R.j) (evol (R.G Finset.univ) s R.J)|
      ≤ N ^ 2 * (∑ r ∈ Finset.range M, |v (r + 1)|) * (R.d / 4) * eta μ s := by
  have hd := R.d_nonneg
  have term : ∀ (p y y' : ZMod N) (δ : ℤ), y = p + (δ : ZMod N) →
      2 * (μ : ℤ) + 2 < |δ| → |δ| + 2 * μ + 2 < N →
      |R.ip (cr (R.j p) (R.S y)) (evol (R.G Finset.univ) s (R.j y' 2))| ≤ R.d / 8 * eta μ s := by
    intro p y y' δ hy h1 h2
    have h0 := R.ip_far_zero hN hy h1 h2
      (Supp.evol (R.supp_G y' μ) (R.supp_of_le (Nat.zero_le μ) (R.supp_j y' 2)) s)
    have : R.ip (cr (R.j p) (R.S y)) (evol (R.G Finset.univ) s (R.j y' 2))
        = R.ip (cr (R.j p) (R.S y)) (evol (R.G Finset.univ) s (R.j y' 2)
          - evol (R.G (bonds y' μ)) s (R.j y' 2)) := by rw [map_sub, h0, sub_zero]
    rw [this]
    refine (R.abs_ip_le _ _).trans ?_
    have e1 : ‖cr (R.j p) (R.S y)‖ ≤ Real.sqrt (R.d / 8) :=
      R.norm_cr_S_le _ _ fun c => (R.norm_j hN p c).le
    have e2 := R.norm_evol_sub_trunc hN hμ y' 2 hs
    rw [R.norm_j hN] at e2
    calc _ ≤ Real.sqrt (R.d / 8) * (Real.sqrt (R.d / 8) * eta μ s) := by gcongr
      _ = R.d / 8 * eta μ s := by
          rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  have hη := eta_nonneg (μ := μ) hs
  have termL : ∀ (y y' : ZMod N) (r : ℕ), r ∈ Finset.range M →
      |R.ip (v (r + 1) • cr (R.j (y - ((r + 2 : ℕ) : ZMod N))) (R.S y)
        + v (r + 1) • cr (R.j (y + ((r + 1 : ℕ) : ZMod N))) (R.S y))
        (evol (R.G Finset.univ) s (R.j y' 2))| ≤ |v (r + 1)| * (R.d / 4 * eta μ s) := by
    intro y y' r hr
    have hr' := Finset.mem_range.1 hr
    by_cases hv0 : v (r + 1) = 0
    · simp [hv0]
    have hv1 := hv r hv0
    have t1 := term (y - ((r + 2 : ℕ) : ZMod N)) y y' ((r + 2 : ℕ) : ℤ)
      (by push_cast; ring) (by rw [Nat.abs_cast]; push_cast; omega)
      (by rw [Nat.abs_cast]; push_cast; omega)
    have t2 := term (y + ((r + 1 : ℕ) : ZMod N)) y y' (-((r + 1 : ℕ) : ℤ))
      (by push_cast; ring) (by rw [abs_neg, Nat.abs_cast]; push_cast; omega)
      (by rw [abs_neg, Nat.abs_cast]; push_cast; omega)
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    rw [← mul_add, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    linarith
  rw [F_eq_sum, J, map_sum]
  simp only [map_sum, sum_apply]
  calc _ ≤ ∑ y' : ZMod N, ∑ y : ZMod N, ∑ r ∈ Finset.range M,
        |v (r + 1)| * (R.d / 4 * eta μ s) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y' _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
        exact termL y y' r hr
    _ = _ := by
        simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring

/-- **Lemma 3.2**: `⟨𝒴, 𝖩(-s)⟩ = N d w(1)/8` up to the light-cone error. -/
theorem short_time_overlap (hN : 3 ≤ N) {w : ℕ → ℝ} {M μ : ℕ} (hM1 : 1 ≤ M) (hM2 : 2 * M < N)
    (hμ : 2 * μ + 4 ≤ N) (hM : M + 2 * μ + 3 < N) (hw : w (M + 1) = 0)
    (hv : ∀ r, w (r + 1) - w (r + 2) ≠ 0 → 2 * μ + 2 < r + 1) {s0 s : ℝ} (hs : 0 ≤ s)
    (hs0 : s ≤ s0) :
    |R.ip (R.Y w M) (evol (R.G Finset.univ) s R.J) - N * R.d / 8 * w 1|
      ≤ s * (N ^ 2 * (∑ r ∈ Finset.range M, |w (r + 1) - w (r + 2)|) * (R.d / 4) * eta μ s0) := by
  set K := R.G Finset.univ with hK
  have hKH : comm K (R.Y w M) = - R.F (fun r => w r - w (r + 1)) M R.j := by
    rw [← R.comm_H_Y w M (by omega) hw, hK, G_eq_neg, comm_neg_left]; rfl
  have hd : ∀ u, HasDerivAt (fun u => R.ip (R.Y w M) (evol K u R.J))
      (R.ip (R.F (fun r => w r - w (r + 1)) M R.j) (evol K u R.J)) u := fun u => by
    have h1 := ((R.ip (R.Y w M)).hasFDerivAt (x := evol K u R.J)).comp_hasDerivAt u
      (hasDerivAt_evol' K R.J u)
    refine h1.congr_deriv ?_
    have := R.skew_G (ne_succ hN) Finset.univ (R.Y w M) (evol K u R.J)
    rw [← hK, hKH] at this
    simp only [map_neg, neg_apply] at this
    linarith
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (f := fun u => R.ip (R.Y w M) (evol K u R.J))
    (C := N ^ 2 * (∑ r ∈ Finset.range M, |w (r + 1) - w (r + 2)|) * (R.d / 4) * eta μ s0)
    (fun u _ => (hd u).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs]
      refine (R.abs_ip_F_J_le hN hμ hM hv hu.1).trans ?_
      have := R.d_nonneg
      have e := eta_mono (μ := μ) hu.1 (hu.2.le.trans hs0)
      gcongr) s (Set.right_mem_Icc.2 hs)
  simp only [evol_zero, sub_zero, Real.norm_eq_abs, R.ip_Y_J w hM1 hM2] at key
  linarith

/-- total integrated current -/
lemma sum_b_eq (s : ℝ) : ∑ x : ZMod N, R.b x 2 s = intEvol (R.G Finset.univ) R.J s := by
  simp only [b, intEvol, J, map_sum]
  rw [intervalIntegral.integral_finsetSum]
  exact fun x _ => intEvol_intervalIntegrable _ _ _ _

/-- `⟨𝒴, ∫_0^s 𝖩(-u) du⟩ ≥ s (N d/8 - error)` for `w 1 = 1` -/
lemma ip_Y_intJ (hN : 3 ≤ N) {w : ℕ → ℝ} {M μ : ℕ} (hM1 : 1 ≤ M) (hM2 : 2 * M < N)
    (hμ : 2 * μ + 4 ≤ N) (hM : M + 2 * μ + 3 < N) (hw : w (M + 1) = 0) (hw1 : w 1 = 1)
    (hv : ∀ r, w (r + 1) - w (r + 2) ≠ 0 → 2 * μ + 2 < r + 1) {s : ℝ} (hs : 0 ≤ s) :
    s * (N * R.d / 8 - s * (N ^ 2 * (∑ r ∈ Finset.range M, |w (r + 1) - w (r + 2)|)
      * (R.d / 4) * eta μ s)) ≤ R.ip (R.Y w M) (∑ x : ZMod N, R.b x 2 s) := by
  rw [R.sum_b_eq, intEvol,
    ← (R.ip (R.Y w M)).intervalIntegral_comp_comm (intEvol_intervalIntegrable _ _ 0 s)]
  have hc : Continuous fun u => R.ip (R.Y w M) (evol (R.G Finset.univ) u R.J) :=
    (R.ip (R.Y w M)).continuous.comp (continuous_evol _ _)
  have := intervalIntegral.integral_mono_on (a := 0) (b := s) (μ := volume)
    (f := fun _ => N * R.d / 8 - s * (N ^ 2 * (∑ r ∈ Finset.range M, |w (r + 1) - w (r + 2)|)
      * (R.d / 4) * eta μ s)) hs (by simp) (hc.intervalIntegrable _ _)
    (fun u hu => by
      have h1 := R.short_time_overlap hN hM1 hM2 hμ hM hw hv hu.1 hu.2
      have h2 := (abs_le.1 h1).1
      rw [hw1, mul_one] at h2
      have h3 : 0 ≤ (N ^ 2 * (∑ r ∈ Finset.range M, |w (r + 1) - w (r + 2)|)
          * (R.d / 4) * eta μ s) := by
        have := R.d_nonneg; have := eta_nonneg (μ := μ) hs
        have : 0 ≤ ∑ r ∈ Finset.range M, |w (r + 1) - w (r + 2)| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        positivity
      have h4 := mul_le_mul_of_nonneg_right hu.2 h3
      linarith)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  exact this

end SpinRing
end Superdiffusion
