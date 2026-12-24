import Superdiffusion.LightCone
import Superdiffusion.Orth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-integrated currents
-/

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Superdiffusion

section General
variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]

/-- `∫_0^s exp(uK) A exp(-uK) du` -/
noncomputable def intEvol (K A : 𝒜) (s : ℝ) : 𝒜 := ∫ u in (0:ℝ)..s, evol K u A

/-- `A ↦ [K, A]` as a continuous linear map -/
noncomputable def commL (K : 𝒜) : 𝒜 →L[ℝ] 𝒜 :=
  ContinuousLinearMap.mul ℝ 𝒜 K - (ContinuousLinearMap.mul ℝ 𝒜).flip K

lemma commL_apply (K A : 𝒜) : commL K A = comm K A := by simp [commL, comm]

lemma intEvol_intervalIntegrable (K A : 𝒜) (a b : ℝ) :
    IntervalIntegrable (fun u => evol K u A) volume a b :=
  (continuous_evol K A).intervalIntegrable a b

lemma hasDerivAt_intEvol (K A : 𝒜) (s : ℝ) :
    HasDerivAt (intEvol K A) (evol K s A) s :=
  integral_hasDerivAt_right (intEvol_intervalIntegrable K A 0 s)
    (continuous_evol K A).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_evol K A).continuousAt

@[simp] lemma intEvol_zero (K A : 𝒜) : intEvol K A 0 = 0 := by simp [intEvol]

lemma continuous_intEvol (K A : 𝒜) : Continuous (intEvol K A) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_intEvol K A s).continuousAt

lemma map_intEvol (φ : 𝒜 →L[ℝ] 𝒜) {K A K' A' : 𝒜}
    (h : ∀ u, φ (evol K u A) = evol K' u A') (s : ℝ) : φ (intEvol K A s) = intEvol K' A' s := by
  rw [intEvol, ← φ.intervalIntegral_comp_comm (intEvol_intervalIntegrable K A 0 s)]
  simp only [h, intEvol]

lemma intEvol_add (K A : 𝒜) (s t : ℝ) :
    intEvol K A (s + t) = intEvol K A s + evol K s (intEvol K A t) := by
  have h1 : evol K s (intEvol K A t) = ∫ u in s..(s + t), evol K u A := by
    rw [intEvol, ← (evol K s).intervalIntegral_comp_comm (intEvol_intervalIntegrable K A 0 t)]
    simp only [← evol_add]
    rw [integral_comp_add_left (fun u => evol K u A) s, add_zero]
  rw [h1, intEvol, intEvol, integral_add_adjacent_intervals
    (intEvol_intervalIntegrable K A _ _) (intEvol_intervalIntegrable K A _ _)]

lemma comm_intEvol (K A : 𝒜) (s : ℝ) : comm K (intEvol K A s) = evol K s A - A := by
  rw [← commL_apply, intEvol,
    ← (commL K).intervalIntegral_comp_comm (intEvol_intervalIntegrable K A 0 s)]
  simp only [commL_apply]
  rw [integral_eq_sub_of_hasDerivAt (f := fun u => evol K u A) (fun u _ => hasDerivAt_evol' K A u)]
  · simp
  · have : Continuous fun u => comm K (evol K u A) := by
      simpa only [Function.comp_def, commL_apply] using
        (commL K).continuous.comp (continuous_evol K A)
    exact this.intervalIntegrable _ _

/-- time reversal: `∫_0^s α_u A du = α_s ∫_0^s α_{-u} A du` -/
lemma intEvol_neg (K A : 𝒜) (s : ℝ) : intEvol K A s = evol K s (intEvol (-K) A s) := by
  rw [intEvol, intEvol,
    ← (evol K s).intervalIntegral_comp_comm (intEvol_intervalIntegrable (-K) A 0 s)]
  have : ∀ u, evol K s (evol (-K) u A) = evol K (s - u) A := fun u => by
    rw [evol_neg_gen, ← evol_add]; rfl
  simp only [this]
  rw [integral_comp_sub_left (fun u => evol K u A) s]; simp

lemma commute_intEvol {K A B : 𝒜} (hK : Commute B K) (hA : Commute B A) (s : ℝ) :
    Commute B (intEvol K A s) := by
  have h : comm B (intEvol K A s) = 0 := by
    rw [← commL_apply, intEvol,
      ← (commL B).intervalIntegral_comp_comm (intEvol_intervalIntegrable K A 0 s)]
    have : ∀ u, commL B (evol K u A) = 0 := fun u => by
      rw [commL_apply]; exact comm_eq_zero (commute_evol hK hA u)
    simp [this]
  exact sub_eq_zero.1 h

lemma norm_intEvol_le {K A : 𝒜} (h : ∀ u, ‖evol K u A‖ = ‖A‖) {s : ℝ} (hs : 0 ≤ s) :
    ‖intEvol K A s‖ ≤ s * ‖A‖ := by
  have := norm_integral_le_of_norm_le_const (a := 0) (b := s) (f := fun u => evol K u A)
    (C := ‖A‖) (fun u _ => (h u).le)
  rw [sub_zero, abs_of_nonneg hs] at this
  rw [intEvol]; linarith

end General

namespace SpinRing
variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

/-- `-i H_B`, the generator of the evolution backwards in time -/
def G (B : Finset (ZMod N)) : 𝒜 := (-Complex.I) • R.HB B

lemma G_eq_neg (B : Finset (ZMod N)) : R.G B = -(Complex.I • R.HB B) := by rw [G, neg_smul]

lemma skew_G (hN : ∀ x : ZMod N, x ≠ x + 1) (B : Finset (ZMod N)) : R.Skew (R.G B) := by
  rw [G_eq_neg]; exact Skew.neg (R.ip_comm_HB hN B)

/-- the light-cone error `(3s)^(μ+1)/(μ+1)!` -/
noncomputable def eta (μ : ℕ) (s : ℝ) : ℝ := (3 * s) ^ (μ + 1) / (μ + 1).factorial

lemma _root_.Superdiffusion.eta_nonneg {μ : ℕ} {s : ℝ} (hs : 0 ≤ s) : 0 ≤ eta μ s := by
  unfold eta; positivity

lemma _root_.Superdiffusion.eta_mono {μ : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : eta μ s ≤ eta μ t := by
  unfold eta; gcongr

variable [CompleteSpace 𝒜]

/-- current truncated to the light cone of radius `μ` -/
lemma norm_evol_sub_trunc (hN : 3 ≤ N) {μ : ℕ} (hμ : 2 * μ + 4 ≤ N) (x : ZMod N) (c : Fin 3)
    [NeZero N] {s : ℝ} (hs : 0 ≤ s) :
    ‖evol (R.G Finset.univ) s (R.j x c) - evol (R.G (bonds x μ)) s (R.j x c)‖
      ≤ ‖R.j x c‖ * eta μ s :=
  R.lightCone (by simp) (fun B => R.skew_G (ne_succ hN) B) (R.supp_j x c) μ hμ _
    (Finset.subset_univ _) s hs

section
variable [NeZero N]

/-- `b_x(s) = ∫_0^s α_{-u}(j_x) du` -/
noncomputable def b (x : ZMod N) (c : Fin 3) (s : ℝ) : 𝒜 := intEvol (R.G Finset.univ) (R.j x c) s

/-- its truncation to the light cone of radius `μ` -/
noncomputable def bt (μ : ℕ) (x : ZMod N) (c : Fin 3) (s : ℝ) : 𝒜 :=
  intEvol (R.G (bonds x μ)) (R.j x c) s

lemma norm_b_sub_bt (hN : 3 ≤ N) {μ : ℕ} (hμ : 2 * μ + 4 ≤ N) (x : ZMod N) (c : Fin 3)
    {s : ℝ} (hs : 0 ≤ s) : ‖R.b x c s - R.bt μ x c s‖ ≤ s * (‖R.j x c‖ * eta μ s) := by
  rw [b, bt, intEvol, intEvol, ← integral_sub (intEvol_intervalIntegrable _ _ _ _)
    (intEvol_intervalIntegrable _ _ _ _)]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := ‖R.j x c‖ * eta μ s)
    (f := fun u => evol (R.G Finset.univ) u (R.j x c) - evol (R.G (bonds x μ)) u (R.j x c))
    (fun u hu => by
      rw [Set.uIoc_of_le hs] at hu
      exact (R.norm_evol_sub_trunc hN hμ x c hu.1.le).trans
        (mul_le_mul_of_nonneg_left (eta_mono hu.1.le hu.2) (norm_nonneg _)))
  rw [sub_zero, abs_of_nonneg hs] at this
  linarith

lemma norm_b_le (hN : 3 ≤ N) (x : ZMod N) (c : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    ‖R.b x c s‖ ≤ s * ‖R.j x c‖ :=
  norm_intEvol_le (fun u => (R.skew_G (ne_succ hN) _).norm_evol u _) hs

lemma norm_bt_le (hN : 3 ≤ N) (μ : ℕ) (x : ZMod N) (c : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    ‖R.bt μ x c s‖ ≤ s * ‖R.j x c‖ :=
  norm_intEvol_le (fun u => (R.skew_G (ne_succ hN) _).norm_evol u _) hs

omit [NeZero N] in
lemma supp_G (x : ZMod N) (μ : ℕ) : R.Supp x μ (R.G (bonds x μ)) :=
  fun z hz => (R.supp_HB x μ z hz).smul _

lemma supp_bt (μ : ℕ) (x : ZMod N) (c : Fin 3) (s : ℝ) : R.Supp x μ (R.bt μ x c s) :=
  fun z hz a => commute_intEvol (R.supp_G x μ z hz a)
    (R.supp_of_le (Nat.zero_le μ) (R.supp_j x c) z hz a) s

lemma b_add (x : ZMod N) (c : Fin 3) (s t : ℝ) :
    R.b x c (s + t) = R.b x c s + evol (R.G Finset.univ) s (R.b x c t) := intEvol_add _ _ _ _

omit [CompleteSpace 𝒜] in
lemma shift_G : R.shift (R.G Finset.univ) = R.G Finset.univ := by
  simp only [G, HB, map_smul, map_sum, R.shift_h]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) R.h

omit [CompleteSpace 𝒜] [NeZero N] in
lemma rot_G (B : Finset (ZMod N)) : R.rot (R.G B) = R.G B := by
  simp only [G, HB, map_smul, map_sum, R.rot_h]

omit [CompleteSpace 𝒜] [NeZero N] in
lemma continuous_of_norm (φ : 𝒜 →ₐ[ℂ] 𝒜) (h : ∀ A, ‖φ A‖ = ‖A‖) : Continuous φ :=
  (φ.toLinearMap.mkContinuous 1 fun A => by simp [h]).continuous

/-- an algebra endomorphism preserving the norm, as a real continuous linear map -/
noncomputable def toCLM (φ : 𝒜 →ₐ[ℂ] 𝒜) (h : ∀ A, ‖φ A‖ = ‖A‖) : 𝒜 →L[ℝ] 𝒜 :=
  (φ.toLinearMap.mkContinuous 1 fun A => by simp [h]).restrictScalars ℝ

lemma shift_b (x : ZMod N) (c : Fin 3) (s : ℝ) : R.shift (R.b x c s) = R.b (x + 1) c s := by
  have := map_intEvol (toCLM R.shift R.norm_shift) (K := R.G Finset.univ) (A := R.j x c)
    (K' := R.G Finset.univ) (A' := R.j (x + 1) c) (fun u => by
      show R.shift _ = _
      rw [map_evol _ (continuous_of_norm _ R.norm_shift), R.shift_G, R.shift_j]) s
  exact this

lemma rot_b (x : ZMod N) (c : Fin 3) (s : ℝ) : R.rot (R.b x c s) = R.b x (c + 1) s := by
  have := map_intEvol (toCLM R.rot R.norm_rot) (K := R.G Finset.univ) (A := R.j x c)
    (K' := R.G Finset.univ) (A' := R.j x (c + 1)) (fun u => by
      show R.rot _ = _
      rw [map_evol _ (continuous_of_norm _ R.norm_rot), R.rot_G, R.rot_j]) s
  exact this

/-- a statement invariant under translation by one site is invariant under all translations -/
lemma ip_b_shift (x y z : ZMod N) (c : Fin 3) (s : ℝ) :
    R.ip (R.b (x + z) c s) (R.b (y + z) c s) = R.ip (R.b x c s) (R.b y c s) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod N) = z := ⟨z.val, by simp⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    have e : ∀ w : ZMod N, w + ((n + 1 : ℕ) : ZMod N) = w + (n : ZMod N) + 1 := fun w => by
      push_cast; ring
    rw [e, e, ← R.shift_b, ← R.shift_b, R.ip_shift]

/-- `‖∑_x b_x(s)‖² / (N d)`: the ring version of `t D(t)` -/
noncomputable def E (s : ℝ) : ℝ := ‖∑ x : ZMod N, R.b x 2 s‖ ^ 2 / (N * R.d)

end
end SpinRing
end Superdiffusion
