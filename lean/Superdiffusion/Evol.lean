import Superdiffusion.Comm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow


/-!
# Heisenberg evolution

`evol K t A = exp (t K) * A * exp (-t K)`.  With `K = i H` this is the Heisenberg evolution.
-/

open scoped BigOperators

namespace Superdiffusion

section General

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]

/-- `evol K t A = exp (t K) * A * exp (-t K)` as a continuous linear map in `A` -/
noncomputable def evol (K : 𝒜) (t : ℝ) : 𝒜 →L[ℝ] 𝒜 :=
  ContinuousLinearMap.mulLeftRight ℝ 𝒜 (NormedSpace.exp (t • K)) (NormedSpace.exp (-(t • K)))

lemma evol_apply (K : 𝒜) (t : ℝ) (A : 𝒜) :
    evol K t A = NormedSpace.exp (t • K) * A * NormedSpace.exp (-(t • K)) := by
  simp [evol]

lemma exp_neg_mul_exp (X : 𝒜) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  let : NormedAlgebra ℚ 𝒜 := NormedAlgebra.restrictScalars ℚ ℝ 𝒜
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X))]
  simp

lemma exp_mul_exp_neg (X : 𝒜) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  simpa using exp_neg_mul_exp (-X)

@[simp] lemma evol_zero (K A : 𝒜) : evol K 0 A = A := by
  simp [evol_apply]

lemma evol_add (K : 𝒜) (s t : ℝ) (A : 𝒜) : evol K (s + t) A = evol K s (evol K t A) := by
  let : NormedAlgebra ℚ 𝒜 := NormedAlgebra.restrictScalars ℚ ℝ 𝒜
  have c1 : Commute (s • K) (t • K) := ((Commute.refl K).smul_left s).smul_right t
  simp only [evol_apply]
  rw [add_smul, neg_add_rev, NormedSpace.exp_add_of_commute c1,
    NormedSpace.exp_add_of_commute (c1.symm.neg_left.neg_right)]
  simp only [mul_assoc]

lemma evol_neg_evol (K : 𝒜) (t : ℝ) (A : 𝒜) : evol K (-t) (evol K t A) = A := by
  rw [← evol_add]; simp

lemma evol_evol_neg (K : 𝒜) (t : ℝ) (A : 𝒜) : evol K t (evol K (-t) A) = A := by
  rw [← evol_add]; simp

lemma evol_neg_gen (K : 𝒜) (t : ℝ) (A : 𝒜) : evol (-K) t A = evol K (-t) A := by
  simp [evol_apply]

lemma evol_mul (K : 𝒜) (t : ℝ) (A B : 𝒜) : evol K t (A * B) = evol K t A * evol K t B := by
  simp only [evol_apply]
  have := exp_neg_mul_exp (t • K)
  calc _ = NormedSpace.exp (t • K) * A * 1 * (B * NormedSpace.exp (-(t • K))) := by
        simp only [mul_assoc, one_mul]
    _ = _ := by rw [← this]; simp only [mul_assoc]

lemma evol_csmul (K : 𝒜) (t : ℝ) (c : ℂ) (A : 𝒜) : evol K t (c • A) = c • evol K t A := by
  simp only [evol_apply, mul_smul_comm, smul_mul_assoc]

lemma commute_evol {K A B : 𝒜} (hK : Commute B K) (hA : Commute B A) (t : ℝ) :
    Commute B (evol K t A) := by
  rw [evol_apply]
  have h1 : Commute B (t • K) := hK.smul_right t
  exact (h1.exp_right.mul_right hA).mul_right h1.neg_right.exp_right

lemma evol_eq_self {K A : 𝒜} (h : Commute K A) (t : ℝ) : evol K t A = A := by
  have h1 : Commute (t • K) A := h.smul_left t
  rw [evol_apply, h1.exp_left.eq, mul_assoc, exp_mul_exp_neg, mul_one]

lemma hasDerivAt_evol (K A : 𝒜) (t : ℝ) :
    HasDerivAt (fun s => evol K s A) (evol K t (comm K A)) t := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • K)) (NormedSpace.exp (t • K) * K) t :=
    hasDerivAt_exp_smul_const K t
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • K)))
      (-K * NormedSpace.exp (-(t • K))) t := by
    have := hasDerivAt_exp_smul_const' (-K) t
    simpa only [smul_neg] using this
  have h3 := (h1.mul_const A).mul h2
  have h4 : HasDerivAt (fun s => evol K s A) _ t :=
    h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => evol_apply K s A)
  refine h4.congr_deriv ?_
  simp only [evol_apply, comm]
  noncomm_ring

lemma evol_comm (K A : 𝒜) (t : ℝ) : evol K t (comm K A) = comm K (evol K t A) := by
  have hK : evol K t K = K := evol_eq_self (Commute.refl K) t
  simp only [comm, map_sub, evol_mul, hK]

lemma hasDerivAt_evol' (K A : 𝒜) (t : ℝ) :
    HasDerivAt (fun s => evol K s A) (comm K (evol K t A)) t := by
  rw [← evol_comm]; exact hasDerivAt_evol K A t

lemma continuous_evol (K A : 𝒜) : Continuous fun s => evol K s A :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_evol K A t).continuousAt

lemma hasDerivAt_evol_comp (K : 𝒜) {f : ℝ → 𝒜} {f' : 𝒜} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => evol K s (f s)) (evol K t (comm K (f t)) + evol K t f') t := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • K)) (NormedSpace.exp (t • K) * K) t :=
    hasDerivAt_exp_smul_const K t
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • K)))
      (-K * NormedSpace.exp (-(t • K))) t := by
    have := hasDerivAt_exp_smul_const' (-K) t
    simpa only [smul_neg] using this
  have h3 := (h1.mul hf).mul h2
  have h4 : HasDerivAt (fun s => evol K s (f s)) _ t :=
    h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => evol_apply K s (f s))
  refine h4.congr_deriv ?_
  simp only [evol_apply, comm, Pi.mul_apply]
  noncomm_ring

/-- A continuous algebra homomorphism intertwines evolutions. -/
lemma map_evol {ℬ : Type*} [NormedRing ℬ] [NormedAlgebra ℂ ℬ] [CompleteSpace ℬ]
    (φ : 𝒜 →ₐ[ℂ] ℬ) (hφ : Continuous φ) (K : 𝒜) (t : ℝ) (A : 𝒜) :
    φ (evol K t A) = evol (φ K) t (φ A) := by
  let : NormedAlgebra ℚ 𝒜 := NormedAlgebra.restrictScalars ℚ ℝ 𝒜
  let : NormedAlgebra ℚ ℬ := NormedAlgebra.restrictScalars ℚ ℝ ℬ
  have e : ∀ s : ℝ, φ (NormedSpace.exp (s • K)) = NormedSpace.exp (s • φ K) := fun s => by
    rw [NormedSpace.map_exp φ hφ]
    congr 1
    rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  have e' : φ (NormedSpace.exp (-(t • K))) = NormedSpace.exp (-(t • φ K)) := by
    have := e (-t); simpa only [neg_smul] using this
  simp only [evol_apply, map_mul, e, e']

end General

namespace SpinRing

variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

/-- A generator is skew if `[K, ·]` is skew-adjoint for the trace inner product. -/
def Skew (K : 𝒜) : Prop := ∀ A C, R.ip (comm K A) C = - R.ip A (comm K C)

variable {R}
lemma Skew.neg {K : 𝒜} (hK : R.Skew K) : R.Skew (-K) := fun A C => by
  simp only [comm_neg_left, map_neg, neg_apply, hK A C]

variable [CompleteSpace 𝒜]

/-- the evolution preserves the inner product -/
lemma Skew.ip_evol {K : 𝒜} (hK : R.Skew K) (t : ℝ) (A C : 𝒜) :
    R.ip (evol K t A) (evol K t C) = R.ip A C := by
  have hd : ∀ t, HasDerivAt (fun s => R.ip (evol K s A) (evol K s C)) 0 t := fun t => by
    have h1 := (R.ip.hasFDerivAt (x := evol K t A)).comp_hasDerivAt t (hasDerivAt_evol' K A t)
    have h2 := h1.clm_apply (hasDerivAt_evol' K C t)
    refine h2.congr_deriv ?_
    change R.ip (comm K (evol K t A)) (evol K t C) + R.ip (evol K t A) (comm K (evol K t C)) = 0
    rw [hK]; ring
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simpa using this

lemma Skew.norm_evol {K : 𝒜} (hK : R.Skew K) (t : ℝ) (A : 𝒜) : ‖evol K t A‖ = ‖A‖ :=
  R.norm_eq_of_ip (hK.ip_evol t A A)

lemma Skew.ip_evol_left {K : 𝒜} (hK : R.Skew K) (t : ℝ) (A C : 𝒜) :
    R.ip (evol K t A) C = R.ip A (evol K (-t) C) := by
  rw [← hK.ip_evol t A (evol K (-t) C), evol_evol_neg]

lemma Triv.evol {z : ZMod N} {K A : 𝒜} (hK : R.Triv z K) (hA : R.Triv z A) (t : ℝ) :
    R.Triv z (Superdiffusion.evol K t A) := fun a => commute_evol (hK a) (hA a) t

omit [CompleteSpace 𝒜] in
lemma triv_HB {z : ZMod N} {B : Finset (ZMod N)} (hz : ∀ x ∈ B, z ≠ x ∧ z ≠ x + 1) :
    R.Triv z (R.HB B) := Triv.sum fun x hx => R.triv_h (hz x hx).1 (hz x hx).2

end SpinRing
end Superdiffusion
