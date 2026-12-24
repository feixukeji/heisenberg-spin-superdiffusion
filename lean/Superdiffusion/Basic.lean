import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An abstract ring of spins 1/2

`SpinRing N 𝒜` collects the facts about the ring `ℤ/N` of spins 1/2 that the power-law
bounds use: the algebra relations of the spin operators, a (real) trace inner product `ip`,
and two symmetries (translation and the cyclic rotation of the three spin axes).
A concrete model by matrices is constructed in `Model.lean`.
-/

open scoped BigOperators

namespace Superdiffusion

/-- The algebra of a ring of `N` spins 1/2, axiomatised by what is used in the proof. -/
structure SpinRing (N : ℕ) (𝒜 : Type*) [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] where
  /-- real part of the (unnormalised) trace inner product `Tr (A† B)` -/
  ip : 𝒜 →L[ℝ] 𝒜 →L[ℝ] ℝ
  ip_self : ∀ A, ip A A = ‖A‖ ^ 2
  ip_comm : ∀ A B, ip A B = ip B A
  ip_I : ∀ A B, ip (Complex.I • A) B = - ip A (Complex.I • B)
  /-- `S x a` is the `a`-th component of the spin at site `x` -/
  S : ZMod N → Fin 3 → 𝒜
  ip_S_mul : ∀ x a A B, ip (S x a * A) B = ip A (S x a * B)
  ip_mul_S : ∀ x a A B, ip (A * S x a) B = ip A (B * S x a)
  S_sq : ∀ x a, S x a * S x a = (1 / 4 : ℂ) • (1 : 𝒜)
  S_mul : ∀ x a, S x a * S x (a + 1) = (Complex.I / 2) • S x (a + 2)
  S_mul' : ∀ x a, S x (a + 1) * S x a = (-(Complex.I / 2)) • S x (a + 2)
  S_comm : ∀ x y a b, x ≠ y → S x a * S y b = S y b * S x a
  /-- translation by one site -/
  shift : 𝒜 →ₐ[ℂ] 𝒜
  shift_S : ∀ x a, shift (S x a) = S (x + 1) a
  ip_shift : ∀ A B, ip (shift A) (shift B) = ip A B
  /-- rotation permuting the three axes cyclically -/
  rot : 𝒜 →ₐ[ℂ] 𝒜
  rot_S : ∀ x a, rot (S x a) = S x (a + 1)
  ip_rot : ∀ A B, ip (rot A) (rot B) = ip A B

namespace SpinRing

variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

/-! ### The inner product -/

lemma norm_eq_of_ip {A B : 𝒜} (h : R.ip A A = R.ip B B) : ‖A‖ = ‖B‖ := by
  rw [R.ip_self, R.ip_self] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Cauchy–Schwarz -/
lemma ip_le (A B : 𝒜) : R.ip A B ≤ ‖A‖ * ‖B‖ := by
  by_cases hA : ‖A‖ = 0
  · have : A = 0 := norm_eq_zero.1 hA
    simp [this]
  by_cases hB : ‖B‖ = 0
  · have : B = 0 := norm_eq_zero.1 hB
    simp [this]
  have hA' : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA)
  have hB' : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB)
  have h := R.ip_self (‖B‖ • A - ‖A‖ • B)
  simp only [map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, R.ip_self] at h
  rw [R.ip_comm B A] at h
  have h0 : 0 ≤ ‖‖B‖ • A - ‖A‖ • B‖ ^ 2 := sq_nonneg _
  rw [← h] at h0
  have h1 : 0 ≤ (2 * (‖A‖ * ‖B‖)) * (‖A‖ * ‖B‖ - R.ip A B) := by nlinarith
  have h2 : 0 < 2 * (‖A‖ * ‖B‖) := by positivity
  have := nonneg_of_mul_nonneg_right h1 h2
  linarith

lemma abs_ip_le (A B : 𝒜) : |R.ip A B| ≤ ‖A‖ * ‖B‖ := by
  rw [abs_le]
  constructor
  · have := R.ip_le (-A) B
    simp only [map_neg, neg_apply, norm_neg] at this
    linarith
  · exact R.ip_le A B

lemma norm_shift (A : 𝒜) : ‖R.shift A‖ = ‖A‖ := R.norm_eq_of_ip (R.ip_shift A A)
lemma norm_rot (A : 𝒜) : ‖R.rot A‖ = ‖A‖ := R.norm_eq_of_ip (R.ip_rot A A)

lemma norm_S_mul (x : ZMod N) (a : Fin 3) (A : 𝒜) : ‖R.S x a * A‖ = ‖A‖ / 2 := by
  have h : ‖R.S x a * A‖ ^ 2 = (‖A‖ / 2) ^ 2 := by
    rw [← R.ip_self, R.ip_S_mul, ← mul_assoc, R.S_sq, smul_mul_assoc, one_mul]
    have : ((1 / 4 : ℂ)) • A = (1 / 4 : ℝ) • A := by
      rw [← Complex.coe_smul]; norm_num
    rw [this, map_smul, smul_eq_mul, R.ip_self]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

lemma norm_mul_S (x : ZMod N) (a : Fin 3) (A : 𝒜) : ‖A * R.S x a‖ = ‖A‖ / 2 := by
  have h : ‖A * R.S x a‖ ^ 2 = (‖A‖ / 2) ^ 2 := by
    rw [← R.ip_self, R.ip_mul_S, mul_assoc, R.S_sq, mul_smul_comm, mul_one]
    have : ((1 / 4 : ℂ)) • A = (1 / 4 : ℝ) • A := by
      rw [← Complex.coe_smul]; norm_num
    rw [this, map_smul, smul_eq_mul, R.ip_self]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-! ### Operators acting trivially at a site; tracelessness at a site -/

/-- `A` acts trivially (as the identity) at the site `z`. -/
def Triv (z : ZMod N) (A : 𝒜) : Prop := ∀ a, Commute (R.S z a) A

lemma triv_S {z x : ZMod N} (h : z ≠ x) (a : Fin 3) : R.Triv z (R.S x a) :=
  fun b => R.S_comm z x b a h

variable {R}
lemma Triv.mul {z : ZMod N} {A B : 𝒜} (hA : R.Triv z A) (hB : R.Triv z B) : R.Triv z (A * B) :=
  fun a => (hA a).mul_right (hB a)
lemma Triv.add {z : ZMod N} {A B : 𝒜} (hA : R.Triv z A) (hB : R.Triv z B) : R.Triv z (A + B) :=
  fun a => (hA a).add_right (hB a)
lemma Triv.sub {z : ZMod N} {A B : 𝒜} (hA : R.Triv z A) (hB : R.Triv z B) : R.Triv z (A - B) :=
  fun a => (hA a).sub_right (hB a)
lemma Triv.neg {z : ZMod N} {A : 𝒜} (hA : R.Triv z A) : R.Triv z (-A) :=
  fun a => (hA a).neg_right
lemma Triv.smul {z : ZMod N} {A : 𝒜} (hA : R.Triv z A) (c : ℂ) : R.Triv z (c • A) :=
  fun a => (hA a).smul_right c
lemma Triv.rsmul {z : ZMod N} {A : 𝒜} (hA : R.Triv z A) (c : ℝ) : R.Triv z (c • A) :=
  fun a => (hA a).smul_right c
lemma Triv.sum {ι : Type*} {z : ZMod N} {s : Finset ι} {f : ι → 𝒜}
    (h : ∀ i ∈ s, R.Triv z (f i)) : R.Triv z (∑ i ∈ s, f i) :=
  fun a => Commute.sum_right _ _ _ fun i hi => h i hi a
lemma triv_zero {z : ZMod N} : R.Triv z 0 := fun _ => Commute.zero_right _
lemma triv_one {z : ZMod N} : R.Triv z 1 := fun _ => Commute.one_right _
variable (R)

/-- The basic orthogonality: a product with a spin operator at `z` is orthogonal to everything
that acts trivially at `z`. -/
lemma ip_triv_mul_S {z : ZMod N} {X Z : 𝒜} (hX : R.Triv z X) (hZ : R.Triv z Z) (a : Fin 3) :
    R.ip X (Z * R.S z a) = 0 := by
  have anti : R.S z (a + 1) * R.S z a = -(R.S z a * R.S z (a + 1)) := by
    rw [R.S_mul, R.S_mul', neg_smul]
  have h1 : R.ip (R.S z (a + 1) * X) (R.S z (a + 1) * (Z * R.S z a))
      = (1 / 4) * R.ip X (Z * R.S z a) := by
    rw [R.ip_S_mul, ← mul_assoc, R.S_sq, smul_mul_assoc, one_mul]
    have : ∀ A : 𝒜, ((1 / 4 : ℂ)) • A = (1 / 4 : ℝ) • A := fun A => by
      rw [← Complex.coe_smul]; norm_num
    rw [this, map_smul, smul_eq_mul]
  have h2 : R.ip (R.S z (a + 1) * X) (R.S z (a + 1) * (Z * R.S z a))
      = -((1 / 4) * R.ip X (Z * R.S z a)) := by
    have e1 : R.S z (a + 1) * X = X * R.S z (a + 1) := hX (a + 1)
    have e2 : R.S z (a + 1) * (Z * R.S z a) = -((Z * R.S z a) * R.S z (a + 1)) := by
      have : R.S z (a + 1) * Z = Z * R.S z (a + 1) := hZ (a + 1)
      rw [← mul_assoc, this, mul_assoc, anti, mul_neg, mul_assoc]
    rw [e1, e2, map_neg, R.ip_mul_S, mul_assoc, R.S_sq, mul_smul_comm, mul_one]
    have : ∀ A : 𝒜, ((1 / 4 : ℂ)) • A = (1 / 4 : ℝ) • A := fun A => by
      rw [← Complex.coe_smul]; norm_num
    rw [this, map_smul, smul_eq_mul]
  linarith

lemma ip_mul_S_triv {z : ZMod N} {X Z : 𝒜} (hX : R.Triv z X) (hZ : R.Triv z Z) (a : Fin 3) :
    R.ip (Z * R.S z a) X = 0 := by
  rw [R.ip_comm]; exact R.ip_triv_mul_S hX hZ a

/-- Distinct components at one site are orthogonal. -/
lemma ip_mul_S_mul_S {z : ZMod N} {X Z : 𝒜} (hX : R.Triv z X) (hZ : R.Triv z Z) {a b : Fin 3}
    (hab : a ≠ b) : R.ip (X * R.S z a) (Z * R.S z b) = 0 := by
  rw [R.ip_mul_S, mul_assoc]
  obtain ⟨c, k, hc⟩ : ∃ (c : ℂ) (k : Fin 3), R.S z b * R.S z a = c • R.S z k := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | skip
    · exact ⟨_, _, R.S_mul' z 0⟩
    · exact ⟨_, _, R.S_mul z 2⟩
    · exact ⟨_, _, R.S_mul z 0⟩
    · exact ⟨_, _, R.S_mul' z 1⟩
    · exact ⟨_, _, R.S_mul' z 2⟩
    · exact ⟨_, _, R.S_mul z 1⟩
  rw [hc, mul_smul_comm, ← smul_mul_assoc]
  exact R.ip_triv_mul_S hX (hZ.smul c) k

lemma ip_mul_S_mul_S_same {z : ZMod N} (X Z : 𝒜) (a : Fin 3) :
    R.ip (X * R.S z a) (Z * R.S z a) = (1 / 4) * R.ip X Z := by
  rw [R.ip_mul_S, mul_assoc, R.S_sq, mul_smul_comm, mul_one]
  have : ∀ A : 𝒜, ((1 / 4 : ℂ)) • A = (1 / 4 : ℝ) • A := fun A => by
    rw [← Complex.coe_smul]; norm_num
  rw [this, map_smul, smul_eq_mul]

/-! ### Hamiltonian and currents -/

/-- bond energy `h_x = S_x · S_{x+1}` -/
def h (x : ZMod N) : 𝒜 := ∑ a, R.S x a * R.S (x + 1) a

/-- the current `j_x = S_x × S_{x+1}`; the paper's `j_x` is the third component `j x 2` -/
def j (x : ZMod N) (c : Fin 3) : 𝒜 :=
  R.S x (c + 1) * R.S (x + 1) (c + 2) - R.S x (c + 2) * R.S (x + 1) (c + 1)

lemma norm_h_mul (x : ZMod N) (A : 𝒜) : ‖R.h x * A‖ ≤ 3 / 4 * ‖A‖ := by
  unfold h
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a : Fin 3, ‖R.S x a * R.S (x + 1) a * A‖ = ‖A‖ / 4 := fun a => by
    rw [mul_assoc, R.norm_S_mul, R.norm_S_mul]; ring
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num; linarith

lemma norm_mul_h (x : ZMod N) (A : 𝒜) : ‖A * R.h x‖ ≤ 3 / 4 * ‖A‖ := by
  unfold h
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a : Fin 3, ‖A * (R.S x a * R.S (x + 1) a)‖ = ‖A‖ / 4 := fun a => by
    rw [← mul_assoc, R.norm_mul_S, R.norm_mul_S]; ring
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num; linarith

lemma norm_mul_j (x : ZMod N) (c : Fin 3) (A : 𝒜) : ‖A * R.j x c‖ ≤ ‖A‖ / 2 := by
  unfold j
  rw [mul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [← mul_assoc, ← mul_assoc, R.norm_mul_S, R.norm_mul_S, R.norm_mul_S, R.norm_mul_S]
  linarith

lemma triv_h {z x : ZMod N} (h1 : z ≠ x) (h2 : z ≠ x + 1) : R.Triv z (R.h x) :=
  Triv.sum fun a _ => (R.triv_S h1 a).mul (R.triv_S h2 a)

lemma triv_j {z x : ZMod N} (h1 : z ≠ x) (h2 : z ≠ x + 1) (c : Fin 3) : R.Triv z (R.j x c) :=
  ((R.triv_S h1 _).mul (R.triv_S h2 _)).sub ((R.triv_S h1 _).mul (R.triv_S h2 _))

/-- If `A` acts trivially at both ends of the bond `x`, it commutes with `h x`. -/
lemma commute_h {x : ZMod N} {A : 𝒜} (h1 : R.Triv x A) (h2 : R.Triv (x + 1) A) :
    Commute (R.h x) A :=
  Commute.sum_left _ _ _ fun a _ => (h1 a).mul_left (h2 a)

lemma shift_h (x : ZMod N) : R.shift (R.h x) = R.h (x + 1) := by
  simp only [h, map_sum, map_mul, R.shift_S]
lemma shift_j (x : ZMod N) (c : Fin 3) : R.shift (R.j x c) = R.j (x + 1) c := by
  simp only [j, map_sub, map_mul, R.shift_S]
lemma rot_h (x : ZMod N) : R.rot (R.h x) = R.h x := by
  simp only [h, map_sum, map_mul, R.rot_S]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun a => R.S x a * R.S (x + 1) a)
lemma rot_j (x : ZMod N) (c : Fin 3) : R.rot (R.j x c) = R.j x (c + 1) := by
  simp only [j, map_sub, map_mul, R.rot_S]
  rw [add_right_comm c 1 2]

/-- the energy of a set of bonds -/
def HB (B : Finset (ZMod N)) : 𝒜 := ∑ x ∈ B, R.h x

/-- the ring Hamiltonian -/
def H [NeZero N] : 𝒜 := R.HB Finset.univ

end SpinRing
end Superdiffusion
