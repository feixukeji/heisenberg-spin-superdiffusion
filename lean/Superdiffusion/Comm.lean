import Superdiffusion.Basic

/-! # Sites on the ring, commutators -/

open scoped BigOperators

namespace Superdiffusion

lemma zcast_inj {N : ℕ} {a b : ℤ} (h : |a - b| < N) (e : ((a : ℤ) : ZMod N) = (b : ZMod N)) :
    a = b := by
  have h1 : (N : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).1 e.symm
  have := Int.eq_zero_of_abs_lt_dvd h1 h
  omega

/-- same, for sites written relative to a base point -/
lemma site_inj {N : ℕ} {x : ZMod N} {a b : ℤ} (h : |a - b| < N)
    (e : x + ((a : ℤ) : ZMod N) = x + (b : ZMod N)) : a = b :=
  zcast_inj h (add_left_cancel e)

/-- the bonds `x-k, …, x+k` -/
noncomputable def bonds {N : ℕ} (x : ZMod N) (k : ℕ) : Finset (ZMod N) :=
  (Finset.Icc (-(k : ℤ)) k).image fun i : ℤ => x + (i : ZMod N)

lemma mem_bonds {N : ℕ} {x z : ZMod N} {k : ℕ} :
    z ∈ bonds x k ↔ ∃ i : ℤ, (-(k : ℤ) ≤ i ∧ i ≤ k) ∧ z = x + (i : ZMod N) := by
  simp only [bonds, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩⟩

lemma bonds_subset {N : ℕ} (x : ZMod N) {k l : ℕ} (h : k ≤ l) : bonds x k ⊆ bonds x l := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_bonds.1 hz
  exact mem_bonds.2 ⟨i, ⟨by omega, by omega⟩, rfl⟩

/-- `A` is supported on the sites `x-k, …, x+k+1` -/
def SpinRing.Supp {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)
    (x : ZMod N) (k : ℕ) (A : 𝒜) : Prop :=
  ∀ z : ZMod N, (∀ i : ℤ, -(k : ℤ) ≤ i → i ≤ k + 1 → z ≠ x + (i : ZMod N)) → R.Triv z A

section General

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]

/-- the commutator `[K, A]`, generator of the evolution -/
def comm (K A : 𝒜) : 𝒜 := K * A - A * K

lemma comm_smul (c : ℂ) (K A : 𝒜) : comm (c • K) A = c • comm K A := by
  simp [comm, smul_sub]
lemma comm_csmul_right (c : ℂ) (K A : 𝒜) : comm K (c • A) = c • comm K A := by
  simp [comm, smul_sub]
lemma comm_mul (K A B : 𝒜) : comm K (A * B) = comm K A * B + A * comm K B := by
  simp only [comm]; noncomm_ring
lemma comm_add (K A B : 𝒜) : comm K (A + B) = comm K A + comm K B := by
  simp only [comm]; noncomm_ring
lemma comm_sub (K A B : 𝒜) : comm K (A - B) = comm K A - comm K B := by
  simp only [comm]; noncomm_ring
lemma comm_neg (K A : 𝒜) : comm K (-A) = - comm K A := by
  simp only [comm]; noncomm_ring
lemma comm_neg_left (K A : 𝒜) : comm (-K) A = - comm K A := by
  simp only [comm]; noncomm_ring
lemma comm_rsmul (c : ℝ) (K A : 𝒜) : comm K (c • A) = c • comm K A := by
  simp [comm, smul_sub]
lemma comm_sum {ι : Type*} (s : Finset ι) (K : 𝒜) (f : ι → 𝒜) :
    comm K (∑ i ∈ s, f i) = ∑ i ∈ s, comm K (f i) := by
  simp [comm, Finset.mul_sum, Finset.sum_mul]
lemma comm_sum_left {ι : Type*} (s : Finset ι) (K : ι → 𝒜) (A : 𝒜) :
    comm (∑ i ∈ s, K i) A = ∑ i ∈ s, comm (K i) A := by
  simp [comm, Finset.mul_sum, Finset.sum_mul]
lemma comm_eq_zero {K A : 𝒜} (h : Commute K A) : comm K A = 0 := by
  simp [comm, h.eq]
lemma comm_add_left (K L A : 𝒜) : comm (K + L) A = comm K A + comm L A := by
  simp only [comm]; noncomm_ring

end General

namespace SpinRing

variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

lemma ne_succ {N : ℕ} (hN : 3 ≤ N) (y : ZMod N) : y ≠ y + 1 := fun h => by
  have := site_inj (N := N) (x := y) (a := 0) (b := 1) (by simp; omega) (by simpa using h)
  omega

lemma ip_h_mul (x : ZMod N) (A B : 𝒜) (hx : x ≠ x + 1) :
    R.ip (R.h x * A) B = R.ip A (R.h x * B) := by
  simp only [h, Finset.sum_mul, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, R.ip_S_mul, R.ip_S_mul, ← mul_assoc, ← R.S_comm x (x+1) a a hx, mul_assoc]

lemma ip_mul_h (x : ZMod N) (A B : 𝒜) (hx : x ≠ x + 1) :
    R.ip (A * R.h x) B = R.ip A (B * R.h x) := by
  simp only [h, Finset.mul_sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, R.ip_mul_S, R.ip_mul_S, mul_assoc, ← R.S_comm x (x+1) a a hx, ]

/-- `i[H_B, ·]` is skew-adjoint. -/
lemma ip_comm_HB (hN : ∀ x : ZMod N, x ≠ x + 1) (B : Finset (ZMod N)) (A C : 𝒜) :
    R.ip (comm (Complex.I • R.HB B) A) C = - R.ip A (comm (Complex.I • R.HB B) C) := by
  rw [comm_smul, comm_smul, R.ip_I]
  congr 1
  simp only [HB, comm_sum_left, Finset.smul_sum, map_sum,
    sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [comm, smul_sub, map_sub, sub_apply]
  rw [← mul_smul_comm, ← smul_mul_assoc, R.ip_h_mul x _ _ (hN x), R.ip_mul_h x _ _ (hN x)]

end SpinRing
end Superdiffusion
