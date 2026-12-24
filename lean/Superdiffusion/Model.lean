import Superdiffusion.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The concrete model: spin-1/2 matrices on `(ℂ²)^{⊗Λ}`
-/

open scoped BigOperators Matrix Kronecker Matrix.Norms.Frobenius

namespace Superdiffusion

/-- the three Pauli matrices -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- operators on the Hilbert space `(ℂ²)^{⊗Λ}`, as matrices in the product basis -/
abbrev Op (Λ : Type*) [Fintype Λ] [DecidableEq Λ] := Matrix (Λ → Fin 2) (Λ → Fin 2) ℂ

section
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- the spin operator `S^a_x = σ^a_x / 2` -/
noncomputable def spin (x : Λ) (a : Fin 3) : Op Λ :=
  fun σ τ => if ∀ y, y ≠ x → σ y = τ y then pauli a (σ x) (τ x) / 2 else 0

/-- tensor product of one-site operators -/
def pd (M : Λ → Matrix (Fin 2) (Fin 2) ℂ) : Op Λ := fun σ τ => ∏ x, M x (σ x) (τ x)

lemma pd_mul (M M' : Λ → Matrix (Fin 2) (Fin 2) ℂ) : pd M * pd M' = pd fun x => M x * M' x := by
  ext σ τ
  simp only [Matrix.mul_apply, pd]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.prod_mul_distrib]

lemma pd_one : pd (fun _ : Λ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext σ τ
  simp only [pd, Matrix.one_apply]
  by_cases h : σ = τ
  · simp [h]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

lemma pd_conjTranspose (M : Λ → Matrix (Fin 2) (Fin 2) ℂ) : (pd M)ᴴ = pd fun x => (M x)ᴴ := by
  ext σ τ
  simp [pd, Matrix.conjTranspose_apply]

/-- one-site operator -/
def site (x : Λ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Op Λ := pd (Function.update (fun _ => 1) x M)

lemma site_apply (x : Λ) (M : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : Λ → Fin 2) :
    site x M σ τ = if ∀ y, y ≠ x → σ y = τ y then M (σ x) (τ x) else 0 := by
  rw [site, pd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro y hy
    have hy' := Finset.ne_of_mem_erase hy
    rw [Function.update_of_ne hy', h y hy']; simp
  · push Not at h
    obtain ⟨y, hy, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩), mul_zero]
    rw [Function.update_of_ne hy]; simp [hne]

lemma spin_eq (x : Λ) (a : Fin 3) : spin x a = site x ((1 / 2 : ℂ) • pauli a) := by
  ext σ τ
  rw [site_apply, spin]
  split_ifs
  · simp only [Matrix.smul_apply, smul_eq_mul]; ring
  · rfl

lemma site_mul (x : Λ) (M M' : Matrix (Fin 2) (Fin 2) ℂ) :
    site x M * site x M' = site x (M * M') := by
  rw [site, site, pd_mul, site]
  congr 1; funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

lemma site_comm {x y : Λ} (h : x ≠ y) (M M' : Matrix (Fin 2) (Fin 2) ℂ) :
    site x M * site y M' = site y M' * site x M := by
  rw [site, site, pd_mul, pd_mul]
  congr 1; funext z
  by_cases h1 : z = x
  · subst h1; simp [h]
  · by_cases h2 : z = y
    · subst h2; simp [h1]
    · simp [h1, h2]

lemma site_smul (x : Λ) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : site x (c • M) = c • site x M := by
  ext σ τ
  simp only [site_apply, Matrix.smul_apply]
  split_ifs <;> simp

lemma site_one (x : Λ) : site x 1 = (1 : Op Λ) := by
  rw [site, ← pd_one]; congr 1; funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h]

lemma pauli_sq (a : Fin 3) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli_mul (a : Fin 3) : pauli a * pauli (a + 1) = Complex.I • pauli (a + 2) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli_mul' (a : Fin 3) : pauli (a + 1) * pauli a = (-Complex.I) • pauli (a + 2) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli_star (a : Fin 3) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply]

lemma spin_sq (x : Λ) (a : Fin 3) : spin x a * spin x a = (1 / 4 : ℂ) • (1 : Op Λ) := by
  rw [spin_eq, site_mul, ← site_one x, ← site_smul]
  congr 1
  rw [smul_mul_smul_comm, pauli_sq]; norm_num

lemma spin_mul (x : Λ) (a : Fin 3) :
    spin x a * spin x (a + 1) = (Complex.I / 2) • (spin x (a + 2) : Op Λ) := by
  rw [spin_eq, spin_eq, spin_eq, site_mul, ← site_smul]
  congr 1
  rw [smul_mul_smul_comm, pauli_mul, smul_smul, smul_smul]; congr 1; ring

lemma spin_mul' (x : Λ) (a : Fin 3) :
    spin x (a + 1) * spin x a = (-(Complex.I / 2)) • (spin x (a + 2) : Op Λ) := by
  rw [spin_eq, spin_eq, spin_eq, site_mul, ← site_smul]
  congr 1
  rw [smul_mul_smul_comm, pauli_mul', smul_smul, smul_smul]; congr 1; ring

lemma spin_comm {x y : Λ} (a b : Fin 3) (h : x ≠ y) :
    (spin x a * spin y b : Op Λ) = spin y b * spin x a := by
  rw [spin_eq, spin_eq, site_comm h]

lemma spin_star (x : Λ) (a : Fin 3) : (spin x a : Op Λ)ᴴ = spin x a := by
  rw [spin_eq, site, pd_conjTranspose]
  congr 1; funext y
  by_cases h : y = x
  · subst h; simp [pauli_star]
  · simp [h]

/-! ### Embedding a smaller system -/

section emb
variable {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ']

/-- configurations on `Λ` = configurations on `ι(Λ')` × configurations on the rest -/
noncomputable def cfgEquiv (ι : Λ' ↪ Λ) :
    (Λ → Fin 2) ≃ (Λ' → Fin 2) × ({y // y ∉ Set.range ι} → Fin 2) where
  toFun σ := (fun i => σ (ι i), fun y => σ y)
  invFun p := fun y => by
    classical
    exact if h : y ∈ Set.range ι then p.1 h.choose else p.2 ⟨y, h⟩
  left_inv σ := by
    funext y
    by_cases h : y ∈ Set.range ι
    · simp only [h, dif_pos]; exact congrArg σ h.choose_spec
    · simp only [h, dif_neg, not_false_eq_true]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      have h : ι i ∈ Set.range ι := ⟨i, rfl⟩
      simp only [h, dif_pos]
      exact congrArg p.1 (ι.injective h.choose_spec)
    · funext y; simp only [y.2, dif_neg, not_false_eq_true]

open Classical in
/-- `A ↦ A ⊗ 1` along an injection of sites -/
noncomputable def emb (ι : Λ' ↪ Λ) : Op Λ' →ₐ[ℂ] Op Λ where
  toFun A := (A ⊗ₖ (1 : Matrix ({y // y ∉ Set.range ι} → Fin 2) _ ℂ)).submatrix
    (cfgEquiv ι) (cfgEquiv ι)
  map_one' := by rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  map_mul' A B := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := by rw [Matrix.zero_kronecker, Matrix.submatrix_zero]; rfl
  map_add' A B := by rw [Matrix.add_kronecker, Matrix.submatrix_add]; rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
      Matrix.one_kronecker_one, Matrix.submatrix_smul]
    simp

open Classical in
lemma emb_apply (ι : Λ' ↪ Λ) (A : Op Λ') : emb ι A
    = (A ⊗ₖ (1 : Matrix ({y // y ∉ Set.range ι} → Fin 2) _ ℂ)).submatrix
      (cfgEquiv ι) (cfgEquiv ι) := rfl

lemma emb_spin (ι : Λ' ↪ Λ) (x : Λ') (a : Fin 3) : emb ι (spin x a) = spin (ι x) a := by
  classical
  ext σ τ
  rw [emb_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  change spin x a (fun i => σ (ι i)) (fun i => τ (ι i))
    * (1 : Matrix ({y // y ∉ Set.range ι} → Fin 2) ({y // y ∉ Set.range ι} → Fin 2) ℂ)
      (fun y : {y // y ∉ Set.range ι} => σ y) (fun y : {y // y ∉ Set.range ι} => τ y)
    = spin (ι x) a σ τ
  rw [Matrix.one_apply]
  unfold spin
  beta_reduce
  by_cases h : ∀ y, y ≠ ι x → σ y = τ y
  · have h1 : ∀ y, y ≠ x → σ (ι y) = τ (ι y) := fun y hy => h _ fun he => hy (ι.injective he)
    have h2 : (fun y : {y // y ∉ Set.range ι} => σ y)
        = fun y : {y // y ∉ Set.range ι} => τ y := by
      funext y; exact h y fun he => y.2 ⟨x, he.symm⟩
    rw [if_pos h, if_pos h1, if_pos h2, mul_one]
  · rw [if_neg h]
    by_cases h1 : ∀ y, y ≠ x → σ (ι y) = τ (ι y)
    · have h2 : (fun y : {y // y ∉ Set.range ι} => σ y)
          ≠ fun y : {y // y ∉ Set.range ι} => τ y := by
        intro he
        apply h
        intro y hy
        by_cases hr : y ∈ Set.range ι
        · obtain ⟨i, rfl⟩ := hr; exact h1 i fun hi => hy (by rw [hi])
        · exact congrFun he ⟨y, hr⟩
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma emb_star (ι : Λ' ↪ Λ) (A : Op Λ') : emb ι Aᴴ = (emb ι A)ᴴ := by
  classical
  rw [emb_apply, emb_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

lemma trace_submatrix_equiv' {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m m ℂ)
    (e : n ≃ m) : (M.submatrix e e).trace = M.trace :=
  Equiv.sum_comp e fun i => M i i

/-- normalised trace -/
noncomputable def ntr (A : Op Λ) : ℂ := A.trace / 2 ^ Fintype.card Λ

lemma card_cfg : Fintype.card (Λ → Fin 2) = 2 ^ Fintype.card Λ := by simp

lemma ntr_one : ntr (1 : Op Λ) = 1 := by
  rw [ntr, Matrix.trace_one, card_cfg]; push_cast; field_simp

lemma ntr_emb (ι : Λ' ↪ Λ) (A : Op Λ') : ntr (emb ι A) = ntr A := by
  classical
  have h1 : (emb ι A).trace
      = A.trace * (Fintype.card ({y // y ∉ Set.range ι} → Fin 2) : ℂ) := by
    rw [emb_apply, trace_submatrix_equiv', Matrix.trace_kronecker, Matrix.trace_one]
  have h2 : (emb ι (1 : Op Λ')).trace
      = (1 : Op Λ').trace * (Fintype.card ({y // y ∉ Set.range ι} → Fin 2) : ℂ) := by
    rw [emb_apply, trace_submatrix_equiv', Matrix.trace_kronecker, Matrix.trace_one, Matrix.trace_one]
  rw [map_one, Matrix.trace_one, Matrix.trace_one, card_cfg, card_cfg] at h2
  push_cast at h2
  have h3 : (2 : ℂ) ^ Fintype.card Λ ≠ 0 := pow_ne_zero _ two_ne_zero
  have h4 : (2 : ℂ) ^ Fintype.card Λ' ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [ntr, ntr, h1, div_eq_div_iff h3 h4, h2]; ring

lemma continuous_emb (ι : Λ' ↪ Λ) : Continuous (emb ι : Op Λ' → Op Λ) :=
  (emb ι).toLinearMap.continuous_of_finiteDimensional

end emb

/-! ### Rotation of the spin axes -/

/-- the SU(2) matrix rotating the axes cyclically -/
noncomputable def rotU : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1 - Complex.I, -1 - Complex.I; 1 - Complex.I, 1 + Complex.I]

lemma rotU_mul : rotU * rotUᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff]
    <;> norm_num

lemma rotU_mul' : rotUᴴ * rotU = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff]
    <;> norm_num

lemma rotU_pauli (a : Fin 3) : rotU * pauli a * rotUᴴ = pauli (a + 1) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotU, pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.ext_iff] <;> norm_num

/-- global rotation operator -/
noncomputable def glU : Op Λ := pd fun _ => rotU

lemma glU_mul : (glU : Op Λ) * (glU : Op Λ)ᴴ = 1 := by
  rw [glU, pd_conjTranspose, pd_mul, ← pd_one]; simp only [rotU_mul]
lemma glU_mul' : (glU : Op Λ)ᴴ * (glU : Op Λ) = 1 := by
  rw [glU, pd_conjTranspose, pd_mul, ← pd_one]; simp only [rotU_mul']

/-- conjugation by the global rotation -/
noncomputable def rotHom : Op Λ →ₐ[ℂ] Op Λ where
  toFun A := glU * A * glUᴴ
  map_one' := by rw [mul_one, glU_mul]
  map_mul' A B := by
    calc _ = glU * A * 1 * B * glUᴴ := by simp only [mul_assoc, mul_one]
      _ = _ := by rw [← glU_mul']; simp only [mul_assoc]
  map_zero' := by simp
  map_add' A B := by rw [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, glU_mul]

lemma rotHom_apply (A : Op Λ) : rotHom A = glU * A * glUᴴ := rfl

lemma rotHom_spin (x : Λ) (a : Fin 3) : rotHom (spin x a) = (spin x (a + 1) : Op Λ) := by
  rw [rotHom_apply, spin_eq, spin_eq, site, site, glU, pd_conjTranspose, pd_mul, pd_mul]
  congr 1; funext y
  by_cases h : y = x
  · subst h; simp [rotU_pauli]
  · simp [h, rotU_mul]

lemma rotHom_star (A : Op Λ) : rotHom Aᴴ = (rotHom A)ᴴ := by
  simp only [rotHom_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

lemma trace_rotHom (A : Op Λ) : (rotHom A).trace = A.trace := by
  rw [rotHom_apply, Matrix.trace_mul_comm, ← mul_assoc, glU_mul', one_mul]

/-! ### The trace inner product -/

/-- `(A, B) ↦ Re Tr (A† B)` -/
noncomputable def trIp : Op Λ →L[ℝ] Op Λ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.toContinuousLinearMap
        { toFun := fun B => (Aᴴ * B).trace.re
          map_add' := fun B C => by rw [mul_add, Matrix.trace_add, Complex.add_re]
          map_smul' := fun c B => by
            rw [mul_smul_comm, Matrix.trace_smul]
            simp }
      map_add' := fun A A' => by
        ext B
        simp [add_mul, Matrix.trace_add]
      map_smul' := fun c A => by
        ext B
        simp [Matrix.conjTranspose_smul, Matrix.trace_smul] }

lemma trIp_apply (A B : Op Λ) : trIp A B = (Aᴴ * B).trace.re := rfl

lemma trIp_self (A : Op Λ) : trIp A A = ‖A‖ ^ 2 := by
  rw [trIp_apply, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  swap
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.ofReal_re]
  norm_cast

lemma trIp_comm (A B : Op Λ) : trIp A B = trIp B A := by
  rw [trIp_apply, trIp_apply]
  have : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [this]; simp

lemma trIp_I (A B : Op Λ) : trIp (Complex.I • A) B = -trIp A (Complex.I • B) := by
  rw [trIp_apply, trIp_apply, Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_smul, Matrix.trace_smul]
  simp

lemma trIp_spin_mul (x : Λ) (a : Fin 3) (A B : Op Λ) :
    trIp (spin x a * A) B = trIp A (spin x a * B) := by
  rw [trIp_apply, trIp_apply, Matrix.conjTranspose_mul, spin_star, mul_assoc]

lemma trIp_mul_spin (x : Λ) (a : Fin 3) (A B : Op Λ) :
    trIp (A * spin x a) B = trIp A (B * spin x a) := by
  rw [trIp_apply, trIp_apply, Matrix.conjTranspose_mul, spin_star, mul_assoc,
    Matrix.trace_mul_comm, mul_assoc]

lemma trIp_emb (e : Λ ≃ Λ) (A B : Op Λ) :
    trIp (emb e.toEmbedding A) (emb e.toEmbedding B) = trIp A B := by
  have h := ntr_emb e.toEmbedding (Aᴴ * B)
  rw [map_mul, emb_star, ntr, ntr, div_left_inj' (pow_ne_zero _ two_ne_zero)] at h
  rw [trIp_apply, trIp_apply, h]

lemma trIp_rot (A B : Op Λ) : trIp (rotHom A) (rotHom B) = trIp A B := by
  rw [trIp_apply, trIp_apply, ← rotHom_star, ← map_mul, trace_rotHom]

end

/-- **The matrix model** satisfies the axioms of `SpinRing`. -/
noncomputable def ringModel (N : ℕ) [NeZero N] : SpinRing N (Op (ZMod N)) where
  ip := trIp
  ip_self := trIp_self
  ip_comm := trIp_comm
  ip_I := trIp_I
  S := spin
  ip_S_mul := trIp_spin_mul
  ip_mul_S := trIp_mul_spin
  S_sq := spin_sq
  S_mul := spin_mul
  S_mul' := spin_mul'
  S_comm _ _ a b h := spin_comm a b h
  shift := emb (Equiv.addRight (1 : ZMod N)).toEmbedding
  shift_S x a := by rw [emb_spin]; rfl
  ip_shift := trIp_emb _
  rot := rotHom
  rot_S := rotHom_spin
  ip_rot := trIp_rot

end Superdiffusion
