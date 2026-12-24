import Superdiffusion.Orth
import Superdiffusion.Tri

/-!
# The cut-off weights and the block structure of the change of `𝒴` (paper: Sections 3 and 5)
-/

open scoped BigOperators

namespace Superdiffusion

/-- the weight `v(ρ) = b⁻³ ∑_{j<b} tri b (ρ - c - j)`; it has mass one, and its difference
quotient is a difference of two triangular windows -/
noncomputable def wt (b c : ℕ) (ρ : ℕ) : ℝ :=
  1 / (b : ℝ) ^ 3 * ∑ j ∈ Finset.range b, tri b ((ρ : ℤ) - ((c : ℤ) + j))

lemma wt_nonneg (b c ρ : ℕ) : 0 ≤ wt b c ρ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => tri_nonneg _ _)

lemma wt_ne_zero {b c ρ : ℕ} (h : wt b c ρ ≠ 0) : c < ρ + b ∧ ρ + 1 < c + 2 * b := by
  by_contra hcon
  apply h
  rw [wt, Finset.sum_eq_zero, mul_zero]
  intro j hj
  have := Finset.mem_range.1 hj
  apply tri_eq_zero
  rcases le_total 0 ((ρ : ℤ) - ((c : ℤ) + j)) with h0 | h0
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_nonpos h0]; omega

lemma sum_tri_shift {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℤ → E) {b M : ℕ} {k : ℤ}
    (h1 : (b : ℤ) ≤ k) (h2 : k + b ≤ M + 1) :
    ∑ r ∈ Finset.range M, tri b (((r + 1 : ℕ) : ℤ) - k) • f ((r + 1 : ℕ) : ℤ)
      = ∑ z ∈ Finset.Icc (-(b : ℤ)) b, tri b z • f (k + z) := by
  have hz : ∀ z : ℤ, tri b z • f (k + z) ≠ 0 → |z| < b := fun z hz => by
    by_contra hc
    exact hz (by rw [tri_eq_zero (not_lt.1 hc), zero_smul])
  refine Finset.sum_bij_ne_zero (fun r _ _ => ((r + 1 : ℕ) : ℤ) - k) ?_ ?_ ?_ ?_
  · intro r _ hr
    have := abs_lt.1 (hz (((r + 1 : ℕ) : ℤ) - k) (by rwa [add_sub_cancel]))
    rw [Finset.mem_Icc]; omega
  · intro r _ _ r' _ _ h; push_cast at h; omega
  · intro z _ hz'
    have := abs_lt.1 (hz z hz')
    refine ⟨(k + z - 1).toNat, Finset.mem_range.2 (by omega), ?_, by push_cast; omega⟩
    have e : (((k + z - 1).toNat + 1 : ℕ) : ℤ) = k + z := by push_cast; omega
    rw [e, add_sub_cancel_left]; exact hz'
  · intro r _ _; rw [add_sub_cancel]

lemma sum_wt {b c M : ℕ} (hb : 1 ≤ b) (hc : b ≤ c) (hM : c + 2 * b ≤ M + 2) :
    ∑ r ∈ Finset.range M, wt b c (r + 1) = 1 := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  simp only [wt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ j ∈ Finset.range b, ∑ r ∈ Finset.range M, tri b (((r + 1 : ℕ) : ℤ) - ((c : ℤ) + j))
      = (b : ℝ) ^ 2 := fun j hj => by
    have := Finset.mem_range.1 hj
    have h := sum_tri_shift (fun _ => (1 : ℝ)) (b := b) (M := M) (k := (c : ℤ) + j)
      (by omega) (by omega)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, sum_tri]
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

namespace SpinRing
variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

section alg

/-- window operator built from an arbitrary family `a` -/
noncomputable def WW (b : ℕ) (a : ZMod N → Fin 3 → 𝒜) (x : ZMod N) : Fin 3 → 𝒜 :=
  ∑ z ∈ Finset.Icc (-(b : ℤ)) b, tri b z • a (x + (z : ZMod N))

lemma PL_wt {b c M : ℕ} (hc : b ≤ c) (hM : c + 2 * b ≤ M + 2) (a : ZMod N → Fin 3 → 𝒜)
    (y : ZMod N) : PL (wt b c) M a y
      = (1 / (b : ℝ) ^ 3) • ∑ j ∈ Finset.range b, WW b a (y - ((c + j + 1 : ℕ) : ZMod N)) := by
  simp only [PL, wt, mul_smul, Finset.sum_smul, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  have h := sum_tri_shift (fun ρ : ℤ => a (y - ((ρ + 1 : ℤ) : ZMod N))) (b := b) (M := M)
    (k := (c : ℤ) + j) (by omega) (by omega)
  refine (Finset.sum_congr rfl fun r _ => ?_).trans (h.trans ?_)
  · congr 3; push_cast; ring
  rw [WW]
  refine Finset.sum_bij (fun z _ => -z) ?_ ?_ ?_ ?_
  · intro z hz; rw [Finset.mem_Icc] at hz ⊢; omega
  · intro z _ w _ h; omega
  · intro z hz; exact ⟨-z, by rw [Finset.mem_Icc] at hz ⊢; omega, by ring⟩
  · intro z _
    rw [tri_neg]; congr 2; push_cast; ring

lemma PR_wt {b c M : ℕ} (hc : b ≤ c) (hM : c + 2 * b ≤ M + 2) (a : ZMod N → Fin 3 → 𝒜)
    (y : ZMod N) : PR (wt b c) M a y
      = (1 / (b : ℝ) ^ 3) • ∑ j ∈ Finset.range b, WW b a (y + ((c + j : ℕ) : ZMod N)) := by
  simp only [PR, wt, mul_smul, Finset.sum_smul, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  have h := sum_tri_shift (fun ρ : ℤ => a (y + (ρ : ZMod N))) (b := b) (M := M)
    (k := (c : ℤ) + j) (by omega) (by omega)
  refine (Finset.sum_congr rfl fun r _ => ?_).trans (h.trans ?_)
  · congr 3
    rw [Int.cast_natCast]
  rw [WW]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2; push_cast; ring

lemma PL_diff {b c M : ℕ} (hc : b ≤ c) (hM : c + 2 * b ≤ M + 2) (a : ZMod N → Fin 3 → 𝒜)
    (y : ZMod N) : PL (wt b c) M a (y + 1) - PL (wt b c) M a y
      = (1 / (b : ℝ) ^ 3) • (WW b a (y - (c : ZMod N)) - WW b a (y - ((c + b : ℕ) : ZMod N))) := by
  rw [PL_wt hc hM, PL_wt hc hM, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have := Finset.sum_range_sub' (fun j : ℕ => WW b a (y - ((c + j : ℕ) : ZMod N))) b
  rw [add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  push_cast; ring

lemma PR_diff {b c M : ℕ} (hc : b ≤ c) (hM : c + 2 * b ≤ M + 2) (a : ZMod N → Fin 3 → 𝒜)
    (y : ZMod N) : PR (wt b c) M a (y + 1) - PR (wt b c) M a y
      = (1 / (b : ℝ) ^ 3) • (WW b a (y + ((c + b : ℕ) : ZMod N)) - WW b a (y + (c : ZMod N))) := by
  rw [PR_wt hc hM, PR_wt hc hM, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have := Finset.sum_range_sub (fun j : ℕ => WW b a (y + ((c + j : ℕ) : ZMod N))) b
  rw [add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  push_cast; ring

variable [NeZero N]

lemma PL_sub (v : ℕ → ℝ) (M : ℕ) (a a' : ZMod N → Fin 3 → 𝒜) (y : ZMod N) :
    PL v M (a - a') y = PL v M a y - PL v M a' y := by
  simp only [PL, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
lemma PR_sub (v : ℕ → ℝ) (M : ℕ) (a a' : ZMod N → Fin 3 → 𝒜) (y : ZMod N) :
    PR v M (a - a') y = PR v M a y - PR v M a' y := by
  simp only [PR, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma F_sub (v : ℕ → ℝ) (M : ℕ) (a a' : ZMod N → Fin 3 → 𝒜) :
    R.F v M (a - a') = R.F v M a - R.F v M a' := by
  simp only [F, PL_sub, PR_sub, cr_sub_left, Finset.sum_sub_distrib]; abel

/-- the volume term `∑_x (a_x × ṁ_x)³` -/
noncomputable def Kd (v : ℕ → ℝ) (M : ℕ) (a : ZMod N → Fin 3 → 𝒜) : 𝒜 :=
  ∑ y : ZMod N, cr (PL v M a (y + 1) - PL v M a y) (R.j y)
    + ∑ y : ZMod N, cr (PR v M a (y + 1) - PR v M a y) (R.j y)

lemma comm_F (hN : 3 ≤ N) (v : ℕ → ℝ) (M : ℕ) (a : ZMod N → Fin 3 → 𝒜) :
    comm (Complex.I • R.H) (R.F v M a)
      = R.F v M (fun x c => comm (Complex.I • R.H) (a x c)) + R.Kd v M a := by
  have hS : ∀ y : ZMod N, (fun c => comm (Complex.I • R.H) (R.S y c)) = R.j (y - 1) - R.j y :=
    fun y => by funext c; rw [R.comm_H_S hN]; rfl
  have hP : ∀ P : ZMod N → Fin 3 → 𝒜, ∑ y : ZMod N, cr (P y) (R.j (y - 1) - R.j y)
      = ∑ y : ZMod N, cr (P (y + 1) - P y) (R.j y) := fun P => by
    simp only [cr_sub_left, cr_sub_right, Finset.sum_sub_distrib]
    congr 1
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hL : ∀ y, (fun c => comm (Complex.I • R.H) (PL v M a y c))
      = PL v M (fun x c => comm (Complex.I • R.H) (a x c)) y := fun y => by
    funext c; simp only [PL, Finset.sum_apply, Pi.smul_apply, comm_sum, comm_rsmul]
  have hR : ∀ y, (fun c => comm (Complex.I • R.H) (PR v M a y c))
      = PR v M (fun x c => comm (Complex.I • R.H) (a x c)) y := fun y => by
    funext c; simp only [PR, Finset.sum_apply, Pi.smul_apply, comm_sum, comm_rsmul]
  simp only [F, Kd, comm_add, comm_sum, comm_cr, hS, hL, hR, Finset.sum_add_distrib, hP]
  abel

end alg

section sides

lemma side_PL {v : ℕ → ℝ} {M μ : ℕ} (hv : ∀ r, v (r + 1) ≠ 0 → μ + 2 ≤ r + 1)
    {a : ZMod N → Fin 3 → 𝒜} (ha : ∀ x c, R.Supp x μ (a x c)) (y : ZMod N) (c : Fin 3) :
    R.Side (-1) (M + μ + 1) y (PL v M a y c) := by
  intro z hz
  rw [PL, Finset.sum_apply]
  refine Triv.sum fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  by_cases h0 : v (r + 1) = 0
  · rw [h0, zero_smul]; exact triv_zero
  have h1 := hv r h0
  refine Triv.rsmul (ha _ c z fun i hi1 hi2 he => ?_) _
  refine hz (r + 2 - i) (by omega) (by push_cast; omega) ?_
  rw [he]; push_cast; ring

lemma side_PL' {v : ℕ → ℝ} {M μ : ℕ} (hv : ∀ r, v (r + 1) ≠ 0 → μ + 2 ≤ r + 1)
    {a : ZMod N → Fin 3 → 𝒜} (ha : ∀ x c, R.Supp x μ (a x c)) (y : ZMod N) (c : Fin 3) :
    R.Side (-1) (M + μ + 1) y (PL v M a (y + 1) c) := by
  intro z hz
  rw [PL, Finset.sum_apply]
  refine Triv.sum fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  by_cases h0 : v (r + 1) = 0
  · rw [h0, zero_smul]; exact triv_zero
  have h1 := hv r h0
  refine Triv.rsmul (ha _ c z fun i hi1 hi2 he => ?_) _
  refine hz (r + 1 - i) (by omega) (by push_cast; omega) ?_
  rw [he]; push_cast; ring

lemma side_PR {v : ℕ → ℝ} {M μ : ℕ} (hv : ∀ r, v (r + 1) ≠ 0 → μ + 2 ≤ r + 1)
    {a : ZMod N → Fin 3 → 𝒜} (ha : ∀ x c, R.Supp x μ (a x c)) (y : ZMod N) (c : Fin 3) :
    R.Side 1 (M + μ + 1) y (PR v M a y c) := by
  intro z hz
  rw [PR, Finset.sum_apply]
  refine Triv.sum fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  by_cases h0 : v (r + 1) = 0
  · rw [h0, zero_smul]; exact triv_zero
  have h1 := hv r h0
  refine Triv.rsmul (ha _ c z fun i hi1 hi2 he => ?_) _
  refine hz (r + 1 + i) (by omega) (by push_cast; omega) ?_
  rw [he]; push_cast; ring

lemma side_PR' {v : ℕ → ℝ} {M μ : ℕ} (hv : ∀ r, v (r + 1) ≠ 0 → μ + 2 ≤ r + 1)
    {a : ZMod N → Fin 3 → 𝒜} (ha : ∀ x c, R.Supp x μ (a x c)) (y : ZMod N) (c : Fin 3) :
    R.Side 1 (M + μ + 2) y (PR v M a (y + 1) c) := by
  intro z hz
  rw [PR, Finset.sum_apply]
  refine Triv.sum fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  by_cases h0 : v (r + 1) = 0
  · rw [h0, zero_smul]; exact triv_zero
  have h1 := hv r h0
  refine Triv.rsmul (ha _ c z fun i hi1 hi2 he => ?_) _
  refine hz (r + 2 + i) (by omega) (by push_cast; omega) ?_
  rw [he]; push_cast; ring

lemma norm_cr_j_le (u : Fin 3 → 𝒜) (y : ZMod N) {β : ℝ} (h : ∀ c, ‖u c‖ ≤ β) :
    ‖cr u (R.j y)‖ ≤ β := by
  unfold cr
  refine (norm_sub_le _ _).trans ?_
  linarith [R.norm_mul_j y 1 (u 0), R.norm_mul_j y 0 (u 1), h 0, h 1]

/-- `cr u (j y)` as a block at `y+1` -/
def jQL (u : Fin 3 → 𝒜) (y : ZMod N) : Fin 3 → 𝒜 :=
  ![u 0 * R.S y 2, u 1 * R.S y 2, -(u 0 * R.S y 0 + u 1 * R.S y 1)]
/-- `cr u (j y)` as a block at `y` -/
def jQR (u : Fin 3 → 𝒜) (y : ZMod N) : Fin 3 → 𝒜 :=
  ![-(u 0 * R.S (y + 1) 2), -(u 1 * R.S (y + 1) 2), u 0 * R.S (y + 1) 0 + u 1 * R.S (y + 1) 1]

lemma cr_j_L (u : Fin 3 → 𝒜) (y : ZMod N) : cr u (R.j y) = R.blk (R.jQL u y) (y + 1) := by
  have j0 : R.j y 0 = R.S y 1 * R.S (y+1) 2 - R.S y 2 * R.S (y+1) 1 := rfl
  have j1 : R.j y 1 = R.S y 2 * R.S (y+1) 0 - R.S y 0 * R.S (y+1) 2 := rfl
  simp only [cr, blk, jQL, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, j0, j1]
  noncomm_ring

lemma cr_j_R (hN : 3 ≤ N) (u : Fin 3 → 𝒜) (y : ZMod N) :
    cr u (R.j y) = R.blk (R.jQR u y) y := by
  have c := fun a b => R.S_comm y (y + 1) a b (ne_succ hN y)
  have j0 : R.j y 0 = R.S (y+1) 2 * R.S y 1 - R.S (y+1) 1 * R.S y 2 := by
    rw [← c, ← c]; rfl
  have j1 : R.j y 1 = R.S (y+1) 0 * R.S y 2 - R.S (y+1) 2 * R.S y 0 := by
    rw [← c, ← c]; rfl
  simp only [cr, blk, jQR, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, j0, j1]
  noncomm_ring

variable [NeZero N]

lemma norm_sum_L_le {M' : ℕ} (hM : 2 * M' + 2 < N) {u : ZMod N → Fin 3 → 𝒜}
    (hu : ∀ y c, R.Side (-1) M' y (u y c)) {β : ℝ} (hβ : ∀ y c, ‖u y c‖ ≤ β) :
    ‖∑ y, cr (u y) (R.j y)‖ ≤ Real.sqrt N * β := by
  have e : ∑ y, cr (u y) (R.j y) = ∑ y, R.blk (R.jQL (u (y - 1)) (y - 1)) y := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      (fun y => R.blk (R.jQL (u (y - 1)) (y - 1)) y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    exact R.cr_j_L _ _
  rw [e]
  refine R.norm_sum_blk_le (σ := -1) (Or.inr rfl) (M := M' + 1) (by omega) ?_ ?_
  · intro y c
    have hs : ∀ c, R.Side (-1) (M' + 1) y (u (y - 1) c) := fun c z hz => hu (y - 1) c z
      fun i h1 h2 he => hz (i + 1) (by omega) (by push_cast; omega) (by rw [he]; push_cast; ring)
    have hS : ∀ a, R.Side (-1) (M' + 1) y (R.S (y - 1) a) := fun a z hz =>
      R.triv_S (fun h => hz 1 le_rfl (by push_cast; omega) (by rw [h]; push_cast; ring)) a
    fin_cases c
    · exact (hs 0).mul (hS 2)
    · exact (hs 1).mul (hS 2)
    · exact (((hs 0).mul (hS 0)).add ((hs 1).mul (hS 1))).neg
  · intro y
    have := R.cr_j_L (u (y - 1)) (y - 1)
    rw [sub_add_cancel] at this
    rw [← this]
    exact R.norm_cr_j_le _ _ (hβ _)

lemma norm_sum_R_le (hN : 3 ≤ N) {M' : ℕ} (hM1 : 1 ≤ M') (hM : 2 * M' < N)
    {u : ZMod N → Fin 3 → 𝒜}
    (hu : ∀ y c, R.Side 1 M' y (u y c)) {β : ℝ} (hβ : ∀ y c, ‖u y c‖ ≤ β) :
    ‖∑ y, cr (u y) (R.j y)‖ ≤ Real.sqrt N * β := by
  simp only [R.cr_j_R hN]
  refine R.norm_sum_blk_le (σ := 1) (Or.inl rfl) (M := M') hM ?_ ?_
  · intro y c
    have hs := hu y
    have hS : ∀ a, R.Side 1 M' y (R.S (y + 1) a) := fun a z hz =>
      R.triv_S (fun h => hz 1 le_rfl (by omega) (by rw [h]; push_cast; ring)) a
    fin_cases c
    · exact ((hs 0).mul (hS 2)).neg
    · exact ((hs 1).mul (hS 2)).neg
    · exact ((hs 0).mul (hS 0)).add ((hs 1).mul (hS 1))
  · intro y
    rw [← R.cr_j_R hN]
    exact R.norm_cr_j_le _ _ (hβ _)

lemma norm_sum_S_le {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {M' : ℕ} (hM : 2 * M' < N)
    {u : ZMod N → Fin 3 → 𝒜}
    (hu : ∀ y c, R.Side σ M' y (u y c)) {β : ℝ} (hβ : ∀ y c, ‖u y c‖ ≤ β) :
    ‖∑ y, cr (u y) (R.S y)‖ ≤ Real.sqrt N * β := by
  simp only [R.cr_eq_blk]
  refine R.norm_sum_blk_le hσ hM (fun y => R.side_crQ (hu y)) fun y => ?_
  rw [← R.cr_eq_blk]
  unfold cr
  refine (norm_sub_le _ _).trans ?_
  rw [R.norm_mul_S, R.norm_mul_S]
  linarith [hβ y 0, hβ y 1]

end sides

end SpinRing
end Superdiffusion
