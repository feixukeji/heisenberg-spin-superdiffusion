import Superdiffusion.Window
import Superdiffusion.Weight

/-!
# Change of the bilocal operator during one light-cone time (paper: Section 5)
-/

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Superdiffusion

namespace SpinRing
variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

section est
variable [CompleteSpace 𝒜] [NeZero N]

/-- the family `b_x(s)` as a function of `x` and the component -/
noncomputable def bb (s : ℝ) : ZMod N → Fin 3 → 𝒜 := fun x c => R.b x c s
/-- its truncation -/
noncomputable def bbt (μ : ℕ) (s : ℝ) : ZMod N → Fin 3 → 𝒜 := fun x c => R.bt μ x c s

lemma WW_bb (b : ℕ) (x : ZMod N) (c : Fin 3) (s : ℝ) : WW b (R.bb s) x c = R.Wn b x c s := by
  simp only [WW, Wn, bb, Finset.sum_apply, Pi.smul_apply]

lemma norm_P_err {v : ℕ → ℝ} {M : ℕ} (hv0 : ∀ r, 0 ≤ v r)
    (hv1 : ∑ r ∈ Finset.range M, v (r + 1) = 1) {a : ZMod N → Fin 3 → 𝒜} {e : ℝ}
    (ha : ∀ x c, ‖a x c‖ ≤ e) (y : ZMod N) (c : Fin 3) :
    ‖PL v M a y c‖ ≤ e ∧ ‖PR v M a y c‖ ≤ e := by
  have key : ∀ f : ℕ → Fin 3 → 𝒜, (∀ r c, ‖f r c‖ ≤ e) →
      ‖(∑ r ∈ Finset.range M, v (r + 1) • f r) c‖ ≤ e := fun f hf => by
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range M, v (r + 1) * e := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv0 _)]
          exact mul_le_mul_of_nonneg_left (hf r c) (hv0 _)
      _ = e := by rw [← Finset.sum_mul, hv1, one_mul]
  exact ⟨key _ fun r c => ha _ c, key _ fun r c => ha _ c⟩

/-- size of the light-cone error in one integrated current -/
noncomputable def er (μ : ℕ) (s : ℝ) : ℝ := s * (Real.sqrt (R.d / 8) * eta μ s)

lemma er_nonneg {μ : ℕ} {s : ℝ} (hs : 0 ≤ s) : 0 ≤ R.er μ s :=
  mul_nonneg hs (mul_nonneg (Real.sqrt_nonneg _) (eta_nonneg hs))

lemma norm_bb_sub (hN : 3 ≤ N) {μ : ℕ} (hμ : 2 * μ + 4 ≤ N) {s : ℝ} (hs : 0 ≤ s) (x : ZMod N)
    (c : Fin 3) : ‖(R.bb s - R.bbt μ s) x c‖ ≤ R.er μ s := by
  have := R.norm_b_sub_bt hN hμ x c hs
  rwa [← Real.sqrt_sq (norm_nonneg (R.j x c)), R.norm_j_sq (ne_succ hN) x c] at this

/-- boundary term -/
lemma norm_F_bb_le (hN : 3 ≤ N) {b c M μ : ℕ} (hb : 1 ≤ b) (hc : b ≤ c)
    (hM : c + 2 * b ≤ M + 2) (hμc : μ + 1 + b ≤ c) (hMN : 2 * (M + μ + 1) < N)
    (hμ : 2 * μ + 4 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    ‖R.F (wt b c) M (R.bb s)‖
      ≤ 2 * (Real.sqrt N * (Real.sqrt (R.q b s) / (b : ℝ) ^ 2)) + 4 * N * R.er μ s := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have he := R.er_nonneg (μ := μ) hs
  have hv1 := sum_wt hb hc hM
  have hsupp : ∀ r, wt b c (r + 1) ≠ 0 → μ + 2 ≤ r + 1 := fun r hr => by
    have := (wt_ne_zero hr).1; omega
  have hbt : ∀ x c, R.Supp x μ (R.bbt μ s x c) := fun x c => R.supp_bt μ x c s
  have hN1 : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith
  have hW : ∀ x k, ‖WW b (R.bb s) x k‖ = Real.sqrt (R.q b s) := fun x k => by
    rw [R.WW_bb, R.norm_Wn]
  have hsum : ∀ (f : ℕ → ZMod N) (k : Fin 3),
      ‖((1 / (b : ℝ) ^ 3) • ∑ j ∈ Finset.range b, WW b (R.bb s) (f j)) k‖
        ≤ Real.sqrt (R.q b s) / (b : ℝ) ^ 2 := fun f k => by
    rw [Pi.smul_apply, norm_smul, Finset.sum_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : ‖∑ j ∈ Finset.range b, WW b (R.bb s) (f j) k‖ ≤ b * Real.sqrt (R.q b s) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [hW, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact le_rfl
    calc _ ≤ 1 / (b : ℝ) ^ 3 * (b * Real.sqrt (R.q b s)) := by gcongr
      _ = _ := by field_simp
  have one : ∀ (σ : ℤ) (_ : σ = 1 ∨ σ = -1) (P : (ZMod N → Fin 3 → 𝒜) → ZMod N → Fin 3 → 𝒜),
      (∀ a a' y, P (a - a') y = P a y - P a' y) →
      (∀ y k, R.Side σ (M + μ + 1) y (P (R.bbt μ s) y k)) →
      (∀ y k, ‖P (R.bb s) y k‖ ≤ Real.sqrt (R.q b s) / (b : ℝ) ^ 2) →
      (∀ y k, ‖P (R.bb s - R.bbt μ s) y k‖ ≤ R.er μ s) →
      ‖∑ y, cr (P (R.bb s) y) (R.S y)‖
        ≤ Real.sqrt N * (Real.sqrt (R.q b s) / (b : ℝ) ^ 2) + 2 * N * R.er μ s := by
    intro σ hσ P hP hside h1 h2
    have e : ∑ y, cr (P (R.bb s) y) (R.S y)
        = ∑ y, cr (P (R.bbt μ s) y) (R.S y) + ∑ y, cr (P (R.bb s - R.bbt μ s) y) (R.S y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← cr_add_left, hP]; congr 1; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have t1 := R.norm_sum_S_le hσ hMN hside
      (β := Real.sqrt (R.q b s) / (b : ℝ) ^ 2 + R.er μ s) (fun y k => by
        have : P (R.bbt μ s) y k = P (R.bb s) y k - P (R.bb s - R.bbt μ s) y k := by
          rw [hP]; simp
        rw [this]
        exact (norm_sub_le _ _).trans (add_le_add (h1 y k) (h2 y k)))
    have t2 : ‖∑ y, cr (P (R.bb s - R.bbt μ s) y) (R.S y)‖ ≤ N * R.er μ s := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _y : ZMod N, R.er μ s := Finset.sum_le_sum fun y _ => by
            unfold cr
            refine (norm_sub_le _ _).trans ?_
            rw [R.norm_mul_S, R.norm_mul_S]; linarith [h2 y 0, h2 y 1]
        _ = _ := by simp [ZMod.card]
    have t3 : Real.sqrt N * R.er μ s ≤ N * R.er μ s := by gcongr
    linarith
  rw [F]
  refine (norm_add_le _ _).trans ?_
  have tL := one (-1) (Or.inr rfl) (PL (wt b c) M) (PL_sub _ _) (R.side_PL hsupp hbt)
    (fun y k => by rw [PL_wt hc hM]; exact hsum _ k)
    (fun y k => (norm_P_err (wt_nonneg b c) hv1 (R.norm_bb_sub hN hμ hs) y k).1)
  have tR := one 1 (Or.inl rfl) (PR (wt b c) M) (PR_sub _ _) (R.side_PR hsupp hbt)
    (fun y k => by rw [PR_wt hc hM]; exact hsum _ k)
    (fun y k => (norm_P_err (wt_nonneg b c) hv1 (R.norm_bb_sub hN hμ hs) y k).2)
  linarith

/-- volume term -/
lemma norm_Kd_bb_le (hN : 3 ≤ N) {b c M μ : ℕ} (hb : 1 ≤ b) (hc : b ≤ c)
    (hM : c + 2 * b ≤ M + 2) (hμc : μ + 1 + b ≤ c) (hMN : 2 * (M + μ + 2) < N)
    (hμ : 2 * μ + 4 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    ‖R.Kd (wt b c) M (R.bb s)‖
      ≤ 4 * (Real.sqrt N * (Real.sqrt (R.q b s) / (b : ℝ) ^ 3)) + 8 * N * R.er μ s := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have he := R.er_nonneg (μ := μ) hs
  have hv1 := sum_wt hb hc hM
  have hsupp : ∀ r, wt b c (r + 1) ≠ 0 → μ + 2 ≤ r + 1 := fun r hr => by
    have := (wt_ne_zero hr).1; omega
  have hbt : ∀ x c, R.Supp x μ (R.bbt μ s x c) := fun x c => R.supp_bt μ x c s
  have hN1 : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith
  have hW : ∀ x k, ‖WW b (R.bb s) x k‖ = Real.sqrt (R.q b s) := fun x k => by
    rw [R.WW_bb, R.norm_Wn]
  have hdiff : ∀ (x x' : ZMod N) (k : Fin 3),
      ‖((1 / (b : ℝ) ^ 3) • (WW b (R.bb s) x - WW b (R.bb s) x')) k‖
        ≤ 2 * (Real.sqrt (R.q b s) / (b : ℝ) ^ 3) := fun x x' k => by
    rw [Pi.smul_apply, norm_smul, Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : ‖WW b (R.bb s) x k - WW b (R.bb s) x' k‖ ≤ 2 * Real.sqrt (R.q b s) := by
      refine (norm_sub_le _ _).trans ?_
      rw [hW, hW]; linarith
    calc _ ≤ 1 / (b : ℝ) ^ 3 * (2 * Real.sqrt (R.q b s)) := by gcongr
      _ = _ := by field_simp
  have one : ∀ (P : (ZMod N → Fin 3 → 𝒜) → ZMod N → Fin 3 → 𝒜),
      (∀ a a' y, P (a - a') y = P a y - P a' y) →
      (∀ (u : ZMod N → Fin 3 → 𝒜) (β : ℝ), (u = fun y => P (R.bbt μ s) (y + 1) - P (R.bbt μ s) y) →
        (∀ y k, ‖u y k‖ ≤ β) → ‖∑ y, cr (u y) (R.j y)‖ ≤ Real.sqrt N * β) →
      (∀ y k, ‖(P (R.bb s) (y + 1) - P (R.bb s) y) k‖
        ≤ 2 * (Real.sqrt (R.q b s) / (b : ℝ) ^ 3)) →
      (∀ y k, ‖P (R.bb s - R.bbt μ s) y k‖ ≤ R.er μ s) →
      ‖∑ y, cr (P (R.bb s) (y + 1) - P (R.bb s) y) (R.j y)‖
        ≤ Real.sqrt N * (2 * (Real.sqrt (R.q b s) / (b : ℝ) ^ 3)) + 4 * N * R.er μ s := by
    intro P hP hsum h1 h2
    have h2' : ∀ y k, ‖(P (R.bb s - R.bbt μ s) (y + 1) - P (R.bb s - R.bbt μ s) y) k‖
        ≤ 2 * R.er μ s := fun y k => by
      rw [Pi.sub_apply]
      exact (norm_sub_le _ _).trans (by linarith [h2 y k, h2 (y + 1) k])
    have e : ∑ y, cr (P (R.bb s) (y + 1) - P (R.bb s) y) (R.j y)
        = ∑ y, cr (P (R.bbt μ s) (y + 1) - P (R.bbt μ s) y) (R.j y)
          + ∑ y, cr (P (R.bb s - R.bbt μ s) (y + 1) - P (R.bb s - R.bbt μ s) y) (R.j y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← cr_add_left, hP, hP]; congr 1; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have t1 := hsum _ (2 * (Real.sqrt (R.q b s) / (b : ℝ) ^ 3) + 2 * R.er μ s) rfl (fun y k => by
        have : (P (R.bbt μ s) (y + 1) - P (R.bbt μ s) y) k
            = (P (R.bb s) (y + 1) - P (R.bb s) y) k
              - (P (R.bb s - R.bbt μ s) (y + 1) - P (R.bb s - R.bbt μ s) y) k := by
          rw [hP, hP]; simp only [Pi.sub_apply]; abel
        rw [this]
        exact (norm_sub_le _ _).trans (add_le_add (h1 y k) (h2' y k)))
    have t2 : ‖∑ y, cr (P (R.bb s - R.bbt μ s) (y + 1) - P (R.bb s - R.bbt μ s) y) (R.j y)‖
        ≤ N * (2 * R.er μ s) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _y : ZMod N, 2 * R.er μ s := Finset.sum_le_sum fun y _ =>
            R.norm_cr_j_le _ _ (h2' y)
        _ = _ := by simp [ZMod.card]
    have t3 : Real.sqrt N * R.er μ s ≤ N * R.er μ s := by gcongr
    linarith
  rw [Kd]
  refine (norm_add_le _ _).trans ?_
  have tL := one (PL (wt b c) M) (PL_sub _ _)
    (fun u β hu hβ => R.norm_sum_L_le (M' := M + μ + 1) (by omega) (fun y k => by
      rw [hu]; exact (R.side_PL' hsupp hbt y k).sub (R.side_PL hsupp hbt y k)) hβ)
    (fun y k => by rw [PL_diff hc hM]; exact hdiff _ _ k)
    (fun y k => (norm_P_err (wt_nonneg b c) hv1 (R.norm_bb_sub hN hμ hs) y k).1)
  have tR := one (PR (wt b c) M) (PR_sub _ _)
    (fun u β hu hβ => R.norm_sum_R_le hN (M' := M + μ + 2) (by omega) (by omega) (fun y k => by
      rw [hu]; exact (R.side_PR' hsupp hbt y k).sub ((R.side_PR hsupp hbt y k).mono (by omega))) hβ)
    (fun y k => by rw [PR_diff hc hM]; exact hdiff _ _ k)
    (fun y k => (norm_P_err (wt_nonneg b c) hv1 (R.norm_bb_sub hN hμ hs) y k).2)
  linarith

lemma hasDerivAt_F_bb (v : ℕ → ℝ) (M : ℕ) (s : ℝ) :
    HasDerivAt (fun u => R.F v M (R.bb u))
      (R.F v M (fun x c => evol (R.G Finset.univ) s (R.j x c))) s := by
  have hcr : ∀ (x y : ZMod N), HasDerivAt (fun u => cr (R.bb u x) (R.S y))
      (cr (fun c => evol (R.G Finset.univ) s (R.j x c)) (R.S y)) s := fun x y =>
    ((hasDerivAt_intEvol _ (R.j x 0) s).mul_const _).sub
      ((hasDerivAt_intEvol _ (R.j x 1) s).mul_const _)
  simp only [F_eq_sum]
  refine HasDerivAt.fun_sum fun y _ => HasDerivAt.fun_sum fun r _ => ?_
  exact ((hcr _ y).const_smul (v (r + 1))).add ((hcr _ y).const_smul (v (r + 1)))

/-- **Change of `𝒴` during a light-cone time** (paper: Proposition 5.1), before inserting
the bound for the window variance. -/
theorem norm_Y_sub_le (hN : 3 ≤ N) {w : ℕ → ℝ} {b c M μ : ℕ} (hb : 1 ≤ b) (hc : b ≤ c)
    (hM : c + 2 * b ≤ M + 2) (hμc : μ + 1 + b ≤ c) (hMN : 2 * (M + μ + 2) < N)
    (hμ : 2 * μ + 4 ≤ N) (hw : w (M + 1) = 0) (hwv : ∀ r, w r - w (r + 1) = wt b c r)
    {s0 Q : ℝ} (hs0 : 0 ≤ s0) (hQ : ∀ u, 0 ≤ u → u ≤ s0 → R.q b u ≤ Q) :
    ‖evol (Complex.I • R.H) s0 (R.Y w M) - R.Y w M‖
      ≤ 2 * (Real.sqrt N * (Real.sqrt Q / (b : ℝ) ^ 2)) + 4 * N * R.er μ s0
        + s0 * (4 * (Real.sqrt N * (Real.sqrt Q / (b : ℝ) ^ 3)) + 8 * N * R.er μ s0) := by
  set K := Complex.I • R.H with hK
  have hKG : R.G Finset.univ = -K := R.G_eq_neg _
  have hsk : R.Skew K := R.ip_comm_HB (ne_succ hN) Finset.univ
  have hv : (fun r => w r - w (r + 1)) = wt b c := funext hwv
  set f : ℝ → 𝒜 := fun u => evol K u (R.Y w M - R.F (wt b c) M (R.bb u)) with hf
  have hd : ∀ u, HasDerivAt f (-(evol K u (R.Kd (wt b c) M (R.bb u)))) u := fun u => by
    have h1 := (R.hasDerivAt_F_bb (wt b c) M u).const_sub (R.Y w M)
    have h2 := hasDerivAt_evol_comp K h1
    convert h2 using 1
    rw [← map_neg, ← map_add]
    congr 1
    have e1 : comm K (R.Y w M) = R.F (wt b c) M R.j := by
      rw [hK, R.comm_H_Y w M (by omega) hw, hv]
    have e2 : (fun x k => comm K (R.bb u x k))
        = R.j - fun x k => evol (R.G Finset.univ) u (R.j x k) := by
      funext x k
      have := comm_intEvol (R.G Finset.univ) (R.j x k) u
      rw [hKG, comm_neg_left] at this
      simp only [Pi.sub_apply, bb, SpinRing.b, hKG]
      rw [← neg_inj, this]; abel
    rw [comm_sub, e1, hK, R.comm_F hN, ← hK, e2, R.F_sub]
    abel
  have hbound : ∀ u, 0 ≤ u → u ≤ s0 → ‖R.Kd (wt b c) M (R.bb u)‖
      ≤ 4 * (Real.sqrt N * (Real.sqrt Q / (b : ℝ) ^ 3)) + 8 * N * R.er μ s0 := by
    intro u hu0 hu1
    refine (R.norm_Kd_bb_le hN hb hc hM hμc hMN hμ hu0).trans ?_
    have h1 := Real.sqrt_le_sqrt (hQ u hu0 hu1)
    have h2 : R.er μ u ≤ R.er μ s0 := by
      unfold er
      have := eta_mono (μ := μ) hu0 hu1
      have := eta_nonneg (μ := μ) hu0
      gcongr
    gcongr
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s0) (f := f)
    (fun u _ => (hd u).hasDerivWithinAt)
    (fun u hu => by rw [norm_neg, hsk.norm_evol]; exact hbound u hu.1 hu.2.le) s0
    (Set.right_mem_Icc.2 hs0)
  have hf0 : f 0 = R.Y w M := by
    simp only [hf, evol_zero]
    have : R.bb 0 = 0 := by funext x k; exact R.b_zero x k
    rw [this]
    simp [F, PL, PR, cr]
  have hFs := R.norm_F_bb_le hN hb hc hM hμc (by omega) hμ hs0
  have hFs' : 2 * (Real.sqrt N * (Real.sqrt (R.q b s0) / (b : ℝ) ^ 2))
      ≤ 2 * (Real.sqrt N * (Real.sqrt Q / (b : ℝ) ^ 2)) := by
    have := Real.sqrt_le_sqrt (hQ s0 hs0 le_rfl); gcongr
  have e : evol K s0 (R.Y w M) - R.Y w M
      = (f s0 - f 0) + evol K s0 (R.F (wt b c) M (R.bb s0)) := by
    rw [hf0]; simp only [hf, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [hsk.norm_evol, sub_zero] at *
  linarith

end est
end SpinRing
end Superdiffusion
