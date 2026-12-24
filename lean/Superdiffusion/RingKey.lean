import Superdiffusion.ShortTime
import Superdiffusion.Delta

/-!
# The key inequality on the ring, with explicit errors (paper: Theorem 6.1)
-/

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Superdiffusion

/-- the cut-off `w(r) = ∑_{ρ ≥ r} v(ρ)` -/
noncomputable def wS (b c M : ℕ) (r : ℕ) : ℝ := ∑ ρ ∈ Finset.Ico r (M + 1), wt b c ρ

lemma wS_end (b c M : ℕ) : wS b c M (M + 1) = 0 := by simp [wS]

lemma wS_diff {b c M : ℕ} (hM : c + 2 * b ≤ M + 2) (r : ℕ) :
    wS b c M r - wS b c M (r + 1) = wt b c r := by
  unfold wS
  rcases Nat.lt_or_ge r (M + 1) with h | h
  · rw [Finset.sum_eq_sum_Ico_succ_bot h]; ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
    by_contra hne
    have := (wt_ne_zero (b := b) (c := c) (ρ := r) (fun h0 => hne (by rw [h0]; simp))).2
    omega

lemma wS_one {b c M : ℕ} (hb : 1 ≤ b) (hc : b ≤ c) (hM : c + 2 * b ≤ M + 2) :
    wS b c M 1 = 1 := by
  rw [← sum_wt hb hc hM, wS, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

lemma wS_nonneg (b c M r : ℕ) : 0 ≤ wS b c M r := Finset.sum_nonneg fun _ _ => wt_nonneg _ _ _

lemma wS_le_one {b c M : ℕ} (hb : 1 ≤ b) (hc : b ≤ c) (hM : c + 2 * b ≤ M + 2) (r : ℕ) :
    wS b c M (r + 1) ≤ 1 := by
  rw [← wS_one hb hc hM]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (by omega))
    fun _ _ _ => wt_nonneg _ _ _

namespace SpinRing
variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)
variable [CompleteSpace 𝒜] [NeZero N]

omit [CompleteSpace 𝒜] in
lemma norm_Y_sq_le {b c M : ℕ} (hb : 1 ≤ b) (hc : b ≤ c) (hM : c + 2 * b ≤ M + 2)
    (hMN : 2 * M < N) : ‖R.Y (wS b c M) M‖ ^ 2 ≤ N * R.d * (M / 8) := by
  have hd := R.d_nonneg
  rw [← R.ip_self, R.ip_Y_Y _ _ hMN]
  have : ∑ r ∈ Finset.range M, wS b c M (r + 1) * wS b c M (r + 1) ≤ M := by
    calc _ ≤ ∑ _r ∈ Finset.range M, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
          have h1 := wS_nonneg b c M (r + 1); have h2 := wS_le_one hb hc hM r
          nlinarith
      _ = M := by simp
  calc _ ≤ N * R.d / 8 * M := by gcongr
    _ = _ := by ring

lemma norm_sum_b_sq (hd : 0 < R.d) (s : ℝ) :
    ‖∑ x : ZMod N, R.b x 2 s‖ ^ 2 = N * R.d * R.E s := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [E]; field_simp

lemma E_nonneg (s : ℝ) : 0 ≤ R.E s := by
  have := R.d_nonneg; unfold E; positivity

/-- geometric conditions on the parameters -/
structure Params (N ℓ b M μ : ℕ) : Prop where
  hb : 1 ≤ b
  hM : ℓ + 3 * b = M + 2
  hbℓ : 3 * b ≤ ℓ
  hμ : 2 * μ + 2 ≤ ℓ
  hN : 6 * ℓ + 4 ≤ N

/-- **Theorem 6.1(i), explicit form.** -/
theorem key_one (hd : 0 < R.d) {ℓ b M μ : ℕ} (P : Params N ℓ b M μ) {s : ℝ} (hs : 0 ≤ s) :
    s * (1 / 8 - s * (N * eta μ s / 4)) ≤ Real.sqrt (ℓ / 4) * Real.sqrt (R.E s) := by
  obtain ⟨hb, hM, hbℓ, hμ, hN⟩ := P
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hc : b ≤ ℓ + b := by omega
  have hM' : ℓ + b + 2 * b ≤ M + 2 := by omega
  have h1 := R.ip_Y_intJ (w := wS b (ℓ + b) M) (M := M) (μ := μ) (by omega) (by omega) (by omega)
    (by omega) (by omega) (wS_end _ _ _) (wS_one hb hc hM') (fun r hr => by
      rw [wS_diff hM'] at hr
      have := (wt_ne_zero hr).1; omega) hs
  have hsum : ∑ r ∈ Finset.range M, |wS b (ℓ + b) M (r + 1) - wS b (ℓ + b) M (r + 2)| = 1 := by
    rw [← sum_wt hb hc hM']
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [wS_diff hM', abs_of_nonneg (wt_nonneg _ _ _)]
  rw [hsum] at h1
  have h2 := h1.trans (R.ip_le _ _)
  have h3 : ‖R.Y (wS b (ℓ + b) M) M‖ ≤ Real.sqrt (N * R.d) * Real.sqrt (ℓ / 4) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ((R.norm_Y_sq_le hb hc hM' (by omega)).trans ?_)
    have : (M : ℝ) ≤ 2 * ℓ := by exact_mod_cast (by omega : M ≤ 2 * ℓ)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : ‖∑ x : ZMod N, R.b x 2 s‖ = Real.sqrt (N * R.d) * Real.sqrt (R.E s) := by
    rw [← Real.sqrt_mul (by positivity), ← R.norm_sum_b_sq hd, Real.sqrt_sq (norm_nonneg _)]
  rw [h4] at h2
  have h5 : N * R.d * (s * (1 / 8 - s * (N * eta μ s / 4)))
      ≤ N * R.d * (Real.sqrt (ℓ / 4) * Real.sqrt (R.E s)) := by
    calc _ = s * (N * R.d / 8 - s * (N ^ 2 * 1 * (R.d / 4) * eta μ s)) := by ring
      _ ≤ _ := h2
      _ ≤ Real.sqrt (N * R.d) * Real.sqrt (ℓ / 4) * (Real.sqrt (N * R.d) * Real.sqrt (R.E s)) := by
          gcongr
      _ = (Real.sqrt (N * R.d) * Real.sqrt (N * R.d))
          * (Real.sqrt (ℓ / 4) * Real.sqrt (R.E s)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by positivity)]
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- the bound on `‖𝒴(s₀) - 𝒴‖ / √(N d)` -/
noncomputable def DD (N b μ : ℕ) (s0 V : ℝ) : ℝ :=
  2 * Real.sqrt (V / b) + 2 * N * (s0 * eta μ s0)
    + s0 * (4 * (Real.sqrt (V / b) / b) + 4 * N * (s0 * eta μ s0))

/-- **Theorem 6.1(ii), explicit form.** -/
theorem key_two (hd : 0 < R.d) {ℓ b M μ : ℕ} (P : Params N ℓ b M μ) {s0 T V Em : ℝ}
    (hs0 : 0 < s0) (hT : 0 ≤ T) (hV : ∀ u, 0 ≤ u → u ≤ s0 → R.vv b u ≤ V)
    (hE : ∀ u, 0 ≤ u → u ≤ T → R.E u ≤ Em) :
    T * (1 / 8 - s0 * (N * eta μ s0 / 4) - DD N b μ s0 V * Real.sqrt Em / s0)
      ≤ Real.sqrt (ℓ / 4) * Real.sqrt (R.E T) := by
  obtain ⟨hb, hM, hbℓ, hμ, hN⟩ := P
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hN3 : 3 ≤ N := by omega
  have hc : b ≤ ℓ + b := by omega
  have hM' : ℓ + b + 2 * b ≤ M + 2 := by omega
  have hNd : 0 < N * R.d := by positivity
  set w := wS b (ℓ + b) M with hw
  set K := Complex.I • R.H with hK
  have hKG : R.G Finset.univ = -K := R.G_eq_neg _
  have hsk : R.Skew K := R.ip_comm_HB (ne_succ hN3) Finset.univ
  set 𝒴 := R.Y w M with h𝒴
  set g := (1 / s0) • intEvol K 𝒴 s0 with hg
  have hη := eta_nonneg (μ := μ) hs0.le
  have hV0 : 0 ≤ V := (R.vv_nonneg b 0).trans (hV 0 le_rfl hs0.le)
  -- the value at time zero
  have hsum : ∑ r ∈ Finset.range M, |w (r + 1) - w (r + 2)| = 1 := by
    rw [← sum_wt hb hc hM']
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [wS_diff hM', abs_of_nonneg (wt_nonneg _ _ _)]
  have hψ0 : N * R.d * (1 / 8 - s0 * (N * eta μ s0 / 4)) ≤ R.ip g R.J := by
    have e1 : R.ip g R.J = 1 / s0 * ∫ u in (0:ℝ)..s0, R.ip 𝒴 (evol (R.G Finset.univ) u R.J) := by
      rw [hg, R.ip_comm, map_smul, smul_eq_mul, intEvol,
        ← (R.ip R.J).intervalIntegral_comp_comm (intEvol_intervalIntegrable _ _ 0 s0)]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [R.ip_comm, hsk.ip_evol_left, hKG, evol_neg_gen]
    have hcont : Continuous fun u => R.ip 𝒴 (evol (R.G Finset.univ) u R.J) :=
      (R.ip 𝒴).continuous.comp (continuous_evol _ _)
    have := intervalIntegral.integral_mono_on (a := 0) (b := s0) (μ := volume)
      (f := fun _ => N * R.d * (1 / 8 - s0 * (N * eta μ s0 / 4))) hs0.le (by simp)
      (hcont.intervalIntegrable _ _)
      (fun u hu => by
        have h1 := R.short_time_overlap hN3 (w := w) (M := M) (μ := μ) (by omega) (by omega) (by omega)
          (by omega) (wS_end _ _ _) (fun r hr => by
            rw [hw, wS_diff hM'] at hr
            have := (wt_ne_zero hr).1; omega) hu.1 hu.2
        have h2 := (abs_le.1 h1).1
        rw [show w 1 = 1 from wS_one hb hc hM', mul_one, hsum] at h2
        have h3 : 0 ≤ (N : ℝ) ^ 2 * 1 * (R.d / 4) * eta μ s0 := by positivity
        have h4 := mul_le_mul_of_nonneg_right hu.2 h3
        nlinarith)
    rw [e1]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    rw [one_div_mul_eq_div, le_div_iff₀ hs0]
    linarith
  -- the current integrated forwards in time
  have hA : ∀ s, 0 ≤ s → s ≤ T → ‖intEvol K R.J s‖ ≤ Real.sqrt (N * R.d) * Real.sqrt Em := by
    intro s h0 h1
    rw [intEvol_neg, hsk.norm_evol, ← hKG, ← R.sum_b_eq, ← Real.sqrt_mul hNd.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [R.norm_sum_b_sq hd]
    exact mul_le_mul_of_nonneg_left (hE s h0 h1) hNd.le
  have hAT : ‖intEvol K R.J T‖ = Real.sqrt (N * R.d) * Real.sqrt (R.E T) := by
    rw [intEvol_neg, hsk.norm_evol, ← hKG, ← R.sum_b_eq, ← Real.sqrt_mul hNd.le,
      ← R.norm_sum_b_sq hd, Real.sqrt_sq (norm_nonneg _)]
  -- the change of `𝒴`
  have hΔ : ‖evol K s0 𝒴 - 𝒴‖ ≤ Real.sqrt (N * R.d) * DD N b μ s0 V := by
    have h := R.norm_Y_sub_le hN3 (w := w) (b := b) (c := ℓ + b) (M := M) (μ := μ) hb hc hM'
      (by omega) (by omega) (by omega) (wS_end _ _ _) (wS_diff hM') (s0 := s0)
      (Q := V * (R.d * (b : ℝ) ^ 3)) hs0.le (fun u h0 h1 => by
        have := hV u h0 h1
        rwa [vv, div_le_iff₀ (by positivity)] at this)
    have hsd := Real.sqrt_nonneg R.d
    have hQ : Real.sqrt (V * (R.d * (b : ℝ) ^ 3)) = Real.sqrt R.d * Real.sqrt (V / b) * (b : ℝ) ^ 2 := by
      have e : V * (R.d * (b : ℝ) ^ 3) = R.d * (V / b) * ((b : ℝ) ^ 2) ^ 2 := by field_simp
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul hd.le, Real.sqrt_sq (by positivity)]
    have hNs : Real.sqrt (N * R.d) = Real.sqrt N * Real.sqrt R.d := Real.sqrt_mul hN0.le _
    have hN1 : 1 ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
    have h8 : Real.sqrt (R.d / 8) ≤ Real.sqrt R.d / 2 := by
      rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hd.le]; linarith
    have her : R.er μ s0 ≤ Real.sqrt R.d / 2 * (s0 * eta μ s0) := by
      unfold er
      calc _ ≤ s0 * (Real.sqrt R.d / 2 * eta μ s0) := by gcongr
        _ = _ := by ring
    have herN : 4 * N * R.er μ s0 ≤ Real.sqrt (N * R.d) * (2 * N * (s0 * eta μ s0)) := by
      rw [hNs]
      calc 4 * N * R.er μ s0 ≤ 4 * N * (Real.sqrt R.d / 2 * (s0 * eta μ s0)) := by gcongr
        _ = 1 * (Real.sqrt R.d * (2 * N * (s0 * eta μ s0))) := by ring
        _ ≤ Real.sqrt N * (Real.sqrt R.d * (2 * N * (s0 * eta μ s0))) := by gcongr
        _ = _ := by ring
    have t1 : 2 * (Real.sqrt N * (Real.sqrt (V * (R.d * (b : ℝ) ^ 3)) / (b : ℝ) ^ 2))
        = Real.sqrt (N * R.d) * (2 * Real.sqrt (V / b)) := by rw [hQ, hNs]; field_simp
    have t2 : 4 * (Real.sqrt N * (Real.sqrt (V * (R.d * (b : ℝ) ^ 3)) / (b : ℝ) ^ 3))
        = Real.sqrt (N * R.d) * (4 * (Real.sqrt (V / b) / b)) := by rw [hQ, hNs]; field_simp
    rw [t1, t2] at h
    refine h.trans ?_
    rw [DD]
    have t3 : s0 * (Real.sqrt (N * R.d) * (4 * (Real.sqrt (V / b) / b)) + 8 * N * R.er μ s0)
        ≤ s0 * (Real.sqrt (N * R.d) * (4 * (Real.sqrt (V / b) / b))
          + Real.sqrt (N * R.d) * (4 * N * (s0 * eta μ s0))) := by
      have : 8 * N * R.er μ s0 ≤ Real.sqrt (N * R.d) * (4 * N * (s0 * eta μ s0)) := by
        have := herN; nlinarith
      gcongr
    calc _ ≤ Real.sqrt (N * R.d) * (2 * Real.sqrt (V / b))
          + Real.sqrt (N * R.d) * (2 * N * (s0 * eta μ s0))
          + s0 * (Real.sqrt (N * R.d) * (4 * (Real.sqrt (V / b) / b))
            + Real.sqrt (N * R.d) * (4 * N * (s0 * eta μ s0))) := by linarith
      _ = _ := by ring
  -- lower bound on the overlap at all times
  set X := 1 / 8 - s0 * (N * eta μ s0 / 4) - DD N b μ s0 V * Real.sqrt Em / s0 with hX
  have hψ : ∀ u, 0 ≤ u → u ≤ T → N * R.d * X ≤ R.ip g (evol K u R.J) := by
    intro u h0 h1
    have e1 : evol K u R.J = R.J + comm K (intEvol K R.J u) := by rw [comm_intEvol]; abel
    have e2 : R.ip g (comm K (intEvol K R.J u))
        = -(1 / s0 * R.ip (evol K s0 𝒴 - 𝒴) (intEvol K R.J u)) := by
      have := hsk g (intEvol K R.J u)
      rw [hg, comm_rsmul, comm_intEvol, map_smul, smul_apply, smul_eq_mul,
        ← hg] at this
      linarith
    have h2 : R.ip (evol K s0 𝒴 - 𝒴) (intEvol K R.J u)
        ≤ N * R.d * (DD N b μ s0 V * Real.sqrt Em) := by
      refine (R.ip_le _ _).trans ?_
      calc _ ≤ (Real.sqrt (N * R.d) * DD N b μ s0 V) * (Real.sqrt (N * R.d) * Real.sqrt Em) :=
            mul_le_mul hΔ (hA u h0 h1) (norm_nonneg _) ((norm_nonneg _).trans hΔ)
        _ = (Real.sqrt (N * R.d) * Real.sqrt (N * R.d)) * (DD N b μ s0 V * Real.sqrt Em) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hNd.le]
    rw [e1, map_add, e2]
    have h3 : 1 / s0 * R.ip (evol K s0 𝒴 - 𝒴) (intEvol K R.J u)
        ≤ 1 / s0 * (N * R.d * (DD N b μ s0 V * Real.sqrt Em)) := by gcongr
    have h4 : N * R.d * X = N * R.d * (1 / 8 - s0 * (N * eta μ s0 / 4))
        - 1 / s0 * (N * R.d * (DD N b μ s0 V * Real.sqrt Em)) := by rw [hX]; field_simp
    linarith
  have hint : T * (N * R.d * X) ≤ R.ip g (intEvol K R.J T) := by
    rw [intEvol, ← (R.ip g).intervalIntegral_comp_comm (intEvol_intervalIntegrable _ _ 0 T)]
    have hcont : Continuous fun u => R.ip g (evol K u R.J) :=
      (R.ip g).continuous.comp (continuous_evol _ _)
    have := intervalIntegral.integral_mono_on (a := 0) (b := T) (μ := volume)
      (f := fun _ => N * R.d * X) hT (by simp) (hcont.intervalIntegrable _ _)
      (fun u hu => hψ u hu.1 hu.2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    exact this
  have hgn : ‖g‖ ≤ Real.sqrt (N * R.d) * Real.sqrt (ℓ / 4) := by
    have h1 : ‖g‖ ≤ ‖𝒴‖ := by
      rw [hg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := norm_intEvol_le (K := K) (A := 𝒴) (fun u => hsk.norm_evol u _) hs0.le
      calc _ ≤ 1 / s0 * (s0 * ‖𝒴‖) := by gcongr
        _ = _ := by field_simp
    refine h1.trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ((R.norm_Y_sq_le hb hc hM' (by omega)).trans ?_)
    have : (M : ℝ) ≤ 2 * ℓ := by exact_mod_cast (by omega : M ≤ 2 * ℓ)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfin : N * R.d * (T * X) ≤ N * R.d * (Real.sqrt (ℓ / 4) * Real.sqrt (R.E T)) := by
    calc _ = T * (N * R.d * X) := by ring
      _ ≤ ‖g‖ * ‖intEvol K R.J T‖ := hint.trans (R.ip_le _ _)
      _ ≤ (Real.sqrt (N * R.d) * Real.sqrt (ℓ / 4)) * (Real.sqrt (N * R.d) * Real.sqrt (R.E T)) := by
          rw [hAT]; gcongr
      _ = (Real.sqrt (N * R.d) * Real.sqrt (N * R.d))
          * (Real.sqrt (ℓ / 4) * Real.sqrt (R.E T)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hNd.le]
  exact le_of_mul_le_mul_left hfin hNd

end SpinRing
end Superdiffusion
