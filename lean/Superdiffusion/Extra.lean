import Superdiffusion.Main
import Superdiffusion.ChainFacts

/-!
# Supplements to the statements of `Main`

* the maxima `E*`, `D*` are attained (so `sSup` in their definition is a genuine maximum);
* the special cases of Corollary 13.2 (b) and (c);
* the reduction of a general coupling `J ≠ 0` to `J = 1`.
-/

open Filter MeasureTheory Topology intervalIntegral
open scoped Matrix.Norms.Frobenius

namespace Superdiffusion

/-- `E*(T)` is a maximum -/
theorem Estar_isGreatest {T : ℝ} (hT : 0 ≤ T) :
    IsGreatest (tD Dinf '' Set.Icc 0 T) (Estar Dinf T) := by
  obtain ⟨t, h0, h1, h2⟩ := adm_Dinf.exists_max hT
  refine ⟨⟨t, ⟨h0, h1⟩, h2⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact adm_Dinf.le_Estar hu.1 hu.2

/-- `D*(T)` is a maximum -/
theorem Dstar_isGreatest {T : ℝ} (hT : 0 < T) :
    IsGreatest (Dinf '' Set.Ioc 0 T) (Dstar Dinf T) := by
  have h := adm_Dinf
  refine ⟨?_, ?_⟩
  swap
  · rintro _ ⟨u, hu, rfl⟩
    exact h.le_Dstar hu.1 hu.2
  rcases eq_or_lt_of_le (h.Dstar_nonneg hT) with h0 | h0
  · refine ⟨T, ⟨hT, le_rfl⟩, le_antisymm (h.le_Dstar hT le_rfl) ?_⟩
    rw [← h0]; exact h.nonneg T hT.le
  · have ha : 0 < min T (4 * Dstar Dinf T) := lt_min hT (by linarith)
    have haT : min T (4 * Dstar Dinf T) ≤ T := min_le_left _ _
    have ha4 : min T (4 * Dstar Dinf T) ≤ 4 * Dstar Dinf T := min_le_right _ _
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 haT) (h.contOn ha)
    have ht0 : 0 < t := ha.trans_le ht.1
    refine ⟨t, ⟨ht0, ht.2⟩, le_antisymm (h.le_Dstar ht0 ht.2) ?_⟩
    have h3 : Dstar Dinf T ≤ max (Dinf t) (Dstar Dinf T / 2) := by
      refine csSup_le ⟨_, T, ⟨hT, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      by_cases hua : min T (4 * Dstar Dinf T) ≤ u
      · exact le_max_of_le_left (hmax ⟨hua, hu.2⟩)
      · rw [not_le] at hua
        exact le_max_of_le_right ((h.D_le hu.1).trans (by linarith))
    rcases le_max_iff.1 h3 with h4 | h4
    · exact h4
    · linarith

/-- if `C ≥ 0` then `D` is nondecreasing -/
lemma Dinf_mono_of_nonneg (hC : ∀ s, 0 ≤ CC s) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Dinf s ≤ Dinf t := by
  have ht : 0 < t := hs.trans_le hst
  have hg : Continuous fun u => u * CC u := continuous_id.mul CC_continuous
  have i1 : ∀ a b, IntervalIntegrable CC volume a b := fun a b =>
    CC_continuous.intervalIntegrable a b
  have i2 : ∀ a b, IntervalIntegrable (fun u => u * CC u) volume a b := fun a b =>
    hg.intervalIntegrable a b
  have a1 := integral_add_adjacent_intervals (i1 0 s) (i1 s t)
  have a2 := integral_add_adjacent_intervals (i2 0 s) (i2 s t)
  have a3 : ∫ u in s..t, u * CC u ≤ t * ∫ u in s..t, CC u := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on hst (i2 s t) ((i1 s t).const_mul t) fun u hu =>
      mul_le_mul_of_nonneg_right hu.2 (hC u)
  have a4 : 0 ≤ ∫ u in (0:ℝ)..s, u * CC u :=
    integral_nonneg hs.le fun u hu => mul_nonneg hu.1 (hC u)
  have e1 := tD_eq hs.le
  have e2 := tD_eq ht.le
  unfold tD dbl at e1 e2
  rw [← a1, ← a2] at e2
  generalize (∫ u in (0:ℝ)..s, CC u) = P at *
  generalize (∫ u in (0:ℝ)..s, u * CC u) = Q at *
  generalize (∫ u in s..t, CC u) = P' at *
  generalize (∫ u in s..t, u * CC u) = Q' at *
  have h1 : Dinf s = 2 * (P - Q / s) := by
    have : s * Dinf s = s * (2 * (P - Q / s)) := by rw [e1]; field_simp
    exact mul_left_cancel₀ hs.ne' this
  have h2 : Dinf t = 2 * (P + P' - (Q / t + Q' / t)) := by
    have : t * Dinf t = t * (2 * (P + P' - (Q / t + Q' / t))) := by rw [e2]; field_simp
    exact mul_left_cancel₀ ht.ne' this
  have h3 : Q' / t ≤ P' := by rw [div_le_iff₀ ht]; linarith
  have h4 : Q / t ≤ Q / s := div_le_div_of_nonneg_left a4 hs hst
  rw [h1, h2]; linarith

/-- if `∫_0^t C ≥ 0` for `t ≥ t1` then `E` is nondecreasing on `[t1, ∞)` -/
lemma E_mono_of_integral_nonneg {t1 : ℝ} (h0 : 0 ≤ t1)
    (hC : ∀ t, t1 ≤ t → 0 ≤ ∫ s in (0:ℝ)..t, CC s) {s t : ℝ} (hs : t1 ≤ s) (hst : s ≤ t) :
    tD Dinf s ≤ tD Dinf t := by
  rw [tD_eq (h0.trans hs), tD_eq (h0.trans (hs.trans hst))]
  have hm : MonotoneOn (dbl CC) (Set.Ici t1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t1)
      (fun x _ => (hasDerivAt_dbl CC_continuous x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_dbl CC_continuous x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hasDerivAt_dbl CC_continuous x).deriv]
    exact hC x hx.le
  have := hm hs (hs.trans hst) hst
  linarith

/-- the special cases of **Corollary 13.2** (b), (c); both assume a property of `C` that is
not proved for the chain -/
theorem corollary_13_2_special {δ : ℝ} (hδ : 0 < δ) :
    ((∀ s, 0 ≤ CC s) → ∃ T0 : ℝ, ∀ T, T0 ≤ T → T ^ (1 / 4 - δ) ≤ Dinf T) ∧
    ((∃ t1 : ℝ, ∀ t, t1 ≤ t → 0 ≤ ∫ s in (0:ℝ)..t, CC s) →
      ∃ T0 : ℝ, ∀ T, T0 ≤ T → T ^ (1 / 5 - δ) ≤ Dinf T) := by
  constructor
  · intro hC
    refine (corollary_13_2 hδ).2.1 1 0 fun t _ s hs hst => ?_
    rw [one_mul]; exact Dinf_mono_of_nonneg hC hs hst
  · rintro ⟨t1, hC⟩
    obtain ⟨t2, ht2⟩ := eventually_atTop.1 adm_Dinf.key1
    set t0 := max 1 (max t1 t2) with ht0
    have h1 : 1 ≤ t0 := le_max_left _ _
    have h2 : t1 ≤ t0 := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : t2 ≤ t0 := (le_max_right _ _).trans (le_max_right _ _)
    have hE0 : 0 < tD Dinf t0 := lt_of_lt_of_le (by positivity) (ht2 t0 h3)
    refine (corollary_13_2 hδ).2.2 (max 1 (Estar Dinf t0 / tD Dinf t0)) t0 fun t ht s hs hst => ?_
    change tD Dinf s ≤ max 1 (Estar Dinf t0 / tD Dinf t0) * tD Dinf t
    have hmono : ∀ {u v : ℝ}, t0 ≤ u → u ≤ v → tD Dinf u ≤ tD Dinf v := fun hu huv =>
      E_mono_of_integral_nonneg (by linarith : 0 ≤ t0) (fun t h => hC t (h2.trans h)) hu huv
    have hEt : tD Dinf t0 ≤ tD Dinf t := hmono le_rfl ht
    have hEt0 : 0 < tD Dinf t := hE0.trans_le hEt
    by_cases hs0 : t0 ≤ s
    · calc tD Dinf s ≤ 1 * tD Dinf t := by rw [one_mul]; exact hmono hs0 hst
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · rw [not_le] at hs0
      calc tD Dinf s ≤ Estar Dinf t0 := adm_Dinf.le_Estar hs.le hs0.le
        _ = Estar Dinf t0 / tD Dinf t0 * tD Dinf t0 := by field_simp
        _ ≤ _ := by
          have := adm_Dinf.Estar_nonneg (T := t0) (by linarith)
          gcongr
          exact le_max_right _ _

/-! ### General coupling `J` -/

/-- the correlation of the open chain with `H = J ∑ S_x · S_{x+1}` and
`j_x = J (S¹_x S²_{x+1} - S²_x S¹_{x+1})` -/
noncomputable def corrkJ (J : ℝ) (k : ℕ) (x : ℤ) (s : ℝ) : ℝ :=
  (ntr (heis ((J : ℂ) • openH k) s ((J : ℂ) • cur (x : ZMod (2 * k + 2)))
    * ((J : ℂ) • cur 0))).re
/-- its infinite-chain limit -/
noncomputable def corrInfJ (J : ℝ) (x : ℤ) (s : ℝ) : ℝ := limUnder atTop fun k => corrkJ J k x s
/-- `C(s)` for coupling `J` -/
noncomputable def CCJ (J s : ℝ) : ℝ := ∑' x : ℤ, corrInfJ J x s
/-- `D(t)` for coupling `J` -/
noncomputable def DJ (J t : ℝ) : ℝ := ∫ s in (-t)..t, (1 - |s| / t) * CCJ J s

lemma corrkJ_eq (J : ℝ) (k : ℕ) (x : ℤ) (s : ℝ) :
    corrkJ J k x s = J ^ 2 * corrk k x (J * s) := by
  have e : s • (Complex.I • ((J : ℂ) • openH k)) = (J * s) • (Complex.I • openH k) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    ring
  unfold corrkJ corrk heis
  rw [e]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [ntr, ntr, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

lemma corrInfJ_eq (J : ℝ) (x : ℤ) (s : ℝ) : corrInfJ J x s = J ^ 2 * corrInf x (J * s) := by
  unfold corrInfJ
  simp only [corrkJ_eq]
  exact ((corrk_tendsto x (J * s)).const_mul (J ^ 2)).limUnder_eq

lemma CCJ_eq (J s : ℝ) : CCJ J s = J ^ 2 * CC (J * s) := by
  simp only [CCJ, CC, corrInfJ_eq, tsum_mul_left]

/-- `D_J(t) = |J| D_1(|J| t)` -/
theorem DJ_eq {J t : ℝ} (hJ : J ≠ 0) (ht : 0 < t) : DJ J t = |J| * Dinf (|J| * t) := by
  have ha : 0 < |J| := abs_pos.2 hJ
  have e : ∀ s, (1 - |s| / t) * CCJ J s
      = |J| ^ 2 * (fun u => (1 - |u| / (|J| * t)) * CC u) (|J| * s) := by
    intro s
    have h1 : CC (J * s) = CC (|J| * s) := by
      rcases abs_choice J with h | h <;> rw [h]
      rw [neg_mul, CC_even]
    have h2 : |(|J| * s)| / (|J| * t) = |s| / t := by
      rw [abs_mul, abs_abs]; field_simp
    simp only [CCJ_eq, h1, h2, sq_abs]; ring
  unfold DJ Dinf
  simp only [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => (1 - |u| / (|J| * t)) * CC u) ha.ne',
    smul_eq_mul, mul_neg]
  field_simp

end Superdiffusion
