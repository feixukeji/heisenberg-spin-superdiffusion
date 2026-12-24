import Superdiffusion.Conseq2
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# A larger exponent along arbitrarily large times (paper: Theorem 1.4)
-/

open Filter Topology MeasureTheory

namespace Superdiffusion

variable {D : ℝ → ℝ}

namespace Adm

/-- averages dominate values: `(1/t) ∫_t^{2t} D ≥ D(t)/64` -/
lemma avg_ge (h : Adm D) {t : ℝ} (ht : 0 < t) :
    D t / 64 ≤ 1 / t * ∫ s in t..(2 * t), D s := by
  have hav := h.avg ht
  have hle : t ≤ 2 * t := by linarith
  have hiD : IntervalIntegrable D volume t (2 * t) :=
    ContinuousOn.intervalIntegrable_of_Icc hle (h.contOn ht)
  have hm : ∫ s in t..(2 * t), tD D s ≤ ∫ s in t..(2 * t), 2 * t * D s := by
    refine intervalIntegral.integral_mono_on hle (h.cont.intervalIntegrable _ _)
      (hiD.const_mul _) fun s hs => ?_
    have := h.nonneg s (ht.le.trans hs.1)
    unfold tD; gcongr; exact hs.2
  rw [intervalIntegral.integral_const_mul] at hm
  have h1 := h.le_Estar ht.le (le_refl t)
  have h2 : t / 32 * (t * D t) ≤ 2 * t * ∫ s in t..(2 * t), D s := by
    refine le_trans ?_ (hav.trans hm)
    unfold tD at h1; gcongr
  rw [one_div_mul_eq_div, le_div_iff₀ ht]
  have h3 : 2 * t * (D t / 64 * t) ≤ 2 * t * ∫ s in t..(2 * t), D s := by
    calc _ = t / 32 * (t * D t) := by ring
      _ ≤ _ := h2
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- **Theorem 1.4**, first statement -/
theorem larger_exponent (h : Adm D) {b θ : ℝ} (hb : 1 / 5 ≤ b) (hb2 : b < 2 - Real.sqrt 3)
    (hθ : 1 / (1 - 2 * b) < θ) :
    ∀ᶠ X in atTop, ∃ t, X ≤ t ∧ t ≤ X ^ θ ∧ t ^ b ≤ D t ∧
      t ^ b / 100 ≤ 1 / t * ∫ s in t..(2 * t), D s := by
  have h3 : (1.7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb3 : b < 0.3 := by linarith
  have h12 : 0 < 1 - 2 * b := by linarith
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ
  have hθ1 : 1 < θ := by
    refine lt_of_le_of_lt ?_ hθ
    rw [le_div_iff₀ h12]; linarith
  have hθ2 : 2 / θ < 2 * (1 - 2 * b) := by
    rw [div_lt_iff₀ hθ0]
    rw [div_lt_iff₀ h12] at hθ; nlinarith
  -- choice of `λ`
  have l1 : (1 + b + 2 / θ) / 3 < 1 - b := by linarith
  have l2 : (1 + b) / (2 - b) < 1 - b := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos (by linarith : 0 < 2 - Real.sqrt 3 - b) (by linarith : 0 < 2 + Real.sqrt 3 - b)]
  obtain ⟨l, hl1, hl2⟩ := exists_between (max_lt l1 l2)
  have hla : 1 + b + 2 / θ < 3 * l := by linarith [(le_max_left _ _).trans_lt hl1]
  have hlb : (1 + b) * l + (1 + b) < 3 * l := by
    have := (le_max_right _ _).trans_lt hl1
    rw [div_lt_iff₀ (by linarith)] at this; linarith
  have hl0 : 0 < l :=
    lt_trans (div_pos (by linarith) (by linarith)) ((le_max_right _ _).trans_lt hl1)
  set m := max (2 / θ) ((1 + b) * l) with hm
  have hmγ : m + (1 + b) < 3 * l := by
    rcases max_cases (2 / θ) ((1 + b) * l) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [hm, e] <;> linarith
  -- what is needed for `T = X^θ`
  have hT := (h.key2.and <| (exp_sqrt_le 1 12 (by linarith : 0 < 3 * l - (m + (1 + b)))).and <|
    (log_sq_le (c := 1) one_pos hl0).and <| (ev_const_le 131 (by linarith : 0 < 1 - b - l)).and <|
    (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [(tendsto_rpow_atTop hθ0).eventually hT, eventually_ge_atTop (1 : ℝ)]
    with X ⟨k2, kG, kL, kC, hT1⟩ hX1
  have hX : 0 < X := by linarith
  -- it is enough to find one `t` with `t^b ≤ D t`
  suffices hsuff : ∃ t, X ≤ t ∧ t ≤ X ^ θ ∧ t ^ b ≤ D t by
    obtain ⟨t, t1, t2, t3⟩ := hsuff
    have ht : 0 < t := by linarith
    refine ⟨t, t1, t2, t3, le_trans ?_ (h.avg_ge ht)⟩
    have := Real.rpow_pos_of_pos ht b
    linarith
  by_contra hcon
  push Not at hcon
  set T := X ^ θ with hTdef
  have hT0 : 0 < T := by linarith
  have hXT : X ≤ T := by
    rw [hTdef]
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 hθ1.le
  have hX2 : X ^ 2 = T ^ (2 / θ) := by
    rw [hTdef, ← Real.rpow_mul hX.le, mul_div_cancel₀ _ hθ0.ne', ← Real.rpow_natCast]; norm_num
  have hE : ∀ S, 0 ≤ S → S ≤ T → ∀ c, T ^ (2 / θ) ≤ c → S ^ (1 + b) ≤ c → Estar D S ≤ c := by
    intro S hS hST c c1 c2
    refine Estar_le hS fun u hu0 hu1 => ?_
    by_cases huX : u ≤ X
    · refine (h.quad u hu0).trans (le_trans ?_ c1)
      rw [← hX2]
      have := pow_le_pow_left₀ hu0 huX 2
      have := sq_nonneg X
      linarith
    · rw [not_le] at huX
      have hu : 0 < u := hX.trans huX
      have h1 := (hcon u huX.le (hu1.trans hST)).le
      refine le_trans ?_ c2
      calc tD D u ≤ u * u ^ b := by unfold tD; gcongr
        _ = u ^ (1 + b) := by rw [Real.rpow_add hu, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow hu0 hu1 (by linarith)
  have hET : Estar D T ≤ T ^ (1 + b) :=
    hE T hT0.le le_rfl _ (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)) le_rfl
  -- the length `ℓ = ⌈T^λ⌉`
  set P := T ^ l with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hT1 hl0.le
  have hPT : P ≤ T := by
    calc P ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hℓ1 : P ≤ ⌈P⌉₊ := Nat.le_ceil _
  have hℓ2 : (⌈P⌉₊ : ℝ) ≤ 2 * P := by
    linarith [(Nat.ceil_lt_add_one (a := P) (by linarith)).le]
  have hℓ0 : (0 : ℝ) < ⌈P⌉₊ := by linarith
  have hEℓ : Estar D ((⌈P⌉₊ : ℝ) / 44) ≤ T ^ m := by
    refine hE _ (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith) _
      (Real.rpow_le_rpow_of_exponent_le hT1 (le_max_left _ _)) ?_
    calc ((⌈P⌉₊ : ℝ) / 44) ^ (1 + b) ≤ P ^ (1 + b) :=
          Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith)
            (by linarith)
      _ = T ^ ((1 + b) * l) := by rw [hP, ← Real.rpow_mul hT0.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT1 (le_max_right _ _)
  have hcond : GT T * Estar D ((⌈P⌉₊ : ℝ) / 44) * Estar D T ≤ (⌈P⌉₊ : ℝ) ^ 3 := by
    rw [one_mul] at kG
    have e1 := h.Estar_nonneg (T := (⌈P⌉₊ : ℝ) / 44) (by positivity)
    have e2 := h.Estar_nonneg hT0.le
    calc _ ≤ T ^ (3 * l - (m + (1 + b))) * T ^ m * T ^ (1 + b) := by
          have := (GT_pos T).le
          gcongr
          exact kG
      _ = T ^ (3 * l) := by rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]; congr 1; ring
      _ = P ^ 3 := by
          rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  have hfin := k2 ⌈P⌉₊ (by rw [one_mul] at kL; exact kL.trans hℓ1) (by linarith) hcond
  have hDT := hcon T hXT le_rfl
  have hup : tD D T ≤ T ^ (1 + b) := by
    calc tD D T ≤ T * T ^ b := by unfold tD; gcongr
      _ = _ := by rw [Real.rpow_add hT0, Real.rpow_one]
  have hlow : T ^ 2 / (130 * P) ≤ tD D T := by
    refine le_trans ?_ hfin
    refine div_le_div_of_nonneg_left (sq_nonneg T) (by positivity) (by linarith)
  have e3 : T ^ 2 = T ^ (1 + b) * T ^ (1 - b - l) * P := by
    rw [hP, ← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have h5 := hlow.trans hup
  rw [div_le_iff₀ (by positivity), e3] at h5
  have hq : 0 < T ^ (1 + b) * P := by positivity
  nlinarith [mul_le_mul_of_nonneg_left kC hq.le]

/-- **Theorem 1.4**, the statement on the upper limit -/
theorem limsup_exponent (h : Adm D) :
    ((2 - Real.sqrt 3 : ℝ) : EReal)
      ≤ limsup (fun t : ℝ => ((Real.log (D t) / Real.log t : ℝ) : EReal)) atTop := by
  have h3 : Real.sqrt 3 < 1.8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨b, hcb, hb⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hb' : b < 2 - Real.sqrt 3 := EReal.coe_lt_coe_iff.1 hb
  set b1 := max b (1 / 5) with hb1
  have hb1' : b1 < 2 - Real.sqrt 3 := max_lt hb' (by linarith)
  have h3' : (1.7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h12 : 0 < 1 - 2 * b1 := by linarith
  have hev := h.larger_exponent (le_max_right b (1 / 5)) hb1'
    (θ := 1 / (1 - 2 * b1) + 1) (by linarith)
  refine lt_of_lt_of_le hcb (le_limsup_of_frequently_le' ?_)
  rw [frequently_atTop]
  intro a
  obtain ⟨X, hX1, hX2, hX3⟩ := (hev.and ((eventually_ge_atTop a).and
    (eventually_gt_atTop (1 : ℝ)))).exists
  obtain ⟨t, t1, _, t3, _⟩ := hX1
  have ht1 : 1 < t := hX3.trans_le t1
  refine ⟨t, hX2.trans t1, ?_⟩
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (Real.log_pos ht1)]
  have h4 : t ^ b ≤ D t :=
    (Real.rpow_le_rpow_of_exponent_le ht1.le (le_max_left _ _)).trans t3
  have h5 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) b) h4
  rwa [Real.log_rpow (by linarith)] at h5

end Adm
end Superdiffusion
