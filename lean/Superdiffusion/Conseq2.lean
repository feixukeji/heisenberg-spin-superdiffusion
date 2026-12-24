import Superdiffusion.Conseq
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exceptional times and conditional results
(paper: Theorem 1.3, Theorem 13.1 and Corollary 13.2)
-/

open Filter Topology MeasureTheory

namespace Superdiffusion

variable {D : ℝ → ℝ}

/-- exceptional times `𝔅_ε = {t > 0 : D(t) < t^ε}` -/
def Bad (D : ℝ → ℝ) (ε : ℝ) : Set ℝ := {t | 0 < t ∧ D t < t ^ ε}

lemma tD_lt_of_bad {ε t : ℝ} (h : t ∈ Bad D ε) : tD D t < t ^ (1 + ε) := by
  rw [Real.rpow_add h.1, Real.rpow_one]
  exact mul_lt_mul_of_pos_left h.2 h.1

lemma bad_iff {ε t : ℝ} : t ∈ Bad D ε ↔ 0 < t ∧ tD D t < t ^ (1 + ε) := by
  refine ⟨fun h => ⟨h.1, tD_lt_of_bad h⟩, fun h => ⟨h.1, ?_⟩⟩
  have h2 := h.2
  rw [Real.rpow_add h.1, Real.rpow_one] at h2
  exact lt_of_mul_lt_mul_left h2 h.1.le

lemma ev_const_le (C : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ T : ℝ in atTop, C ≤ T ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop C

namespace Adm

/-- `p a ≤ p b + p |a - b|` for `p = E^{1/2}` -/
lemma p_le (h : Adm D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (tD D a) ≤ Real.sqrt (tD D b) + Real.sqrt (tD D |a - b|) := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (by linarith)]
    have := h.sub b (a - b) hb (by linarith)
    rwa [add_sub_cancel] at this
  · rw [abs_of_nonpos (by linarith), neg_sub]
    have := h.rev a (b - a) ha (by linarith)
    rwa [add_sub_cancel] at this

/-- `p |a - b| ≤ p a + p b` -/
lemma p_abs_le (h : Adm D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (tD D |a - b|) ≤ Real.sqrt (tD D a) + Real.sqrt (tD D b) := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (by linarith)]
    have := h.rev (a - b) b (by linarith) hb
    rwa [sub_add_cancel] at this
  · rw [abs_of_nonpos (by linarith), neg_sub]
    have := h.rev (b - a) a (by linarith) ha
    rw [sub_add_cancel] at this; linarith

/-- at (near-)exceptional times `E*` is large -/
lemma mbad (h : Adm D) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, tD D T ≤ T ^ (1 + ε) → T ^ (3 / 2 * (1 - ε) - δ) ≤ Estar D T := by
  filter_upwards [h.power_b (δ := 2 / 3 * δ) (by linarith), eventually_gt_atTop (0 : ℝ)]
    with T h1 hT hbad
  have h0 := h.Estar_nonneg hT.le
  have h2 : T ^ (1 - ε - 2 / 3 * δ) ≤ Estar D T ^ (2 / 3 : ℝ) := by
    have h3 : T ^ (1 + ε) * T ^ (1 - ε - 2 / 3 * δ) ≤ T ^ (1 + ε) * Estar D T ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hT]
      calc _ = T ^ (2 - 2 / 3 * δ) := by congr 1; ring
        _ ≤ _ := h1
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_left h3 (Real.rpow_pos_of_pos hT _)
  have h4 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0:ℝ) ≤ 3 / 2)
  rw [← Real.rpow_mul hT.le, ← Real.rpow_mul h0] at h4
  norm_num at h4
  convert h4 using 2
  ring

/-- last statement of Theorem 1.3(a) -/
theorem bad_large (h : Adm D) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, T ∈ Bad D ε →
      T ^ (1 / 2 - ε - δ) ≤ Dstar D T ∧ T ^ (3 / 2 * (1 - ε) - δ) ≤ Estar D T := by
  filter_upwards [h.mbad ε hδ, h.power_a hδ, eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT hbad
  refine ⟨?_, h1 (tD_lt_of_bad hbad).le⟩
  have h0 := h.Dstar_nonneg hT
  have h3 : T ^ ε * T ^ (1 / 2 - ε - δ) ≤ T ^ ε * Dstar D T := by
    rw [← Real.rpow_add hT]
    calc _ = T ^ (1 / 2 - δ) := by congr 1; ring
      _ ≤ _ := h2
      _ ≤ _ := by have := hbad.2.le; gcongr
  exact le_of_mul_le_mul_left h3 (Real.rpow_pos_of_pos hT _)

lemma measurable_bad (h : Adm D) (ε T : ℝ) (hε : 0 < ε) :
    MeasurableSet (Bad D ε ∩ Set.Icc 0 T) := by
  have : Bad D ε = Set.Ioi 0 ∩ {t | tD D t < t ^ (1 + ε)} := by
    ext t; exact bad_iff
  rw [this]
  refine (measurableSet_Ioi.inter ?_).inter measurableSet_Icc
  exact measurableSet_lt h.cont.measurable
    (Real.continuous_rpow_const (by linarith)).measurable

/-- **Theorem 1.3(a)**, the measure of the exceptional set -/
theorem bad_measure (h : Adm D) {ε : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, volume (Bad D ε ∩ Set.Icc 0 T)
      ≤ ENNReal.ofReal (T ^ (3 / 4 + 5 / 4 * ε + δ)) := by
  set δ' := min δ (1 / 5 - ε) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by linarith)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ 1 / 5 - ε := min_le_right _ _
  have hgap : 0 < 1 / 4 - 5 / 4 * ε - δ' / 2 := by linarith
  -- what we need at `T₁`, which is at least `T^{3/4}`
  have e1 : ∀ᶠ T₁ : ℝ in atTop, (tD D T₁ ≤ T₁ ^ (1 + ε) →
      T₁ ^ (3 / 2 * (1 - ε) - δ') ≤ Estar D T₁) ∧ 3 ≤ T₁ ^ (1 / 4 - 5 / 4 * ε - δ' / 2) ∧ 0 < T₁ :=
    (h.mbad ε hδ'0).and ((ev_const_le 3 hgap).and (eventually_gt_atTop 0))
  have e2 := (tendsto_rpow_atTop (y := 3 / 4) (by norm_num)).eventually
    (eventually_forall_ge_atTop.2 e1)
  filter_upwards [e2, ev_const_le 12 (by linarith : 0 < δ / 2), eventually_ge_atTop (1 : ℝ)]
    with T h2 h12 hT1
  have hT : 0 < T := by linarith
  set B := Bad D ε ∩ Set.Icc 0 T with hB
  rcases Set.eq_empty_or_nonempty B with hBe | hBne
  · rw [hBe]; simp
  have hBb : BddAbove B := ⟨T, fun t ht => ht.2.2⟩
  set T₁ := sSup B with hT₁
  have hT₁T : T₁ ≤ T := csSup_le hBne fun t ht => ht.2.2
  have hBsub : B ⊆ Set.Icc 0 T₁ := fun t ht => ⟨ht.2.1, le_csSup hBb ht⟩
  by_cases hcase : T₁ ≤ T ^ (3 / 4 : ℝ)
  · calc volume B ≤ volume (Set.Icc 0 T₁) := measure_mono hBsub
      _ = ENNReal.ofReal T₁ := by rw [Real.volume_Icc, sub_zero]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hcase.trans
          (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)))
  push Not at hcase
  obtain ⟨g1, g2, hT₁0⟩ := h2 T₁ hcase.le
  -- the upper bound at `T₁` by continuity
  have hET₁ : tD D T₁ ≤ T₁ ^ (1 + ε) := by
    have hcl : IsClosed {t : ℝ | tD D t ≤ t ^ (1 + ε)} :=
      isClosed_le h.cont (Real.continuous_rpow_const (by linarith))
    have hsub : B ⊆ {t : ℝ | tD D t ≤ t ^ (1 + ε)} := fun t ht => (tD_lt_of_bad ht.1).le
    exact (hcl.closure_subset_iff.2 hsub) (csSup_mem_closure hBne hBb)
  have hEs := g1 hET₁
  set R₁ := T₁ ^ ((1 + ε) / 2) with hR₁
  set R₂ := Real.sqrt (Estar D T₁) with hR₂
  have hR₁0 : 0 < R₁ := Real.rpow_pos_of_pos hT₁0 _
  have hR₁sq : R₁ ^ 2 = T₁ ^ (1 + ε) := by
    rw [hR₁, ← Real.rpow_natCast, ← Real.rpow_mul hT₁0.le]; congr 1; push_cast; ring
  have hR₂l : T₁ ^ (3 / 4 * (1 - ε) - δ' / 2) ≤ R₂ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT₁0.le]
    calc _ = T₁ ^ (3 / 2 * (1 - ε) - δ') := by congr 1; push_cast; ring
      _ ≤ _ := hEs
  have hR₂0 : 0 < R₂ := (Real.rpow_pos_of_pos hT₁0 _).trans_le hR₂l
  have hratio : 3 * R₁ ≤ R₂ := by
    calc 3 * R₁ ≤ T₁ ^ (1 / 4 - 5 / 4 * ε - δ' / 2) * R₁ := by gcongr
      _ = T₁ ^ (3 / 4 * (1 - ε) - δ' / 2) := by
          rw [hR₁, ← Real.rpow_add hT₁0]; congr 1; ring
      _ ≤ _ := hR₂l
  set m₁ := ⌊R₂ / (3 * R₁)⌋₊ with hm₁
  have hm1 : 1 ≤ m₁ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith
  have hm2 : (m₁ : ℝ) * (3 * R₁) ≤ R₂ := by
    have := Nat.floor_le (a := R₂ / (3 * R₁)) (by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  have hm3 : R₂ / (6 * R₁) ≤ m₁ := by
    have h3 := (Nat.lt_floor_add_one (R₂ / (3 * R₁))).le
    have h4 : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm1
    have h5 : R₂ / (3 * R₁) = 2 * (R₂ / (6 * R₁)) := by field_simp; norm_num
    rw [← hm₁, h5] at h3; linarith
  -- times `t_m` with `p(t_m) = 3 m R₁`
  have hex : ∀ m : ℕ, m ≤ m₁ → ∃ t, 0 ≤ t ∧ t ≤ T₁ ∧ Real.sqrt (tD D t) = m * (3 * R₁) := by
    intro m hm
    obtain ⟨tm, t0, t1, tE⟩ := h.exists_max hT₁0.le
    have hc : ContinuousOn (fun t => Real.sqrt (tD D t)) (Set.Icc 0 tm) :=
      (Real.continuous_sqrt.comp h.cont).continuousOn
    have hmem : (m : ℝ) * (3 * R₁) ∈ Set.Icc (Real.sqrt (tD D 0)) (Real.sqrt (tD D tm)) := by
      rw [E_zero, Real.sqrt_zero, tE]
      refine ⟨by positivity, le_trans ?_ hm2⟩
      have : (m : ℝ) ≤ m₁ := by exact_mod_cast hm
      gcongr
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc t0 hc hmem
    exact ⟨t, ht.1, ht.2.trans t1, hte⟩
  choose! τ hτ0 hτ1 hτ2 using hex
  have hBp : ∀ t ∈ B, Real.sqrt (tD D t) ≤ R₁ := by
    intro t ht
    rw [Real.sqrt_le_left hR₁0.le, hR₁sq]
    refine (tD_lt_of_bad ht.1).le.trans ?_
    have := (hBsub ht)
    exact Real.rpow_le_rpow this.1 this.2 (by linarith)
  set S : ℕ → Set ℝ := fun m => (fun x => x + (-τ m)) ⁻¹' B with hS
  have hmeasB : MeasurableSet B := h.measurable_bad ε T hε
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 m₁) : Set ℕ) S := by
    have key : ∀ m n : ℕ, m ≤ m₁ → n ≤ m₁ → n < m → Disjoint (S m) (S n) := by
      intro m n hm hn hnm
      rw [Set.disjoint_left]
      intro x hxm hxn
      have hxm' : x + -τ m ∈ B := hxm
      have hxn' : x + -τ n ∈ B := hxn
      have a1 := h.p_le (hτ0 m hm) (hτ0 n hn)
      have a2 := h.p_abs_le hxn'.2.1 hxm'.2.1
      have e : x + -τ n - (x + -τ m) = τ m - τ n := by ring
      rw [e] at a2
      rw [hτ2 m hm, hτ2 n hn] at a1
      have a3 := hBp _ hxm'; have a4 := hBp _ hxn'
      have a5 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      nlinarith
    intro m hm n hn hne
    have hm' := Finset.mem_Icc.1 (Finset.mem_coe.1 hm)
    have hn' := Finset.mem_Icc.1 (Finset.mem_coe.1 hn)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (key n m hn'.2 hm'.2 hlt).symm
    · exact key m n hm'.2 hn'.2 hlt
  have hSmeas : ∀ m, volume (S m) = volume B := fun m => measure_preimage_add_right _ _ _
  have hunion : (⋃ m ∈ Finset.Icc 1 m₁, S m) ⊆ Set.Icc 0 (2 * T₁) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    have hm' := Finset.mem_Icc.1 hm
    have h3 := hBsub hxm
    have h4 := hτ0 m hm'.2; have h5 := hτ1 m hm'.2
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hsum : (m₁ : ENNReal) * volume B ≤ ENNReal.ofReal (2 * T₁) := by
    calc (m₁ : ENNReal) * volume B = ∑ m ∈ Finset.Icc 1 m₁, volume (S m) := by
          simp only [hSmeas, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      _ = volume (⋃ m ∈ Finset.Icc 1 m₁, S m) :=
          (measure_biUnion_finset hdisj fun m _ =>
            (measurable_id.add_const _) hmeasB).symm
      _ ≤ volume (Set.Icc 0 (2 * T₁)) := measure_mono hunion
      _ = _ := by rw [Real.volume_Icc, sub_zero]
  have hBfin : volume B ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hBsub)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  set vB := (volume B).toReal with hvB
  have hvB' : volume B = ENNReal.ofReal vB := (ENNReal.ofReal_toReal hBfin).symm
  have hreal : (m₁ : ℝ) * vB ≤ 2 * T₁ := by
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at h3
  have hvB0 : 0 ≤ vB := ENNReal.toReal_nonneg
  rw [hvB']
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : R₂ * vB ≤ 12 * T₁ * R₁ := by
    have : R₂ / (6 * R₁) * vB ≤ 2 * T₁ := le_trans (by gcongr) hreal
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    linarith
  set P := T₁ ^ (3 / 4 * (1 - ε) - δ' / 2) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hT₁0 _
  have h7 : P * vB ≤ P * (12 * T₁ ^ (3 / 4 + 5 / 4 * ε + δ' / 2)) := by
    calc P * vB ≤ R₂ * vB := by gcongr
      _ ≤ _ := h6
      _ = 12 * (T₁ ^ (1 : ℝ) * T₁ ^ ((1 + ε) / 2)) := by rw [Real.rpow_one, hR₁]; ring
      _ = 12 * (P * T₁ ^ (3 / 4 + 5 / 4 * ε + δ' / 2)) := by
          rw [hP, ← Real.rpow_add hT₁0, ← Real.rpow_add hT₁0]; congr 2; ring
      _ = _ := by ring
  calc vB ≤ 12 * T₁ ^ (3 / 4 + 5 / 4 * ε + δ' / 2) := le_of_mul_le_mul_left h7 hP0
    _ ≤ T ^ (δ / 2) * T ^ (3 / 4 + 5 / 4 * ε + δ / 2) := by
        have h8 : T₁ ^ (3 / 4 + 5 / 4 * ε + δ' / 2) ≤ T ^ (3 / 4 + 5 / 4 * ε + δ' / 2) :=
          Real.rpow_le_rpow hT₁0.le hT₁T (by linarith)
        have h9 : T ^ (3 / 4 + 5 / 4 * ε + δ' / 2) ≤ T ^ (3 / 4 + 5 / 4 * ε + δ / 2) :=
          Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        gcongr
        exact h8.trans h9
    _ = _ := by rw [← Real.rpow_add hT]; congr 1; ring

/-- Theorem 1.3(a), the statement about intervals -/
theorem bad_interval (h : Adm D) {ε : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∀ a b : ℝ, 0 ≤ a → b ≤ 2 * T →
      T ^ (3 / 4 + 5 / 4 * ε + 2 * δ) ≤ b - a → ∃ t, a ≤ t ∧ t ≤ b ∧ 0 < t ∧ t ^ ε ≤ D t := by
  have e1 := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (h.bad_measure hε hε5 hδ)
  filter_upwards [e1, ev_const_le ((2 : ℝ) ^ (3 / 4 + 5 / 4 * ε + δ) + 1) hδ,
    eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT a b ha hb hab
  by_contra hcon
  push Not at hcon
  simp only [id] at h1
  have hsub : Set.Ioc a b ⊆ Bad D ε ∩ Set.Icc 0 (2 * T) := fun t ht =>
    ⟨⟨ha.trans_lt ht.1, hcon t ht.1.le ht.2 (ha.trans_lt ht.1)⟩,
      ha.trans ht.1.le, ht.2.trans hb⟩
  have h3 := (measure_mono hsub).trans h1
  rw [Real.volume_Ioc] at h3
  have hp : 0 < T ^ (3 / 4 + 5 / 4 * ε + δ) := Real.rpow_pos_of_pos hT _
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [Real.mul_rpow (by norm_num) hT.le] at h4
  have e : T ^ (3 / 4 + 5 / 4 * ε + 2 * δ) = T ^ δ * T ^ (3 / 4 + 5 / 4 * ε + δ) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  rw [e] at hab
  have := mul_le_mul_of_nonneg_right h2 hp.le
  linarith

/-- **Theorem 1.3(b)** -/
theorem gap (h : Adm D) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 20) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 100) :
    ∀ᶠ S in atTop, D S < S ^ ε →
      (∀ t, S ^ (4 / 3 + 2 * ε + 2 * δ) ≤ t → t ≤ S ^ (2 - 8 * ε - 5 * δ) → t ^ ε ≤ D t) ∧
      (∀ t, S < t → D t < t ^ ε →
        t ^ (3 / 2 * (1 - ε) - δ) ≤ 4 * Estar D S ∨ S ^ (2 - 8 * ε - 5 * δ) < t) := by
  have e1 := eventually_forall_ge_atTop.2 ((h.mbad ε hδ).and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [e1, ev_const_le 5 (by linarith : 0 < δ / 2), eventually_gt_atTop (1 : ℝ)]
    with S h1 h5 hS1 hbad
  have hS : 0 < S := by linarith
  have hES : tD D S ≤ S ^ (1 + ε) := (tD_lt_of_bad ⟨hS, hbad⟩).le
  have second : ∀ t, S < t → D t < t ^ ε →
      t ^ (3 / 2 * (1 - ε) - δ) ≤ 4 * Estar D S ∨ S ^ (2 - 8 * ε - 5 * δ) < t := by
    intro t hSt hbt
    have ht : 0 < t := hS.trans hSt
    have g1 := (h1 t hSt.le).1 (tD_lt_of_bad ⟨ht, hbt⟩).le
    have g2 := h.Estar_scale' hS ht.le
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    -- case (B)
    have g3 : t ^ (3 / 2 * (1 - ε) - δ) < 4 * (t / S) ^ 2 * S ^ (1 + ε) := by
      have : (t / S) ^ 2 * tD D S ≤ (t / S) ^ 2 * S ^ (1 + ε) := by gcongr
      nlinarith
    have g4 : S ^ (1 - ε) < 4 * t ^ (1 / 2 + 3 / 2 * ε + δ) := by
      have hq : 0 < t ^ (3 / 2 * (1 - ε) - δ) := Real.rpow_pos_of_pos ht _
      have e2 : t ^ (3 / 2 * (1 - ε) - δ) * t ^ (1 / 2 + 3 / 2 * ε + δ) = t ^ 2 := by
        rw [← Real.rpow_add ht, ← Real.rpow_natCast]; congr 1; push_cast; ring
      have e3 : S ^ (1 - ε) * S ^ (1 + ε) = S ^ 2 := by
        rw [← Real.rpow_add hS, ← Real.rpow_natCast]; congr 1; push_cast; ring
      have hSq : 0 < S ^ (1 + ε) := Real.rpow_pos_of_pos hS _
      have g5 : t ^ (3 / 2 * (1 - ε) - δ) * S ^ (1 - ε)
          < t ^ (3 / 2 * (1 - ε) - δ) * (4 * t ^ (1 / 2 + 3 / 2 * ε + δ)) := by
        have g6 : t ^ (3 / 2 * (1 - ε) - δ) * S ^ 2 < 4 * t ^ 2 * S ^ (1 + ε) := by
          have := mul_lt_mul_of_pos_right g3 (by positivity : 0 < S ^ 2)
          calc _ < _ := this
            _ = _ := by field_simp
        have g7 : (t ^ (3 / 2 * (1 - ε) - δ) * S ^ (1 - ε)) * S ^ (1 + ε)
            < (4 * t ^ 2) * S ^ (1 + ε) := by rw [mul_assoc, e3]; exact g6
        have g8 := lt_of_mul_lt_mul_right g7 hSq.le
        calc _ < _ := g8
          _ = _ := by rw [← e2]; ring
      exact lt_of_mul_lt_mul_left g5 hq.le
    have g5 : t ^ (1 / 2 + 3 / 2 * ε + δ) ≤ S ^ (1 - ε - δ / 2) := by
      calc _ ≤ (S ^ (2 - 8 * ε - 5 * δ)) ^ (1 / 2 + 3 / 2 * ε + δ) :=
            Real.rpow_le_rpow ht.le c2 (by linarith)
        _ = S ^ ((2 - 8 * ε - 5 * δ) * (1 / 2 + 3 / 2 * ε + δ)) := by rw [← Real.rpow_mul hS.le]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hS1.le (by nlinarith [mul_pos hε hδ])
    have g6 : S ^ (1 - ε) = S ^ (1 - ε - δ / 2) * S ^ (δ / 2) := by
      rw [← Real.rpow_add hS]; congr 1; ring
    have hp : 0 < S ^ (1 - ε - δ / 2) := Real.rpow_pos_of_pos hS _
    rw [g6] at g4
    nlinarith
  refine ⟨fun t ht1 ht2 => ?_, second⟩
  by_contra hcon
  push Not at hcon
  have hSt : S < t := by
    refine lt_of_lt_of_le ?_ ht1
    calc S = S ^ (1 : ℝ) := (Real.rpow_one S).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hS1 (by linarith)
  rcases second t hSt hcon with hA | hB
  · have hq := Estar_le (D := D) (T := S) (c := S ^ 2 / 8) hS.le fun u h0 hu =>
      (h.quad u h0).trans (by gcongr)
    have g1 : S ^ (2 : ℝ) ≤ t ^ (3 / 2 * (1 - ε) - δ) := by
      calc S ^ (2 : ℝ) ≤ S ^ ((4 / 3 + 2 * ε + 2 * δ) * (3 / 2 * (1 - ε) - δ)) :=
            Real.rpow_le_rpow_of_exponent_le hS1.le (by nlinarith [mul_pos hε hδ])
        _ = (S ^ (4 / 3 + 2 * ε + 2 * δ)) ^ (3 / 2 * (1 - ε) - δ) := Real.rpow_mul hS.le _ _
        _ ≤ _ := Real.rpow_le_rpow (by positivity) ht1 (by linarith)
    have e : S ^ (2 : ℝ) = S ^ 2 := by norm_cast
    rw [e] at g1
    nlinarith [pow_pos hS 2]
  · linarith

/-- **Theorem 1.3(c)** -/
theorem window (h : Adm D) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 25) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 100) :
    ∀ᶠ X in atTop, ∃ Y, X ≤ Y ∧ Y ≤ X ^ (2 + 3 * ε + 3 * δ) ∧
      ∀ t, Y ≤ t → t ≤ Y ^ (3 / 2 - 9 * ε - 6 * δ) → t ^ ε ≤ D t := by
  have e1 := eventually_forall_ge_atTop.2 (h.gap hε (by linarith) hδ hδ1)
  filter_upwards [e1, eventually_ge_atTop (1 : ℝ)] with X h1 hX1
  have hX : 0 < X := by linarith
  have mono : ∀ {a b : ℝ}, a ≤ b → X ^ a ≤ X ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_le hX1 hab
  by_cases hex : ∃ S, X ≤ S ∧ S ≤ X ^ (3 / 2 : ℝ) ∧ D S < S ^ ε
  · obtain ⟨S, s1, s2, s3⟩ := hex
    have hS1 : 1 ≤ S := hX1.trans s1
    have hS : 0 < S := by linarith
    refine ⟨S ^ (4 / 3 + 2 * ε + 2 * δ), ?_, ?_, fun t t1 t2 => ?_⟩
    · calc X ≤ S := s1
        _ = S ^ (1 : ℝ) := (Real.rpow_one S).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)
    · calc _ ≤ (X ^ (3 / 2 : ℝ)) ^ (4 / 3 + 2 * ε + 2 * δ) :=
            Real.rpow_le_rpow hS.le s2 (by linarith)
        _ = X ^ (2 + 3 * ε + 3 * δ) := by rw [← Real.rpow_mul hX.le]; congr 1; ring
    · refine ((h1 S s1) s3).1 t t1 (t2.trans ?_)
      rw [← Real.rpow_mul hS.le]
      exact Real.rpow_le_rpow_of_exponent_le hS1 (by nlinarith [mul_pos hε hδ])
  · push Not at hex
    refine ⟨X, le_rfl, ?_, fun t t1 t2 => hex t t1 (t2.trans (mono (by linarith)))⟩
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ _ := mono (by linarith)

/-- **Theorem 13.1** -/
theorem sparse (h : Adm D) {β θ : ℝ} (hβ1 : 1 < β) (hβ2 : β < 3 / 2) (hθ1 : 1 < θ)
    (hθ2 : θ < 6 / β - 3)
    (hyp : ∀ᶠ X in atTop, ∃ Z, X ≤ Z ∧ Z ≤ X ^ θ ∧ Estar D Z ≤ Z ^ β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, t ^ ε ≤ D t := by
  have hβ0 : 0 < β := by linarith
  have h2β : 0 < 2 - β := by linarith
  have hlt : 1 / (2 * (2 - β)) < 3 / (2 * (θ * β)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : θ * β < 6 - 3 * β := by
      have := mul_lt_mul_of_pos_right hθ2 hβ0
      have e : (6 / β - 3) * β = 6 - 3 * β := by field_simp
      linarith
    linarith
  obtain ⟨ν, hν1, hν2⟩ := exists_between hlt
  have hν0 : 0 < ν := lt_trans (by positivity) hν1
  have a1 : 2 - ν * (2 - β) < 3 / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hν1; linarith
  have a2 : ν * θ * β < 3 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hν2; linarith
  set a := max (2 - ν * (2 - β)) (ν * θ * β) with ha
  set η := 3 / 2 - a with hη
  have hη0 : 0 < η := by rw [hη, ha]; have := max_lt a1 a2; linarith
  refine ⟨η / 4, by linarith, ?_⟩
  have e1 := (tendsto_rpow_atTop hν0).eventually hyp
  filter_upwards [e1, h.power_b (δ := η / 3) (by linarith), ev_const_le 4 (by linarith : 0 < η / 12),
    eventually_ge_atTop (1 : ℝ)] with t ⟨Z, z1, z2, z3⟩ h2 h4 ht1
  have ht : 0 < t := by linarith
  have mono : ∀ {a b : ℝ}, a ≤ b → t ^ a ≤ t ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_le ht1 hab
  have hZ : 0 < Z := (Real.rpow_pos_of_pos ht _).trans_le z1
  have hEs0 := h.Estar_nonneg ht.le
  have hEs : Estar D t ≤ 4 * t ^ a := by
    rcases le_total Z t with hZt | hZt
    · have g1 := h.Estar_scale hZ hZt
      have g2 : (t / Z) ^ 2 * Estar D Z ≤ t ^ a := by
        calc _ ≤ (t / Z) ^ 2 * Z ^ β := by gcongr
          _ = t ^ 2 * Z ^ (-(2 - β)) := by
              rw [div_pow, show -(2 - β) = β - (2 : ℕ) by push_cast; ring,
                Real.rpow_sub hZ, Real.rpow_natCast]; field_simp
          _ ≤ t ^ 2 * (t ^ ν) ^ (-(2 - β)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) z1 (by linarith)
          _ = t ^ (2 - ν * (2 - β)) := by
              rw [← Real.rpow_mul ht.le, ← Real.rpow_natCast, ← Real.rpow_add ht]
              congr 1; push_cast; ring
          _ ≤ _ := mono (le_max_left _ _)
      linarith
    · have g1 := h.Estar_mono ht.le hZt
      have hp : 0 < t ^ a := Real.rpow_pos_of_pos ht _
      calc _ ≤ _ := g1
        _ ≤ Z ^ β := z3
        _ ≤ ((t ^ ν) ^ θ) ^ β := Real.rpow_le_rpow hZ.le z2 hβ0.le
        _ = t ^ (ν * θ * β) := by rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
        _ ≤ t ^ a := mono (le_max_right _ _)
        _ ≤ _ := by linarith
  -- insert in the bound for `E(t) E*(t)^(2/3)`
  have g3 : Estar D t ^ (2 / 3 : ℝ) ≤ 4 * t ^ (1 - 2 / 3 * η) := by
    calc _ ≤ (4 * t ^ a) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hEs0 hEs (by norm_num)
      _ = (4 : ℝ) ^ (2 / 3 : ℝ) * t ^ (1 - 2 / 3 * η) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le]
          congr 2; rw [hη]; ring
      _ ≤ (4 : ℝ) ^ (1 : ℝ) * t ^ (1 - 2 / 3 * η) := by
          gcongr
          · norm_num
          · norm_num
      _ = _ := by rw [Real.rpow_one]
  have hE0 := h.E_nonneg ht.le
  have hD0 := h.nonneg t ht.le
  have g4 : t ^ (2 - η / 3) ≤ t * D t * (4 * t ^ (1 - 2 / 3 * η)) := by
    calc _ ≤ _ := h2
      _ ≤ _ := by unfold tD at hE0 ⊢; gcongr
  have g5 : t ^ (2 - η / 3) = t ^ (η / 4) * t ^ (η / 12) * (t * t ^ (1 - 2 / 3 * η)) := by
    nth_rewrite 4 [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have hq : 0 < t * t ^ (1 - 2 / 3 * η) := mul_pos ht (Real.rpow_pos_of_pos ht _)
  have g6 : (t ^ (η / 4) * 4) * (t * t ^ (1 - 2 / 3 * η))
      ≤ (D t * 4) * (t * t ^ (1 - 2 / 3 * η)) := by
    calc _ ≤ t ^ (η / 4) * t ^ (η / 12) * (t * t ^ (1 - 2 / 3 * η)) := by gcongr
      _ = _ := g5.symm
      _ ≤ _ := g4
      _ = _ := by ring
  have g7 := le_of_mul_le_mul_right g6 hq
  linarith

/-- Corollary 13.2(b) -/
theorem cond_b (h : Adm D) {Cs t0 : ℝ} (hyp : ∀ t, t0 ≤ t → ∀ s, 0 < s → s ≤ t → D s ≤ Cs * D t)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ T in atTop, T ^ (1 / 4 - δ) ≤ D T := by
  filter_upwards [h.power_a hδ, ev_const_le (max Cs 1) hδ, eventually_ge_atTop (max t0 1)]
    with T h1 h2 hT
  have hT0 : 0 < T := by linarith [le_max_right t0 1]
  have hD0 := h.nonneg T hT0.le
  have hDs : Dstar D T ≤ max Cs 1 * D T := by
    refine csSup_le ⟨_, T, ⟨hT0, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (hyp T ((le_max_left _ _).trans hT) s hs.1 hs.2).trans (by gcongr; exact le_max_left _ _)
  have h3 : (T ^ (1 / 4 - δ)) ^ 2 ≤ D T ^ 2 := by
    have h4 : T ^ δ * (T ^ (1 / 4 - δ)) ^ 2 ≤ T ^ δ * D T ^ 2 := by
      calc _ = T ^ (1 / 2 - δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
            congr 1; push_cast; ring
        _ ≤ _ := h1
        _ ≤ D T * (max Cs 1 * D T) := by gcongr
        _ = max Cs 1 * D T ^ 2 := by ring
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_left h4 (Real.rpow_pos_of_pos hT0 _)
  exact le_of_pow_le_pow_left₀ (by norm_num) hD0 h3

/-- Corollary 13.2(c) -/
theorem cond_c (h : Adm D) {Cs t0 : ℝ}
    (hyp : ∀ t, t0 ≤ t → ∀ s, 0 < s → s ≤ t → tD D s ≤ Cs * tD D t)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ T in atTop, T ^ (1 / 5 - δ) ≤ D T := by
  have hδ2 : 0 < δ / 2 := by linarith
  filter_upwards [h.power_c2 hδ2, ev_const_le (max Cs 1) hδ2, eventually_ge_atTop (max t0 1)]
    with T h1 h2 hT
  have hT0 : 0 < T := by linarith [le_max_right t0 1]
  have hE0 := h.E_nonneg hT0.le
  have hEs : Estar D T ≤ max Cs 1 * tD D T := by
    refine Estar_le hT0.le fun s h0 hs => ?_
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · rw [E_zero]; exact mul_nonneg (by linarith [le_max_right Cs 1]) hE0
    · exact (hyp T ((le_max_left _ _).trans hT) s h0' hs).trans
        (by gcongr; exact le_max_left _ _)
  have h4 : (T ^ (δ / 2) * T) * T ^ (1 / 5 - δ) ≤ (T ^ (δ / 2) * T) * D T := by
    calc _ = T ^ (6 / 5 - δ / 2) := by
          nth_rewrite 2 [← Real.rpow_one T]
          rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]; congr 1; ring
      _ ≤ _ := h1
      _ ≤ _ := hEs
      _ ≤ T ^ (δ / 2) * tD D T := by gcongr
      _ = _ := by unfold tD; ring
  exact le_of_mul_le_mul_left h4 (mul_pos (Real.rpow_pos_of_pos hT0 _) hT0)

/-- Corollary 13.2(a) -/
theorem cond_a (h : Adm D) {η t0 : ℝ} (hη : 0 < η) (hyp : ∀ t, t0 ≤ t → D t ≤ t ^ (1 / 2 - η))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ T in atTop, T ^ (η - δ) ≤ D T := by
  set t1 := max t0 1 with ht1
  have ht11 : 1 ≤ t1 := le_max_right _ _
  -- it suffices to treat `κ = max (1/2 - η) 0 + small`
  have hDs : ∀ T, t1 ≤ T → Dstar D T ≤ t1 / 8 + T ^ max (1 / 2 - η) 0 := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hT1 : 1 ≤ T := by linarith
    refine csSup_le ⟨_, T, ⟨hT0, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hp : 0 < T ^ max (1 / 2 - η) 0 := Real.rpow_pos_of_pos hT0 _
    rcases le_total s t1 with hs1 | hs1
    · have := h.D_le hs.1; linarith
    · have hs11 : 1 ≤ s := by linarith
      have : D s ≤ T ^ max (1 / 2 - η) 0 :=
        calc D s ≤ s ^ (1 / 2 - η) := hyp s ((le_max_left _ _).trans hs1)
          _ ≤ s ^ max (1 / 2 - η) 0 := Real.rpow_le_rpow_of_exponent_le hs11 (le_max_left _ _)
          _ ≤ _ := Real.rpow_le_rpow (by linarith) hs.2 (le_max_right _ _)
      linarith
  have hδ2 : 0 < δ / 2 := by linarith
  by_cases hη4 : 1 / 2 ≤ η
  · -- the hypothesis contradicts the lower bound for `E*`
    exfalso
    have hmax : max (1 / 2 - η) 0 = 0 := max_eq_right (by linarith)
    have hev : ∀ᶠ T : ℝ in atTop, False := by
      filter_upwards [h.power_c1 (δ := 1 / 8) (by norm_num),
        ev_const_le (t1 / 8 + 2) (by norm_num : (0:ℝ) < 1 / 8), eventually_ge_atTop t1]
        with T h1 h2 h3
      have h4 := hDs T h3
      rw [hmax, Real.rpow_zero] at h4
      norm_num at h1 h2 h4
      linarith
    exact (hev.exists).choose_spec
  · push Not at hη4
    have hmax : max (1 / 2 - η) 0 = 1 / 2 - η := max_eq_left (by linarith)
    filter_upwards [h.power_a hδ2, ev_const_le (t1 / 8) (by linarith : 0 < 1 / 2 - η),
      ev_const_le 2 hδ2, eventually_ge_atTop t1] with T h1 h2 h3 hT
    have hT0 : 0 < T := by linarith
    have h4 := hDs T hT
    rw [hmax] at h4
    have hD0 := h.nonneg T hT0.le
    have hp : 0 < T ^ (1 / 2 - η) := Real.rpow_pos_of_pos hT0 _
    have h5 : T ^ (1 / 2 - η) * (T ^ (η - δ) * 2) ≤ T ^ (1 / 2 - η) * (D T * 2) := by
      calc _ ≤ T ^ (1 / 2 - η) * (T ^ (η - δ) * T ^ (δ / 2)) := by gcongr
        _ = T ^ (1 / 2 - δ / 2) := by
            rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]; congr 1; ring
        _ ≤ D T * Dstar D T := h1
        _ ≤ D T * (2 * T ^ (1 / 2 - η)) := by gcongr; linarith
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_left h5 hp
    linarith

end Adm
end Superdiffusion
