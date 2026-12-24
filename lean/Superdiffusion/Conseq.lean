import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Consequences of the key inequality (paper: Section 7)

Real analysis for a function `D` with `E t = t D t`, using only the properties in `Adm`.
Bochner's theorem is not needed: `E^{1/2}` is subadditive, and that is enough.
-/

open Filter Topology MeasureTheory

namespace Superdiffusion

/-- `E(t) = t D(t)` -/
def tD (D : ℝ → ℝ) (t : ℝ) : ℝ := t * D t
/-- `E^*(T) = max_{0 ≤ t ≤ T} E(t)` -/
noncomputable def Estar (D : ℝ → ℝ) (T : ℝ) : ℝ := sSup (tD D '' Set.Icc 0 T)
/-- `D^*(T) = max_{0 < t ≤ T} D(t)` -/
noncomputable def Dstar (D : ℝ → ℝ) (T : ℝ) : ℝ := sSup (D '' Set.Ioc 0 T)
/-- `G_T = exp (12 √(ln T))` -/
noncomputable def GT (T : ℝ) : ℝ := Real.exp (12 * Real.sqrt (Real.log T))

/-- What Section 7 uses about `D`: Theorem 6.1 (`key1`, `key2`), `E(t) ≤ t²/8`, continuity,
and the subadditivity of `E^{1/2}`. -/
structure Adm (D : ℝ → ℝ) : Prop where
  cont : Continuous (tD D)
  nonneg : ∀ t, 0 ≤ t → 0 ≤ D t
  quad : ∀ t, 0 ≤ t → tD D t ≤ t ^ 2 / 8
  sub : ∀ s t, 0 ≤ s → 0 ≤ t →
    Real.sqrt (tD D (s + t)) ≤ Real.sqrt (tD D s) + Real.sqrt (tD D t)
  rev : ∀ s t, 0 ≤ s → 0 ≤ t →
    Real.sqrt (tD D s) ≤ Real.sqrt (tD D (s + t)) + Real.sqrt (tD D t)
  key1 : ∀ᶠ T in atTop, T / 705 ≤ tD D T
  key2 : ∀ᶠ T in atTop, ∀ ℓ : ℕ, 44 * Real.log T ^ 2 ≤ ℓ → (ℓ : ℝ) ≤ 44 * T →
    GT T * Estar D (ℓ / 44) * Estar D T ≤ (ℓ : ℝ) ^ 3 → T ^ 2 / (65 * ℓ) ≤ tD D T

variable {D : ℝ → ℝ}

namespace Adm

lemma E_nonneg (h : Adm D) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tD D t := mul_nonneg ht (h.nonneg t ht)
lemma E_zero : tD D 0 = 0 := by simp [tD]

lemma bdd (h : Adm D) (T : ℝ) : BddAbove (tD D '' Set.Icc 0 T) :=
  (isCompact_Icc.image h.cont).bddAbove

lemma le_Estar (h : Adm D) {t T : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) : tD D t ≤ Estar D T :=
  le_csSup (h.bdd T) ⟨t, ⟨h0, h1⟩, rfl⟩

lemma Estar_le {T c : ℝ} (hT : 0 ≤ T) (hc : ∀ t, 0 ≤ t → t ≤ T → tD D t ≤ c) : Estar D T ≤ c := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; exact hc t ht.1 ht.2

lemma Estar_mono (h : Adm D) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) : Estar D S ≤ Estar D T :=
  Estar_le hS fun _ h0 h1 => h.le_Estar h0 (h1.trans hST)

lemma Estar_nonneg (h : Adm D) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ Estar D T :=
  (h.E_nonneg le_rfl).trans (h.le_Estar le_rfl hT)

lemma exists_max (h : Adm D) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t, 0 ≤ t ∧ t ≤ T ∧ tD D t = Estar D T := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT) h.cont.continuousOn
  refine ⟨t, ht.1, ht.2, le_antisymm (h.le_Estar ht.1 ht.2) (Estar_le hT fun s h0 h1 => ?_)⟩
  exact hmax ⟨h0, h1⟩

lemma D_le (h : Adm D) {t : ℝ} (ht : 0 < t) : D t ≤ t / 8 := by
  have := h.quad t ht.le
  unfold tD at this
  have h2 : t * D t ≤ t * (t / 8) := by linarith [this, (by ring : t ^ 2 / 8 = t * (t / 8))]
  exact le_of_mul_le_mul_left h2 ht

lemma bddD (h : Adm D) (T : ℝ) : BddAbove (D '' Set.Ioc 0 T) := by
  refine ⟨T / 8, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (h.D_le ht.1).trans (by linarith [ht.2])

lemma le_Dstar (h : Adm D) {t T : ℝ} (h0 : 0 < t) (h1 : t ≤ T) : D t ≤ Dstar D T :=
  le_csSup (h.bddD T) ⟨t, ⟨h0, h1⟩, rfl⟩

lemma Dstar_nonneg (h : Adm D) {T : ℝ} (hT : 0 < T) : 0 ≤ Dstar D T :=
  (h.nonneg T hT.le).trans (h.le_Dstar hT le_rfl)

lemma Estar_le_mul (h : Adm D) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    Estar D S ≤ S * Dstar D T := by
  refine Estar_le hS fun t h0 h1 => ?_
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · rw [E_zero]
    rcases eq_or_lt_of_le hS with rfl | hS'
    · simp
    · exact mul_nonneg hS (h.Dstar_nonneg (hS'.trans_le hST))
  · have := h.le_Dstar h0' (h1.trans hST)
    have h2 := h.Dstar_nonneg (h0'.trans_le (h1.trans hST))
    have h3 := h.nonneg t h0
    unfold tD; gcongr

/-- `(a+b)² ≤ 2a²+2b²` form of the reversed triangle inequality -/
lemma E_le_two (h : Adm D) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tD D s ≤ 2 * tD D (s + t) + 2 * tD D t := by
  have h1 := h.rev s t hs ht
  have a := Real.sq_sqrt (h.E_nonneg hs)
  have b := Real.sq_sqrt (h.E_nonneg (add_nonneg hs ht))
  have c := Real.sq_sqrt (h.E_nonneg ht)
  have a0 := Real.sqrt_nonneg (tD D s)
  have h2 := pow_le_pow_left₀ a0 h1 2
  nlinarith [sq_nonneg (Real.sqrt (tD D (s + t)) - Real.sqrt (tD D t))]

lemma E_add_le (h : Adm D) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tD D (s + t) ≤ 2 * tD D s + 2 * tD D t := by
  have h1 := h.sub s t hs ht
  have a := Real.sq_sqrt (h.E_nonneg hs)
  have b := Real.sq_sqrt (h.E_nonneg (add_nonneg hs ht))
  have c := Real.sq_sqrt (h.E_nonneg ht)
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  nlinarith [sq_nonneg (Real.sqrt (tD D s) - Real.sqrt (tD D t))]

/-- `p(t'), t' = nZ+σ` : iterated subadditivity -/
lemma sqrt_nat_mul (h : Adm D) {Z : ℝ} (hZ : 0 ≤ Z) (n : ℕ) :
    Real.sqrt (tD D (n * Z)) ≤ n * Real.sqrt (tD D Z) := by
  induction n with
  | zero => simp [tD]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * Z = n * Z + Z := by push_cast; ring
    rw [e]
    refine (h.sub _ _ (by positivity) hZ).trans ?_
    push_cast; linarith

/-- `E*(t) ≤ 4 (t/Z)² E*(Z)` for `t ≥ Z` -/
lemma Estar_scale (h : Adm D) {t Z : ℝ} (hZ : 0 < Z) (hZt : Z ≤ t) :
    Estar D t ≤ 4 * (t / Z) ^ 2 * Estar D Z := by
  have hEZ := h.Estar_nonneg hZ.le
  refine Estar_le (hZ.le.trans hZt) fun u h0 h1 => ?_
  set n := ⌊u / Z⌋₊ with hn
  set σ := u - n * Z with hσ
  have hn1 : (n : ℝ) * Z ≤ u := by
    have := Nat.floor_le (div_nonneg h0 hZ.le); rwa [← hn, le_div_iff₀ hZ] at this
  have hn2 : u < (n + 1) * Z := by
    have := Nat.lt_floor_add_one (u / Z); rwa [← hn, div_lt_iff₀ hZ] at this
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have hσ1 : σ ≤ Z := by rw [hσ]; linarith
  have e : u = n * Z + σ := by rw [hσ]; ring
  have p1 := h.sub (n * Z) σ (by positivity) hσ0
  have p2 := h.sqrt_nat_mul hZ.le n
  have p3 := Real.sqrt_le_sqrt (h.le_Estar hZ.le le_rfl)
  have p4 := Real.sqrt_le_sqrt (h.le_Estar hσ0 hσ1)
  rw [← e] at p1
  have hr : (1 : ℝ) ≤ t / Z := by rw [le_div_iff₀ hZ]; linarith
  have hnr : (n : ℝ) ≤ t / Z := by rw [le_div_iff₀ hZ]; linarith
  have p5 : Real.sqrt (tD D u) ≤ 2 * (t / Z) * Real.sqrt (Estar D Z) := by
    have s0 := Real.sqrt_nonneg (Estar D Z)
    have : (n : ℝ) * Real.sqrt (tD D Z) ≤ (t / Z) * Real.sqrt (Estar D Z) := by gcongr
    nlinarith
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) p5 2
  rw [Real.sq_sqrt (h.E_nonneg h0), mul_pow, Real.sq_sqrt hEZ] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- `E*(t) ≤ 2 E*(Z) + 2 (t/Z)² E(Z)` -/
lemma Estar_scale' (h : Adm D) {t Z : ℝ} (hZ : 0 < Z) (ht : 0 ≤ t) :
    Estar D t ≤ 2 * Estar D Z + 2 * (t / Z) ^ 2 * tD D Z := by
  refine Estar_le ht fun u h0 h1 => ?_
  set n := ⌊u / Z⌋₊ with hn
  set σ := u - n * Z with hσ
  have hn1 : (n : ℝ) * Z ≤ u := by
    have := Nat.floor_le (div_nonneg h0 hZ.le); rwa [← hn, le_div_iff₀ hZ] at this
  have hn2 : u < (n + 1) * Z := by
    have := Nat.lt_floor_add_one (u / Z); rwa [← hn, div_lt_iff₀ hZ] at this
  have hσ0 : 0 ≤ σ := by rw [hσ]; linarith
  have hσ1 : σ ≤ Z := by rw [hσ]; linarith
  have e : u = n * Z + σ := by rw [hσ]; ring
  have p1 := h.E_add_le (s := n * Z) (t := σ) (by positivity) hσ0
  rw [← e] at p1
  have p2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h.sqrt_nat_mul hZ.le n) 2
  rw [Real.sq_sqrt (h.E_nonneg (by positivity)), mul_pow, Real.sq_sqrt (h.E_nonneg hZ.le)] at p2
  have hnr : (n : ℝ) ≤ t / Z := by rw [le_div_iff₀ hZ]; linarith
  have p3 : (n : ℝ) ^ 2 * tD D Z ≤ (t / Z) ^ 2 * tD D Z := by
    have := h.E_nonneg hZ.le; gcongr
  linarith [h.le_Estar hσ0 hσ1]

/-- `∫_T^{2T} E ≥ (T/32) E*(T)`, from subadditivity alone (paper: Lemma 2.4) -/
theorem avg (h : Adm D) {T : ℝ} (hT : 0 < T) :
    T / 32 * Estar D T ≤ ∫ t in T..(2 * T), tD D t := by
  set I := ∫ t in T..(2 * T), tD D t with hI
  have ii : ∀ a b, IntervalIntegrable (tD D) volume a b := fun a b => h.cont.intervalIntegrable a b
  have part : ∀ a b, T ≤ a → a ≤ b → b ≤ 2 * T → ∫ t in a..b, tD D t ≤ I := fun a b h1 h2 h3 => by
    refine intervalIntegral.integral_mono_interval h1 h2 h3 ?_ (ii _ _)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    exact h.E_nonneg (hT.le.trans ht.1.le)
  have small : ∀ τ, 0 ≤ τ → τ ≤ T / 2 → T / 8 * tD D τ ≤ I := by
    intro τ h0 h1
    have hc : Continuous fun t => tD D (τ + t) := h.cont.comp (continuous_const.add continuous_id)
    have m := intervalIntegral.integral_mono_on (a := T) (b := 2 * T - τ) (μ := volume)
      (f := fun _ => tD D τ) (g := fun t => 2 * tD D (τ + t) + 2 * tD D t) (by linarith)
      (by simp) (((hc.const_mul 2).add (h.cont.const_mul 2)).intervalIntegrable _ _)
      (fun t ht => h.E_le_two h0 (hT.le.trans ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add
      ((hc.const_mul 2).intervalIntegrable _ _) ((h.cont.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun t => tD D t) τ] at m
    have p1 := part (τ + T) (τ + (2 * T - τ)) (by linarith) (by linarith) (by linarith)
    have p2 := part T (2 * T - τ) le_rfl (by linarith) (by linarith)
    have hE := h.E_nonneg h0
    nlinarith
  obtain ⟨τ, h0, h1, h2⟩ := h.exists_max hT.le
  rw [← h2]
  have s1 := small (τ / 2) (by linarith) (by linarith)
  have s2 := h.E_add_le (s := τ / 2) (t := τ / 2) (by linarith) (by linarith)
  rw [add_halves] at s2
  nlinarith

end Adm

/-! ### Slowly growing factors -/

lemma exp_sqrt_le (C a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, C * Real.exp (a * Real.sqrt (Real.log T)) ≤ T ^ ε := by
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  set a' := max a 0 with ha'
  have ha0 : 0 ≤ a' := le_max_right _ _
  set L0 := max ((2 * a' / ε) ^ 2) (max (2 * Real.log C' / ε) 1) with hL0
  filter_upwards [eventually_ge_atTop (Real.exp L0)] with T hT
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  set L := Real.log T with hL
  have hL1 : L0 ≤ L := by rw [hL, Real.le_log_iff_exp_le hT0]; exact hT
  have h1 : (2 * a' / ε) ^ 2 ≤ L := (le_max_left _ _).trans hL1
  have h2 : 2 * Real.log C' / ε ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL1
  have h3 : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 1).trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans hL1)
  have h4 : 2 * a' / ε ≤ Real.sqrt L := Real.le_sqrt_of_sq_le h1
  have h5 : a' * Real.sqrt L ≤ ε / 2 * L := by
    have hs := Real.mul_self_sqrt h3
    have hs0 := Real.sqrt_nonneg L
    rw [div_le_iff₀ hε] at h4
    nlinarith
  have h6 : Real.log C' ≤ ε / 2 * L := by rw [div_le_iff₀ hε] at h2; linarith
  rw [Real.rpow_def_of_pos hT0]
  calc C * Real.exp (a * Real.sqrt L) ≤ C' * Real.exp (a' * Real.sqrt L) := by
        have := le_max_left C 1; have := le_max_left a 0
        gcongr
    _ = Real.exp (Real.log C' + a' * Real.sqrt L) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ Real.exp (L * ε) := Real.exp_le_exp.2 (by linarith)

lemma GT_pos (T : ℝ) : 0 < GT T := Real.exp_pos _
lemma one_le_GT (T : ℝ) : 1 ≤ GT T :=
  Real.one_le_exp (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

lemma log_sq_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 44 * Real.log T ^ 2 ≤ c * T ^ ε := by
  -- `L² ≤ 24 e^{√L}`-type bound through `x⁴ ≤ 24 eˣ`
  filter_upwards [exp_sqrt_le (44 * 24 / c) 1 hε, eventually_ge_atTop (1 : ℝ)] with T h1 hT
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  have h2 : Real.sqrt (Real.log T) ^ 4 / (4 : ℕ).factorial ≤ Real.exp (Real.sqrt (Real.log T)) :=
    Real.pow_div_factorial_le_exp _ (Real.sqrt_nonneg _) 4
  have h3 : Real.sqrt (Real.log T) ^ 4 = Real.log T ^ 2 := by
    have := Real.sq_sqrt hL
    calc _ = (Real.sqrt (Real.log T) ^ 2) ^ 2 := by ring
      _ = _ := by rw [this]
  rw [h3] at h2
  have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4, div_le_iff₀ (by norm_num)] at h2
  rw [one_mul, div_mul_eq_mul_div, div_le_iff₀ hc] at h1
  linarith

namespace Adm

/-- the bound for `E(T) E*(T)^(2/3)` in multiplicative form -/
lemma b_raw (h : Adm D) : ∀ᶠ T in atTop,
    T ^ 2 ≤ 130 * (GT T * Estar D T ^ 2) ^ (1 / 3 : ℝ) * tD D T := by
  have hsm : ∀ᶠ T : ℝ in atTop, 44 * Real.log T ^ 2 ≤ (1 / 705 : ℝ) * T ^ (2 / 3 : ℝ) :=
    log_sq_le (by norm_num) (by norm_num)
  filter_upwards [h.key1, h.key2, hsm, eventually_ge_atTop (705 : ℝ)] with T k1 k2 h1 hT
  have hT0 : 0 < T := by linarith
  have hEs : T / 705 ≤ Estar D T := k1.trans (h.le_Estar hT0.le le_rfl)
  have hEs0 : 0 < Estar D T := lt_of_lt_of_le (by positivity) hEs
  have hG := one_le_GT T
  set X := GT T * Estar D T ^ 2 with hX
  have hX0 : 0 < X := by positivity
  set L := X ^ (1 / 3 : ℝ) with hL
  have hL0 : 0 < L := by positivity
  have hL3 : L ^ 3 = X := by
    rw [hL, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hL1 : (1 / 705 : ℝ) * T ^ (2 / 3 : ℝ) ≤ L := by
    have h2 : ((1 / 705 : ℝ) * T ^ (2 / 3 : ℝ)) ^ 3 ≤ L ^ 3 := by
      rw [hL3, mul_pow]
      have e : (T ^ (2 / 3 : ℝ)) ^ 3 = T ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_natCast]; norm_num
      rw [e]
      calc (1 / 705 : ℝ) ^ 3 * T ^ 2 ≤ (1 / 705 : ℝ) ^ 2 * T ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg T)
        _ = 1 * (T / 705) ^ 2 := by ring
        _ ≤ GT T * Estar D T ^ 2 := by gcongr
    exact le_of_pow_le_pow_left₀ (by norm_num) hL0.le h2
  have hL2 : 1 ≤ L := by
    have h2 : (1 : ℝ) ^ 3 ≤ L ^ 3 := by
      rw [hL3, one_pow, hX]
      have : 1 ≤ Estar D T := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) hEs
      nlinarith [pow_le_pow_left₀ zero_le_one this 2]
    exact le_of_pow_le_pow_left₀ (by norm_num) hL0.le h2
  set ℓ := ⌈L⌉₊ with hℓ
  have l1 : L ≤ ℓ := Nat.le_ceil _
  have l2 : (ℓ : ℝ) ≤ 2 * L := by linarith [(Nat.ceil_lt_add_one hL0.le).le]
  have goal : T ^ 2 / (130 * L) ≤ tD D T := by
    by_cases hc : (ℓ : ℝ) ≤ 44 * T
    · have := k2 ℓ (h1.trans (hL1.trans l1)) hc (by
        calc _ ≤ GT T * Estar D T * Estar D T := by
              have := h.Estar_mono (S := (ℓ : ℝ) / 44) (T := T) (by positivity) (by linarith)
              gcongr
          _ = L ^ 3 := by rw [hL3, hX]; ring
          _ ≤ _ := by gcongr)
      refine le_trans ?_ this
      have hℓ0 : (0 : ℝ) < ℓ := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg T, mul_le_mul_of_nonneg_left l2 (sq_nonneg T)]
    · push Not at hc
      refine le_trans ?_ k1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  rw [div_le_iff₀ (by positivity)] at goal
  linarith

/-- the bound for `D(T) D*(T)` in multiplicative form -/
lemma a_raw (h : Adm D) : ∀ᶠ T in atTop,
    Real.sqrt T ≤ 130 * GT T * Dstar D T * D T := by
  have hsm : ∀ᶠ T : ℝ in atTop, 44 * Real.log T ^ 2 ≤ (1 / 705 : ℝ) * T ^ (1 / 2 : ℝ) :=
    log_sq_le (by norm_num) (by norm_num)
  filter_upwards [h.key1, h.key2, hsm, eventually_ge_atTop ((705 : ℝ) ^ 2)] with T k1 k2 h1 hT
  have hT0 : 0 < T := by linarith [(by norm_num : (0:ℝ) < 705 ^ 2)]
  have hs := Real.mul_self_sqrt hT0.le
  have hs0 : 705 ≤ Real.sqrt T := Real.le_sqrt_of_sq_le hT
  rw [← Real.sqrt_eq_rpow] at h1
  have hD : 1 / 705 ≤ D T := by
    have : T * (1 / 705) ≤ T * D T := by unfold tD at k1; linarith
    exact le_of_mul_le_mul_left this hT0
  have hDs : 1 / 705 ≤ Dstar D T := hD.trans (h.le_Dstar hT0 le_rfl)
  have hDs0 : 0 < Dstar D T := lt_of_lt_of_le (by norm_num) hDs
  have hG := one_le_GT T
  set L := GT T * Dstar D T * Real.sqrt T with hL
  have hL1 : 1 / 705 * Real.sqrt T ≤ L := by
    calc 1 / 705 * Real.sqrt T = 1 * (1 / 705) * Real.sqrt T := by ring
      _ ≤ L := by rw [hL]; gcongr
  have hL2 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  set ℓ := ⌈L⌉₊ with hℓ
  have l1 : L ≤ ℓ := Nat.le_ceil _
  have l2 : (ℓ : ℝ) ≤ 2 * L := by linarith [(Nat.ceil_lt_add_one hL0.le).le]
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have goal : T ^ 2 / (130 * L) ≤ tD D T := by
    by_cases hc : (ℓ : ℝ) ≤ 44 * T
    · have := k2 ℓ (h1.trans (hL1.trans l1)) hc (by
        have e1 : Estar D (ℓ / 44) ≤ ℓ * Dstar D T := by
          refine (h.Estar_le_mul (S := (ℓ : ℝ) / 44) (T := T) (by positivity) (by linarith)).trans ?_
          gcongr; linarith
        have e2 := h.Estar_le_mul hT0.le (le_refl T)
        have e3 := h.Estar_nonneg hT0.le
        calc _ ≤ GT T * (ℓ * Dstar D T) * (T * Dstar D T) := by gcongr
          _ = ℓ * (GT T * Dstar D T ^ 2 * T) := by ring
          _ ≤ ℓ * (L ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hℓ0.le
              have : L ^ 2 = GT T * (GT T * Dstar D T ^ 2 * T) := by
                rw [hL, mul_pow, Real.sq_sqrt hT0.le]; ring
              rw [this]
              exact le_mul_of_one_le_left (by positivity) hG
          _ ≤ ℓ * (ℓ : ℝ) ^ 2 := by gcongr
          _ = _ := by ring)
      refine le_trans ?_ this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg T, mul_le_mul_of_nonneg_left l2 (sq_nonneg T)]
    · push Not at hc
      refine le_trans ?_ k1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  rw [div_le_iff₀ (by positivity)] at goal
  have h3 : T * (Real.sqrt T * Real.sqrt T) ≤ T * (130 * GT T * Dstar D T * D T * Real.sqrt T) := by
    calc _ = T ^ 2 := by rw [hs]; ring
      _ ≤ _ := goal
      _ = _ := by rw [tD, hL]; ring
  have h4 := le_of_mul_le_mul_left h3 hT0
  exact le_of_mul_le_mul_right h4 (by linarith)

/-- Theorem 1.2: the product `D(T) D*(T)` -/
theorem power_a (h : Adm D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, T ^ (1 / 2 - δ) ≤ D T * Dstar D T := by
  filter_upwards [h.a_raw, exp_sqrt_le 130 12 hδ, eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT
  have hDD : 0 ≤ D T * Dstar D T := mul_nonneg (h.nonneg T hT.le) (h.Dstar_nonneg hT)
  rw [Real.rpow_sub hT, div_le_iff₀ (by positivity), ← Real.sqrt_eq_rpow]
  calc _ ≤ _ := h1
    _ = (D T * Dstar D T) * (130 * GT T) := by ring
    _ ≤ _ := by gcongr; exact h2

/-- Theorem 1.2: the product `E(T) E*(T)^(2/3)` -/
theorem power_b (h : Adm D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, T ^ (2 - δ) ≤ tD D T * Estar D T ^ (2 / 3 : ℝ) := by
  filter_upwards [h.b_raw, exp_sqrt_le 130 4 hδ, eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT
  have hE := h.E_nonneg hT.le
  have hEs := h.Estar_nonneg hT.le
  rw [Real.rpow_sub hT, div_le_iff₀ (by positivity)]
  have e1 : (GT T * Estar D T ^ 2) ^ (1 / 3 : ℝ)
      = Real.exp (4 * Real.sqrt (Real.log T)) * Estar D T ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (GT_pos T).le (by positivity), GT, ← Real.exp_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul hEs]
    congr 2
    · ring
    · norm_num
  rw [e1] at h1
  have e2 : T ^ (2 : ℝ) = T ^ 2 := by norm_cast
  rw [e2]
  calc _ ≤ _ := h1
    _ = (tD D T * Estar D T ^ (2 / 3 : ℝ)) * (130 * Real.exp (4 * Real.sqrt (Real.log T))) := by ring
    _ ≤ _ := by gcongr

/-- Theorem 1.2: the lower bound for `D*` -/
theorem power_c1 (h : Adm D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, T ^ (1 / 4 - δ) ≤ Dstar D T := by
  filter_upwards [h.power_a (δ := 2 * δ) (by linarith), eventually_gt_atTop (0 : ℝ)] with T h1 hT
  have h0 := h.Dstar_nonneg hT
  have h2 : (T ^ (1 / 4 - δ)) ^ 2 ≤ Dstar D T ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    calc _ = T ^ (1 / 2 - 2 * δ) := by congr 1; push_cast; ring
      _ ≤ D T * Dstar D T := h1
      _ ≤ Dstar D T * Dstar D T := by gcongr; exact h.le_Dstar hT le_rfl
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) h0 h2

/-- Theorem 1.2: the lower bound for `E*` -/
theorem power_c2 (h : Adm D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, T ^ (6 / 5 - δ) ≤ Estar D T := by
  filter_upwards [h.power_b (δ := 5 / 3 * δ) (by linarith), eventually_gt_atTop (0 : ℝ)]
    with T h1 hT
  have h0 := h.Estar_nonneg hT.le
  have h2 : T ^ (2 - 5 / 3 * δ) ≤ Estar D T ^ (5 / 3 : ℝ) := by
    refine h1.trans ?_
    rcases eq_or_lt_of_le h0 with h00 | h00
    · rw [← h00, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
    calc _ ≤ Estar D T * Estar D T ^ (2 / 3 : ℝ) := by gcongr; exact h.le_Estar hT.le le_rfl
      _ = _ := by
        nth_rewrite 1 [← Real.rpow_one (Estar D T)]
        rw [← Real.rpow_add h00]; norm_num
  have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0:ℝ) ≤ 3 / 5)
  rw [← Real.rpow_mul hT.le, ← Real.rpow_mul h0] at h3
  norm_num at h3
  convert h3 using 2
  ring


/-! ### Averages -/

lemma contOn (h : Adm D) {a b : ℝ} (ha : 0 < a) : ContinuousOn D (Set.Icc a b) := by
  have : Set.EqOn D (fun t => tD D t / t) (Set.Icc a b) := fun t ht => by
    have : t ≠ 0 := (ha.trans_le ht.1).ne'
    simp only [tD]; field_simp
  refine ContinuousOn.congr ?_ this
  exact h.cont.continuousOn.div continuousOn_id fun t ht => (ha.trans_le ht.1).ne'

/-- Theorem 1.2: the average over `[T, 2T]` -/
theorem power_d (h : Adm D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, T ^ (1 / 5 - δ) ≤ 1 / T * ∫ t in T..(2 * T), D t := by
  have hδ2 : 0 < δ / 2 := by linarith
  filter_upwards [h.power_c2 hδ2, exp_sqrt_le 64 0 hδ2, eventually_gt_atTop (0 : ℝ)]
    with T h1 h2 hT
  rw [zero_mul, Real.exp_zero, mul_one] at h2
  have hav := h.avg hT
  have hle : T ≤ 2 * T := by linarith
  have hiD : IntervalIntegrable D volume T (2 * T) :=
    ContinuousOn.intervalIntegrable_of_Icc hle (h.contOn hT)
  have hm : ∫ t in T..(2 * T), tD D t ≤ ∫ t in T..(2 * T), 2 * T * D t := by
    refine intervalIntegral.integral_mono_on hle (h.cont.intervalIntegrable _ _)
      (hiD.const_mul _) fun t ht => ?_
    have := h.nonneg t (hT.le.trans ht.1)
    unfold tD; gcongr; exact ht.2
  rw [intervalIntegral.integral_const_mul] at hm
  have h3 : T ^ (6 / 5 - δ / 2) * T / 32 ≤ 2 * T * ∫ t in T..(2 * T), D t := by
    calc _ = T / 32 * T ^ (6 / 5 - δ / 2) := by ring
      _ ≤ T / 32 * Estar D T := by gcongr
      _ ≤ _ := hav.trans hm
  have h4 : T ^ (1 / 5 - δ) * T * 64 ≤ T ^ (6 / 5 - δ / 2) := by
    have e : T ^ (6 / 5 - δ / 2) = T ^ (1 / 5 - δ) * T * T ^ (δ / 2) := by
      nth_rewrite 3 [← Real.rpow_one T]
      rw [← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
    rw [e]; gcongr
  rw [one_div_mul_eq_div, le_div_iff₀ hT]
  have h5 : T * (T ^ (1 / 5 - δ) * T) ≤ T * ∫ t in T..(2 * T), D t := by nlinarith
  exact le_of_mul_le_mul_left h5 hT

/-- the Laplace integrand is integrable -/
lemma laplace_integrable (h : Adm D) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => Real.exp (-t / T) * (t * D t)) (Set.Ioi 0) := by
  have hc : Continuous fun t => Real.exp (-t / T) * (t * D t) :=
    (Real.continuous_exp.comp (continuous_neg.div_const T)).mul h.cont
  refine integrable_of_isBigO_exp_neg (b := 1 / (2 * T)) (by positivity) hc.continuousOn ?_
  -- `t²/8 e^{-t/T} ≤ C e^{-t/(2T)}`
  refine Asymptotics.IsBigO.of_bound (T ^ 2) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h1 := h.quad t ht
  have h0 := h.E_nonneg ht
  unfold tD at h0 h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.exp_pos _).le]
  have h2 := Real.pow_div_factorial_le_exp (t / (2 * T)) (by positivity) 2
  have h3 : t ^ 2 ≤ 8 * T ^ 2 * Real.exp (t / (2 * T)) := by
    have e : (t / (2 * T)) ^ 2 / ((2 : ℕ).factorial : ℝ) = t ^ 2 / (8 * T ^ 2) := by
      norm_num [Nat.factorial]; field_simp; norm_num
    rw [e, div_le_iff₀ (by positivity)] at h2; linarith
  have e2 : Real.exp (-t / T) * Real.exp (t / (2 * T)) = Real.exp (-(1 / (2 * T)) * t) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc _ ≤ Real.exp (-t / T) * (8 * T ^ 2 * Real.exp (t / (2 * T)) / 8) := by
        gcongr; linarith
    _ = T ^ 2 * (Real.exp (-t / T) * Real.exp (t / (2 * T))) := by ring
    _ = _ := by rw [e2]

/-- Theorem 1.2: the Laplace transform -/
theorem power_lap (h : Adm D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, T ^ (2 + 1 / 5 - δ) ≤ ∫ t in Set.Ioi 0, Real.exp (-t / T) * (t * D t) := by
  have hδ2 : 0 < δ / 2 := by linarith
  filter_upwards [h.power_c2 hδ2, exp_sqrt_le (32 * Real.exp 2) 0 hδ2,
    eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT
  rw [zero_mul, Real.exp_zero, mul_one] at h2
  have hav := h.avg hT
  have hle : T ≤ 2 * T := by linarith
  have hint := h.laplace_integrable hT
  have hsub : Set.Ioc T (2 * T) ⊆ Set.Ioi 0 := fun t ht => hT.trans ht.1
  have s1 : ∫ t in Set.Ioc T (2 * T), Real.exp (-t / T) * (t * D t)
      ≤ ∫ t in Set.Ioi 0, Real.exp (-t / T) * (t * D t) := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact mul_nonneg (Real.exp_pos _).le (h.E_nonneg (le_of_lt ht))
  have s2 : Real.exp (-2) * ∫ t in T..(2 * T), tD D t
      ≤ ∫ t in Set.Ioc T (2 * T), Real.exp (-t / T) * (t * D t) := by
    rw [intervalIntegral.integral_of_le hle, ← integral_const_mul]
    refine setIntegral_mono_on ?_ (hint.mono_set hsub) measurableSet_Ioc fun t ht => ?_
    · exact ((h.cont.const_mul _).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (h.E_nonneg (hT.le.trans ht.1.le))
      rw [le_div_iff₀ hT]; linarith [ht.2]
  refine le_trans ?_ (s2.trans s1)
  have e : T ^ (2 + 1 / 5 - δ) * T ^ (δ / 2) = T * T ^ (6 / 5 - δ / 2) := by
    nth_rewrite 3 [← Real.rpow_one T]
    rw [← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
  have h3 : T ^ (2 + 1 / 5 - δ) * (32 * Real.exp 2) ≤ T * Estar D T := by
    calc _ ≤ T ^ (2 + 1 / 5 - δ) * T ^ (δ / 2) := by gcongr
      _ = _ := e
      _ ≤ _ := by gcongr
  have h4 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
  calc T ^ (2 + 1 / 5 - δ) = Real.exp (-2) * (T ^ (2 + 1 / 5 - δ) * (32 * Real.exp 2) / 32) := by
        linear_combination (-(T ^ (2 + 1 / 5 - δ))) * h4
    _ ≤ Real.exp (-2) * (T * Estar D T / 32) := by gcongr
    _ ≤ _ := by
        have : T * Estar D T / 32 = T / 32 * Estar D T := by ring
        rw [this]; gcongr

/-- Theorem 1.2: last statement -/
theorem power_exists (h : Adm D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∃ t, T ≤ t ∧ t ≤ 2 * T ∧ 1 / 2 * t ^ (1 / 5 - δ) ≤ D t := by
  filter_upwards [h.power_d hδ, eventually_ge_atTop (1 : ℝ)] with T h1 hT1
  have hT : 0 < T := by linarith
  have hle : T ≤ 2 * T := by linarith
  by_contra hcon
  push Not at hcon
  have hiD : IntervalIntegrable D volume T (2 * T) :=
    ContinuousOn.intervalIntegrable_of_Icc hle (h.contOn hT)
  -- `½ t^a ≤ T^a` on `[T, 2T]`
  have hb : ∀ t ∈ Set.Icc T (2 * T), 1 / 2 * t ^ (1 / 5 - δ) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) / 2
      * T ^ (1 / 5 - δ) := by
    intro t ht
    have ht0 : 0 < t := hT.trans_le ht.1
    have : t ^ (1 / 5 - δ) ≤ (2 : ℝ) ^ (1 / 5 : ℝ) * T ^ (1 / 5 - δ) := by
      have e : t = (t / T) * T := by field_simp
      nth_rewrite 1 [e]
      rw [Real.mul_rpow (by positivity) hT.le]
      gcongr
      have g1 : 1 ≤ t / T := by rw [le_div_iff₀ hT]; linarith [ht.1]
      have g2 : t / T ≤ 2 := by rw [div_le_iff₀ hT]; exact ht.2
      calc (t / T) ^ (1 / 5 - δ) ≤ (t / T) ^ (1 / 5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le g1 (by linarith)
        _ ≤ _ := by gcongr
    linarith
  have h2 : (2 : ℝ) ^ (1 / 5 : ℝ) < 2 := by
    calc (2 : ℝ) ^ (1 / 5 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hm := intervalIntegral.integral_mono_on (a := T) (b := 2 * T) (μ := volume)
    (g := fun _ => (2 : ℝ) ^ (1 / 5 : ℝ) / 2 * T ^ (1 / 5 - δ)) hle hiD (by simp)
    (fun t ht => (hcon t ht.1 ht.2).le.trans (hb t ht))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hp : 0 < T ^ (1 / 5 - δ) := Real.rpow_pos_of_pos hT _
  rw [one_div_mul_eq_div, le_div_iff₀ hT] at h1
  nlinarith [mul_pos hp hT]

end Adm
end Superdiffusion
