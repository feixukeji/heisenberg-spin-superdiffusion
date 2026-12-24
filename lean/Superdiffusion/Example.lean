import Superdiffusion.Conseq
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The example of Proposition 13.6

A positive-definite `C` for which the second part of Theorem 6.1 and `D(t) ≥ (1/5) ln t` hold
although `D(T_j) ≤ 3 ln T_j` along a sequence `T_j → ∞`.
-/

open Filter Topology

namespace Superdiffusion

/-- `T_j = 16^{2^j}`, so `T_0 = 16` and `T_{j+1} = T_j²` -/
def Tj (j : ℕ) : ℕ := 16 ^ 2 ^ j
/-- `m_j = T_j^{-1/2} ln T_j` -/
noncomputable def mj (j : ℕ) : ℝ := Real.log (Tj j) / Real.sqrt (Tj j)
/-- `ω_j = 2π/T_j` -/
noncomputable def ωj (j : ℕ) : ℝ := 2 * Real.pi / Tj j
/-- `C(s) = ∑ m_j cos(ω_j s)` -/
noncomputable def exC (s : ℝ) : ℝ := ∑' j, mj j * Real.cos (ωj j * s)
/-- `E(t) = ∑ (2 m_j/ω_j²)(1 - cos ω_j t)` -/
noncomputable def exE (t : ℝ) : ℝ := ∑' j, 2 * mj j / ωj j ^ 2 * (1 - Real.cos (ωj j * t))
/-- `D(t) = E(t)/t` -/
noncomputable def exD (t : ℝ) : ℝ := exE t / t

lemma Tj_succ (j : ℕ) : Tj (j + 1) = Tj j ^ 2 := by
  unfold Tj; rw [pow_succ 2 j, pow_mul]
lemma Tj_ge (j : ℕ) : 16 ≤ Tj j := by
  unfold Tj; calc 16 = 16 ^ 1 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
lemma Tj_pos (j : ℕ) : (0 : ℝ) < Tj j := by exact_mod_cast (by have := Tj_ge j; omega : 0 < Tj j)
lemma Tj_dvd {i j : ℕ} (h : i ≤ j) : Tj i ∣ Tj j := by
  unfold Tj; exact pow_dvd_pow _ (Nat.pow_le_pow_right (by norm_num) h)
attribute [local irreducible] Tj

lemma ωj_pos (j : ℕ) : 0 < ωj j := div_pos (by positivity) (Tj_pos j)
lemma log_Tj_pos (j : ℕ) : 1 < Real.log (Tj j) := by
  have h : (16 : ℝ) ≤ Tj j := by exact_mod_cast Tj_ge j
  rw [Real.lt_log_iff_exp_lt (Tj_pos j)]
  linarith [Real.exp_one_lt_three]
lemma mj_pos (j : ℕ) : 0 < mj j :=
  div_pos (by linarith [log_Tj_pos j]) (Real.sqrt_pos.2 (Tj_pos j))

lemma mj_succ (j : ℕ) : mj (j + 1) = 2 * Real.log (Tj j) / Tj j := by
  rw [mj, Tj_succ]; push_cast
  rw [Real.log_pow, Real.sqrt_sq (Tj_pos j).le]; push_cast; rfl

lemma mj_succ_succ (j : ℕ) : mj (j + 2) = 4 * Real.log (Tj j) / (Tj j : ℝ) ^ 2 := by
  rw [mj_succ, Tj_succ]; push_cast; rw [Real.log_pow]; push_cast; ring

lemma mj_sq (j : ℕ) : mj j ^ 2 * Tj j = Real.log (Tj j) ^ 2 := by
  have := Tj_pos j
  rw [mj, div_pow, Real.sq_sqrt this.le]; field_simp

lemma mj_ratio (j : ℕ) : mj (j + 2) ≤ mj (j + 1) * (1 / 8) := by
  rw [mj_succ_succ, mj_succ]
  have h : (16 : ℝ) ≤ Tj j := by exact_mod_cast Tj_ge j
  have hl := log_Tj_pos j
  have h0 := Tj_pos j
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) h0]
  nlinarith [mul_pos (by linarith : 0 < Real.log (Tj j)) h0]

lemma mj_geom (j k : ℕ) : mj (j + 1 + k) ≤ mj (j + 1) * (1 / 8) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mj_ratio (j + k)
    rw [show j + 1 + (k + 1) = j + k + 2 by ring]
    rw [show j + 1 + k = j + k + 1 by ring] at ih
    calc _ ≤ _ := h
      _ ≤ mj (j + 1) * (1 / 8) ^ k * (1 / 8) := by gcongr
      _ = _ := by ring

lemma summable_mj : Summable mj := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => (mj_pos _).le) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left (mj 1))
  have := mj_geom 0 k
  rwa [zero_add, add_comm] at this

/-- each term of `E` lies between `0` and `m_j t²` -/
lemma term_nonneg (j : ℕ) (t : ℝ) : 0 ≤ 2 * mj j / ωj j ^ 2 * (1 - Real.cos (ωj j * t)) := by
  have := mj_pos j; have := ωj_pos j; have := Real.cos_le_one (ωj j * t)
  exact mul_nonneg (by positivity) (by linarith)
lemma term_le (j : ℕ) (t : ℝ) :
    2 * mj j / ωj j ^ 2 * (1 - Real.cos (ωj j * t)) ≤ mj j * t ^ 2 := by
  have h1 := mj_pos j; have h2 := ωj_pos j
  have h3 := Real.one_sub_sq_div_two_le_cos (x := ωj j * t)
  calc _ ≤ 2 * mj j / ωj j ^ 2 * ((ωj j * t) ^ 2 / 2) := by gcongr; linarith
    _ = _ := by field_simp
lemma summable_term (t : ℝ) :
    Summable fun j => 2 * mj j / ωj j ^ 2 * (1 - Real.cos (ωj j * t)) :=
  Summable.of_nonneg_of_le (fun j => term_nonneg j t) (fun j => term_le j t)
    (summable_mj.mul_right (t ^ 2))
lemma exE_ge_term (j : ℕ) (t : ℝ) :
    2 * mj j / ωj j ^ 2 * (1 - Real.cos (ωj j * t)) ≤ exE t :=
  (summable_term t).le_tsum j fun i _ => term_nonneg i t
lemma exE_nonneg (t : ℝ) : 0 ≤ exE t := tsum_nonneg fun j => term_nonneg j t
lemma exE_le (t : ℝ) : exE t ≤ (∑' j, mj j) * t ^ 2 := by
  rw [← tsum_mul_right]
  exact (summable_term t).tsum_le_tsum (fun j => term_le j t) (summable_mj.mul_right _)

lemma pi_sq_lt : Real.pi ^ 2 < 9.87 := by
  have := Real.pi_lt_d4; have := Real.pi_pos; nlinarith

/-- lower bound for `E` before half a period -/
lemma line1 (i : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Tj i / 2) :
    0.4 * mj i * t ^ 2 ≤ exE t := by
  refine le_trans ?_ (exE_ge_term i t)
  have hm := mj_pos i; have hw := ωj_pos i; have hT := Tj_pos i; have hpi := Real.pi_pos
  have hx : |ωj i * t| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity), ωj]
    calc 2 * Real.pi / Tj i * t ≤ 2 * Real.pi / Tj i * (Tj i / 2) := by gcongr
      _ = _ := by field_simp
  have h2 := Real.cos_le_one_sub_mul_cos_sq hx
  have h3 : 0.4 ≤ 4 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; have := pi_sq_lt; linarith
  calc 0.4 * mj i * t ^ 2 ≤ 4 / Real.pi ^ 2 * mj i * t ^ 2 := by gcongr
    _ = 2 * mj i / ωj i ^ 2 * (2 / Real.pi ^ 2 * (ωj i * t) ^ 2) := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

/-- lower bound for `E` at half a period -/
lemma line2 (i : ℕ) : 0.1 * mj i * (Tj i : ℝ) ^ 2 ≤ exE (Tj i / 2) := by
  refine le_trans ?_ (exE_ge_term i _)
  have hm := mj_pos i; have hT := Tj_pos i; have hpi := Real.pi_pos
  have e : ωj i * (Tj i / 2) = Real.pi := by rw [ωj]; field_simp
  rw [e, Real.cos_pi, ωj]
  have h3 : 0.1 ≤ 1 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; have := pi_sq_lt; linarith
  calc 0.1 * mj i * (Tj i : ℝ) ^ 2 ≤ 1 / Real.pi ^ 2 * mj i * (Tj i : ℝ) ^ 2 := by gcongr
    _ = _ := by field_simp; ring

/-- Proposition 13.6(i), second part: `D(T_j) ≤ 3 ln T_j` -/
theorem proposition_13_6_small (j : ℕ) : exD (Tj j) ≤ 3 * Real.log (Tj j) := by
  have hT := Tj_pos j; have hl := log_Tj_pos j
  rw [exD, div_le_iff₀ hT]
  have hzero : ∀ i ∈ Finset.range (j + 1),
      2 * mj i / ωj i ^ 2 * (1 - Real.cos (ωj i * Tj j)) = 0 := by
    intro i hi
    obtain ⟨n, hn⟩ := Tj_dvd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    have hTi := Tj_pos i
    have e : ωj i * Tj j = n * (2 * Real.pi) := by
      rw [ωj, hn]; push_cast; field_simp
    rw [e, Real.cos_nat_mul_two_pi]; ring
  rw [exE, ← (summable_term (Tj j)).sum_add_tsum_nat_add (j + 1), Finset.sum_eq_zero hzero,
    zero_add]
  have hg : Summable fun k : ℕ => mj (j + 1) * (Tj j : ℝ) ^ 2 * (1 / 8 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ, 2 * mj (k + (j + 1)) / ωj (k + (j + 1)) ^ 2
      * (1 - Real.cos (ωj (k + (j + 1)) * Tj j)) ≤ mj (j + 1) * (Tj j : ℝ) ^ 2 * (1 / 8 : ℝ) ^ k := by
    intro k
    refine (term_le _ _).trans ?_
    rw [add_comm k (j + 1)]
    calc _ ≤ mj (j + 1) * (1 / 8) ^ k * (Tj j : ℝ) ^ 2 := by gcongr; exact mj_geom j k
      _ = _ := by ring
  have hs : Summable fun k : ℕ => 2 * mj (k + (j + 1)) / ωj (k + (j + 1)) ^ 2
      * (1 - Real.cos (ωj (k + (j + 1)) * Tj j)) :=
    (summable_nat_add_iff (f := fun i => 2 * mj i / ωj i ^ 2 * (1 - Real.cos (ωj i * Tj j)))
      (j + 1)).2 (summable_term (Tj j))
  refine (hs.tsum_le_tsum hle hg).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), mj_succ]
  have : 2 * Real.log (Tj j) / (Tj j : ℝ) * (Tj j : ℝ) ^ 2 * (1 - 1 / 8 : ℝ)⁻¹
      = 16 / 7 * (Real.log (Tj j) * Tj j) := by field_simp; norm_num
  rw [this]
  nlinarith [mul_pos (by linarith : 0 < Real.log (Tj j)) hT]

/-- the block `[T_j, T_{j+1})` containing `t` -/
lemma exists_block {t : ℝ} (ht : 16 ≤ t) : ∃ j, (Tj j : ℝ) ≤ t ∧ t < (Tj j : ℝ) ^ 2 := by
  have hex : ∃ n, t < Tj n := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, hn.trans_le ?_⟩
    have : n ≤ Tj n := by
      unfold Tj
      calc n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        _ ≤ 16 ^ 2 ^ n := (Nat.lt_pow_self (by norm_num : 1 < 16)).le
    exact_mod_cast this
  classical
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex; rw [h] at this; norm_num [Tj] at this; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨j, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  have := Nat.find_spec hex
  rw [hj, Nat.succ_eq_add_one, Tj_succ] at this
  exact_mod_cast this

/-- lower bounds for `E` on the block -/
lemma block_lower {j : ℕ} {t : ℝ} (h1 : (Tj j : ℝ) ≤ t) (h2 : t < (Tj j : ℝ) ^ 2) :
    (t ≤ (Tj j : ℝ) ^ 2 / 2 → 0.8 * Real.log (Tj j) * t ^ 2 / Tj j ≤ exE t) ∧
    1.6 * Real.log (Tj j) * t ^ 2 / (Tj j : ℝ) ^ 2 ≤ exE t := by
  have hT := Tj_pos j
  have h16 : (16 : ℝ) ≤ Tj j := by exact_mod_cast Tj_ge j
  have ht : 0 < t := hT.trans_le h1
  constructor
  · intro h3
    have := line1 (j + 1) ht.le (by rw [Tj_succ]; push_cast; exact h3)
    rw [mj_succ] at this
    refine le_trans (le_of_eq ?_) this
    field_simp; norm_num; ring
  · have := line1 (j + 2) ht.le (by
      rw [Tj_succ, Tj_succ]; push_cast
      nlinarith [pow_pos hT 2])
    rw [mj_succ_succ] at this
    refine le_trans (le_of_eq ?_) this
    field_simp; norm_num; ring

/-- Proposition 13.6(i), first part -/
theorem proposition_13_6_log {t : ℝ} (ht : 16 ≤ t) : 1 / 5 * Real.log t ≤ exD t := by
  obtain ⟨j, h1, h2⟩ := exists_block ht
  have ht0 : 0 < t := by linarith
  have hT := Tj_pos j; have hl := log_Tj_pos j
  have hlog : Real.log t ≤ 2 * Real.log (Tj j) := by
    have := Real.log_le_log ht0 h2.le
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hE : 0.8 * Real.log (Tj j) * t ≤ exE t := by
    by_cases h3 : t ≤ (Tj j : ℝ) ^ 2 / 2
    · refine le_trans ?_ ((block_lower h1 h2).1 h3)
      rw [le_div_iff₀ hT]
      have : 0 < 0.8 * Real.log (Tj j) * t := by positivity
      nlinarith
    · push Not at h3
      refine le_trans ?_ (block_lower h1 h2).2
      rw [le_div_iff₀ (by positivity)]
      have : 0 < 0.8 * Real.log (Tj j) * t := by positivity
      nlinarith
  rw [exD, le_div_iff₀ ht0]
  nlinarith

lemma tD_exD (t : ℝ) : tD exD t = exE t := by
  by_cases h : t = 0
  · subst h; simp [tD, exD, exE]
  · rw [tD, exD]; field_simp

lemma le_Estar_ex {u S : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ S) : exE u ≤ Estar exD S := by
  refine le_csSup ⟨(∑' j, mj j) * S ^ 2, ?_⟩ ⟨u, ⟨h0, h1⟩, tD_exD u⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [tD_exD]
  refine (exE_le v).trans ?_
  have : 0 ≤ ∑' j, mj j := tsum_nonneg fun j => (mj_pos j).le
  have h2 := hv.1; have h3 := hv.2
  gcongr

/-- Proposition 13.6(ii): the conclusion of Theorem 6.1(ii) holds for the example. -/
theorem proposition_13_6_key : ∀ᶠ t in atTop, ∀ ℓ : ℕ, 0 < ℓ → (ℓ : ℝ) ≤ 44 * t →
    GT t * Estar exD (ℓ / 44) * Estar exD t ≤ (ℓ : ℝ) ^ 3 → t ^ 2 / (65 * ℓ) ≤ tD exD t := by
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 100] with t ht hL ℓ hℓ hℓt hcond
  obtain ⟨j, h1, h2⟩ := exists_block ht
  have ht0 : 0 < t := by linarith
  have hT := Tj_pos j; have hl := log_Tj_pos j
  have h16 : (16 : ℝ) ≤ Tj j := by exact_mod_cast Tj_ge j
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hG : 10 ^ 6 ≤ GT t := by
    have h3 : 10 ≤ Real.sqrt (Real.log t) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    have h4 : Real.exp 1 ^ 20 ≤ GT t := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    refine le_trans ?_ h4
    calc (10 : ℝ) ^ 6 ≤ 2 ^ 20 := by norm_num
      _ ≤ _ := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        gcongr
  rw [tD_exD]
  have key : ∀ i : ℕ, (Tj i : ℝ) / 2 ≤ t → (ℓ : ℝ) < Tj i → False := by
    intro i hi hℓi
    have hTi := Tj_pos i; have hli := log_Tj_pos i; have hmi := mj_pos i
    have a1 := (line1 i (t := ℓ / 44) (by positivity) (by linarith)).trans
      (le_Estar_ex (by positivity) le_rfl)
    have a2 := (line2 i).trans (le_Estar_ex (by positivity) hi)
    have a3 : 10 ^ 6 * (0.4 * mj i * (ℓ / 44) ^ 2) * (0.1 * mj i * (Tj i : ℝ) ^ 2) ≤ (ℓ : ℝ) ^ 3 := by
      refine le_trans ?_ hcond
      have b1 : 0 ≤ Estar exD ((ℓ : ℝ) / 44) := le_trans (by positivity) a1
      have b2 : 0 ≤ GT t * Estar exD ((ℓ : ℝ) / 44) := mul_nonneg (by linarith) b1
      gcongr
    have a4 : 10 ^ 6 * (0.4 * mj i * (ℓ / 44) ^ 2) * (0.1 * mj i * (Tj i : ℝ) ^ 2)
        = (10 ^ 6 * 0.04 / 44 ^ 2) * (mj i ^ 2 * Tj i) * (Tj i * (ℓ : ℝ) ^ 2) := by ring
    rw [a4, mj_sq] at a3
    have a5 : 1 ≤ (10 ^ 6 * 0.04 / 44 ^ 2) * Real.log (Tj i) ^ 2 := by
      norm_num; nlinarith
    have a6 : 0 < (Tj i : ℝ) * (ℓ : ℝ) ^ 2 := by positivity
    have a7 : (ℓ : ℝ) ^ 3 < Tj i * (ℓ : ℝ) ^ 2 := by
      calc (ℓ : ℝ) ^ 3 = ℓ * (ℓ : ℝ) ^ 2 := by ring
        _ < _ := by gcongr
    nlinarith
  by_cases h3 : t ≤ (Tj j : ℝ) ^ 2 / 2
  · have hℓq : (Tj j : ℝ) ≤ ℓ := by
      by_contra hc
      exact key j (by linarith) (not_le.1 hc)
    refine le_trans ?_ ((block_lower h1 h2).1 h3)
    rw [div_le_div_iff₀ (by positivity) hT]
    have : 0 < t ^ 2 := by positivity
    calc t ^ 2 * Tj j ≤ t ^ 2 * ℓ := by gcongr
      _ = 1 * t ^ 2 * ℓ := by ring
      _ ≤ (0.8 * Real.log (Tj j) * 65) * t ^ 2 * ℓ := by gcongr; linarith
      _ = _ := by ring
  · push Not at h3
    have hℓq : (Tj j : ℝ) ^ 2 ≤ ℓ := by
      by_contra hc
      refine key (j + 1) ?_ ?_ <;> rw [Tj_succ] <;> push_cast
      · linarith
      · exact not_le.1 hc
    refine le_trans ?_ (block_lower h1 h2).2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc t ^ 2 * (Tj j : ℝ) ^ 2 ≤ t ^ 2 * ℓ := by gcongr
      _ = 1 * t ^ 2 * ℓ := by ring
      _ ≤ (1.6 * Real.log (Tj j) * 65) * t ^ 2 * ℓ := by gcongr; linarith
      _ = _ := by ring

/-! ### `C` is continuous and positive definite, and `E` is its double integral -/

lemma exC_term_le (j : ℕ) (s : ℝ) : ‖mj j * Real.cos (ωj j * s)‖ ≤ mj j := by
  have := mj_pos j
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos this]
  exact mul_le_of_le_one_right this.le (Real.abs_cos_le_one _)

lemma exC_summable (s : ℝ) : Summable fun j => mj j * Real.cos (ωj j * s) :=
  Summable.of_norm_bounded summable_mj fun j => exC_term_le j s

theorem exC_continuous : Continuous exC :=
  continuous_tsum (fun j => by fun_prop) summable_mj exC_term_le

theorem exC_posdef {ι : Type*} (S : Finset ι) (c x : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ k ∈ S, c i * c k * exC (x i - x k) := by
  have e : ∑ i ∈ S, ∑ k ∈ S, c i * c k * exC (x i - x k)
      = ∑' j, ∑ i ∈ S, ∑ k ∈ S, c i * c k * (mj j * Real.cos (ωj j * (x i - x k))) := by
    rw [Summable.tsum_finsetSum fun i _ =>
      summable_sum fun k _ => (exC_summable _).mul_left _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun k _ => (exC_summable _).mul_left _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left]; rfl
  rw [e]
  refine tsum_nonneg fun j => ?_
  have e2 : ∑ i ∈ S, ∑ k ∈ S, c i * c k * (mj j * Real.cos (ωj j * (x i - x k)))
      = mj j * ((∑ i ∈ S, c i * Real.cos (ωj j * x i)) ^ 2
        + (∑ i ∈ S, c i * Real.sin (ωj j * x i)) ^ 2) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sub, Real.cos_sub]; ring
  rw [e2]
  have := mj_pos j
  positivity

lemma integral_term (m : ℝ) {w : ℝ} (hw : w ≠ 0) (t : ℝ) :
    ∫ s in (0:ℝ)..t, (t - s) * (m * Real.cos (w * s)) = m / w ^ 2 * (1 - Real.cos (w * t)) := by
  have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt
      (fun s => m * ((t - s) * (Real.sin (w * s) / w) - Real.cos (w * s) / w ^ 2))
      ((t - s) * (m * Real.cos (w * s))) s := by
    intro s _
    have h0 : HasDerivAt (fun s => w * s) w s := by simpa using (hasDerivAt_id s).const_mul w
    have h1 := (h0.sin).div_const w
    have h2 := (h0.cos).div_const (w ^ 2)
    have h3 : HasDerivAt (fun s => t - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub t
    refine (show HasDerivAt _ _ s from ((h3.mul h1).sub h2).const_mul m).congr_deriv ?_
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_self, zero_mul, zero_div]
  field_simp; ring

/-- `E(t) = 2 ∫_0^t (t - s) C(s) ds` -/
theorem exE_eq_integral {t : ℝ} (ht : 0 ≤ t) :
    exE t = 2 * ∫ s in (0:ℝ)..t, (t - s) * exC s := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := t)
    (F := fun (j : ℕ) s => (t - s) * (mj j * Real.cos (ωj j * s)))
    (f := fun s => (t - s) * exC s) (fun j _ => t * mj j)
    (fun j => (by fun_prop : Continuous fun s : ℝ =>
      (t - s) * (mj j * Real.cos (ωj j * s))).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun s hs => by
      rw [Set.uIoc_of_le ht] at hs
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      have := exC_term_le j s
      gcongr
      linarith [hs.1])
    (Eventually.of_forall fun s _ => summable_mj.mul_left t)
    (by simp)
    (Eventually.of_forall fun s _ => (exC_summable s).hasSum.mul_left _)
  rw [← h.tsum_eq, ← tsum_mul_left, exE]
  refine tsum_congr fun j => ?_
  rw [integral_term _ (ωj_pos j).ne']; ring

end Superdiffusion
