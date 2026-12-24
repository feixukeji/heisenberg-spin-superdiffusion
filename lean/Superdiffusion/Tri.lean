import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The triangular window and its autocorrelation

`tri b z = (b - |z|)₊`.  Its autocorrelation `corr b z = ∑_x tri b x * tri b (x+z)` equals
`(2b³+b)/3 - b z² + (|z|³-|z|)/2` for `|z| ≤ b`; apart from the value at `z = 0` it is an
*affine* function of the width `b`.  (Paper: Lemmas 4.1 and 4.2.)
-/

open scoped BigOperators

namespace Superdiffusion

/-- triangular window of half-width `b` -/
def tri (b : ℕ) (z : ℤ) : ℝ := max ((b : ℝ) - |(z : ℝ)|) 0

lemma tri_nonneg (b : ℕ) (z : ℤ) : 0 ≤ tri b z := le_max_right _ _
lemma tri_neg (b : ℕ) (z : ℤ) : tri b (-z) = tri b z := by simp [tri]
lemma tri_eq_zero {b : ℕ} {z : ℤ} (h : (b : ℤ) ≤ |z|) : tri b z = 0 := by
  have : (b : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h
  exact max_eq_right (by linarith)
lemma tri_of_nonneg {b : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h : z ≤ b) : tri b z = (b : ℝ) - z := by
  have h1 : (z : ℝ) ≤ b := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ z := by exact_mod_cast h0
  rw [tri, abs_of_nonneg h2, max_eq_left (by linarith)]
lemma tri_of_nonpos {b : ℕ} {z : ℤ} (h0 : z ≤ 0) (h : -z ≤ b) : tri b z = (b : ℝ) + z := by
  rw [← tri_neg, tri_of_nonneg (by omega) h]; push_cast; ring

/-- sums over `[-b, b]` as sums over a range -/
lemma sum_Icc_eq_range (b : ℕ) (f : ℤ → ℝ) :
    ∑ x ∈ Finset.Icc (-(b : ℤ)) b, f x = ∑ i ∈ Finset.range (2 * b + 1), f (-(b : ℤ) + i) := by
  symm
  refine Finset.sum_bij (fun (i : ℕ) _ => -(b : ℤ) + i) ?_ ?_ ?_ ?_
  · intro i hi; have := Finset.mem_range.1 hi; rw [Finset.mem_Icc]; omega
  · intro i _ k _ h; omega
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hx
    exact ⟨(x + b).toNat, Finset.mem_range.2 (by omega), by omega⟩
  · intro i _; rfl

lemma sum_tri (b : ℕ) : ∑ x ∈ Finset.Icc (-(b : ℤ)) b, tri b x = (b : ℝ) ^ 2 := by
  rw [sum_Icc_eq_range, show 2 * b + 1 = b + (b + 1) by ring, Finset.sum_range_add]
  have h1 : ∀ i ∈ Finset.range b, tri b (-(b : ℤ) + i) = (i : ℝ) := fun i hi => by
    have := Finset.mem_range.1 hi
    rw [tri_of_nonpos (by omega) (by omega)]; push_cast; ring
  have h2 : ∀ i ∈ Finset.range (b + 1), tri b (-(b : ℤ) + ((b + i : ℕ) : ℤ)) = (b : ℝ) - i :=
    fun i hi => by
      have := Finset.mem_range.1 hi
      rw [tri_of_nonneg (by push_cast; omega) (by push_cast; omega)]; push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have g1 : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * (n - 1) / 2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, g1, g1]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- autocorrelation of the triangular window -/
def corr (b : ℕ) (z : ℤ) : ℝ := ∑ x ∈ Finset.Icc (-(b : ℤ)) b, tri b x * tri b (x + z)

lemma corr_nonneg (b : ℕ) (z : ℤ) : 0 ≤ corr b z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (tri_nonneg _ _) (tri_nonneg _ _)

lemma corr_neg (b : ℕ) (z : ℤ) : corr b (-z) = corr b z := by
  unfold corr
  refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ ?_
  · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  · intro x _ y _ h; omega
  · intro x hx; exact ⟨-x, by rw [Finset.mem_Icc] at hx ⊢; omega, by ring⟩
  · intro x _
    rw [tri_neg, show -x + z = -(x + -z) by ring, tri_neg]

/-- the value `corr b 0` -/
noncomputable def cA (b : ℕ) : ℝ := (2 * (b : ℝ) ^ 3 + b) / 3

lemma corr_eq_nat (z k : ℕ) :
    corr (z + k) z = cA (z + k) - (z + k : ℕ) * (z : ℝ) ^ 2 + ((z : ℝ) ^ 3 - z) / 2 := by
  set b := z + k with hb
  unfold corr
  rw [sum_Icc_eq_range, show 2 * b + 1 = k + (z + (k + (z + 1))) by omega, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∀ i ∈ Finset.range k, tri b (-(b : ℤ) + i) * tri b (-(b : ℤ) + i + z)
      = (i : ℝ) * (i + z) := fun i hi => by
    have := Finset.mem_range.1 hi
    rw [tri_of_nonpos (by omega) (by omega), tri_of_nonpos (by omega) (by omega)]
    push_cast; ring
  have h2 : ∀ m ∈ Finset.range z, tri b (-(b : ℤ) + ((k + m : ℕ) : ℤ))
      * tri b (-(b : ℤ) + ((k + m : ℕ) : ℤ) + z) = ((k : ℝ) + m) * (z + k - m) := fun m hm => by
    have := Finset.mem_range.1 hm
    rw [tri_of_nonpos (by push_cast; omega) (by push_cast; omega),
      tri_of_nonneg (by push_cast; omega) (by push_cast; omega)]
    push_cast [hb]; ring
  have h3 : ∀ m ∈ Finset.range k, tri b (-(b : ℤ) + ((k + (z + m) : ℕ) : ℤ))
      * tri b (-(b : ℤ) + ((k + (z + m) : ℕ) : ℤ) + z) = ((z : ℝ) + k - m) * (k - m) :=
    fun m hm => by
      have := Finset.mem_range.1 hm
      rw [tri_of_nonneg (by push_cast; omega) (by push_cast; omega),
        tri_of_nonneg (by push_cast; omega) (by push_cast; omega)]
      push_cast [hb]; ring
  have h4 : ∀ m ∈ Finset.range (z + 1), tri b (-(b : ℤ) + ((k + (z + (k + m)) : ℕ) : ℤ))
      * tri b (-(b : ℤ) + ((k + (z + (k + m)) : ℕ) : ℤ) + z) = 0 := fun m hm => by
    have : tri b (-(b : ℤ) + ((k + (z + (k + m)) : ℕ) : ℤ) + z) = 0 := by
      apply tri_eq_zero; rw [abs_of_nonneg (by push_cast; omega)]; push_cast; omega
    rw [this, mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3,
    Finset.sum_congr rfl h4]
  have g1 : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) * (i + z)
      = ((n : ℝ) - 1) * n * (2 * n - 1) / 6 + z * (n * (n - 1) / 2) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have g2 : ∀ n : ℕ, ∑ m ∈ Finset.range n, ((k : ℝ) + m) * (z + k - m)
      = n * k * (z + k) + z * (n * (n - 1) / 2) - ((n : ℝ) - 1) * n * (2 * n - 1) / 6 :=
    fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have g3 : ∀ n : ℕ, ∑ m ∈ Finset.range n, ((z : ℝ) + k - m) * (k - m)
      = n * k ^ 2 - k * (n * (n - 1)) + ((n : ℝ) - 1) * n * (2 * n - 1) / 6
        + z * (n * k - n * (n - 1) / 2) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [g1, g2, g3]
  simp only [Finset.sum_const_zero, add_zero, cA, hb]
  push_cast; ring

/-- the part of the autocorrelation that does not depend on the scale -/
noncomputable def cg (z : ℤ) : ℝ := (|(z : ℝ)| ^ 3 - |(z : ℝ)|) / 2

theorem corr_eq {b : ℕ} {z : ℤ} (h : |z| ≤ b) :
    corr b z = cA b - b * (z : ℝ) ^ 2 + cg z := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = |z| := ⟨z.natAbs, by simp⟩
  have hc : corr b z = corr b n := by
    rcases abs_choice z with h' | h'
    · rw [hn, h']
    · rw [hn, h', corr_neg]
  have habs : |(z : ℝ)| = (n : ℝ) := by
    have : ((|z| : ℤ) : ℝ) = (n : ℝ) := by rw [← hn]; simp
    simpa using this
  obtain ⟨k, rfl⟩ : ∃ k, b = n + k := ⟨b - n, by omega⟩
  rw [hc, corr_eq_nat, cg, habs, ← sq_abs (z : ℝ), habs]

/-- quadratic form of a translation-invariant kernel on the triangular window -/
lemma quad_eq (b : ℕ) (c : ℤ → ℝ) :
    ∑ x ∈ Finset.Icc (-(b : ℤ)) b, ∑ y ∈ Finset.Icc (-(b : ℤ)) b, tri b x * tri b y * c (y - x)
      = ∑ z ∈ Finset.Icc (-(2 * b : ℤ)) (2 * b), corr b z * c z := by
  have h1 : ∀ x ∈ Finset.Icc (-(b : ℤ)) b,
      ∑ y ∈ Finset.Icc (-(b : ℤ)) b, tri b x * tri b y * c (y - x)
        = ∑ z ∈ Finset.Icc (-(2 * b : ℤ)) (2 * b), tri b x * tri b (x + z) * c z := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
    have e : ∑ y ∈ Finset.Icc (-(b : ℤ)) b, tri b x * tri b y * c (y - x)
        = ∑ z ∈ Finset.Icc (-(b : ℤ) - x) (b - x), tri b x * tri b (x + z) * c z := by
      refine Finset.sum_bij (fun y _ => y - x) ?_ ?_ ?_ ?_
      · intro y hy; rw [Finset.mem_Icc] at hy ⊢; omega
      · intro y _ y' _ h; omega
      · intro z hz; exact ⟨z + x, by rw [Finset.mem_Icc] at hz ⊢; omega, by ring⟩
      · intro y _; rw [show x + (y - x) = y by ring]
    rw [e]
    refine Finset.sum_subset ?_ ?_
    · intro z hz; rw [Finset.mem_Icc] at hz ⊢; omega
    · intro z _ hz
      have : tri b (x + z) = 0 := by
        apply tri_eq_zero
        rw [Finset.mem_Icc] at hz
        rcases le_or_gt 0 (x + z) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      rw [this]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [corr, Finset.sum_mul]

lemma sum_corr (b : ℕ) :
    ∑ z ∈ Finset.Icc (-(2 * b : ℤ)) (2 * b), corr b z = (b : ℝ) ^ 4 := by
  have h := quad_eq b (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_tri]; ring

lemma cA_le {b : ℕ} (hb : 1 ≤ b) : cA b ≤ (b : ℝ) ^ 3 := by
  have h : (1 : ℝ) ≤ b := by exact_mod_cast hb
  unfold cA
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b - 1) (by linarith : (0 : ℝ) ≤ (b : ℝ) + 1),
    mul_nonneg (by linarith : (0:ℝ) ≤ (b:ℝ)) (mul_nonneg (by linarith : (0 : ℝ) ≤ b - 1)
      (by linarith : (0 : ℝ) ≤ (b : ℝ) + 1))]

lemma cA_nonneg (b : ℕ) : 0 ≤ cA b := by unfold cA; positivity

set_option maxHeartbeats 800000 in
/-- **Comparison of two widths** (paper: Lemma 4.2).  `c` is a kernel that is `≤ ε` in absolute
value for `L ≤ |z| ≤ 2b`; `q b` is its quadratic form on the triangular window of half-width `b`. -/
theorem window_lemma {c : ℤ → ℝ} {L b' b : ℕ} {ε e n : ℝ} (hL : L ≤ b') (hb' : 1 ≤ b')
    (hb : 2 * b' ≤ b) (hε : 0 ≤ ε) (hc : ∀ z : ℤ, (L : ℤ) ≤ |z| → |z| ≤ 2 * b → |c z| ≤ ε)
    (he : |e - ∑ z ∈ Finset.Ioo (-(L : ℤ)) L, c z| ≤ n * ε) (he0 : 0 ≤ e) (hn : 2 * (b : ℝ) ≤ n)
    {q : ℕ → ℝ} (hq : ∀ a, q a = ∑ z ∈ Finset.Icc (-(2 * a : ℤ)) (2 * a), corr a z * c z)
    (hq0 : ∀ a, 0 ≤ q a) :
    q b ≤ cA b * e + (b / b' : ℝ) * q (2 * b') + 5 * (b : ℝ) ^ 3 * n * ε := by
  set e' := ∑ z ∈ Finset.Ioo (-(L : ℤ)) L, c z with he'
  set M := ∑ z ∈ Finset.Ioo (-(L : ℤ)) L, (z : ℝ) ^ 2 * c z with hM
  set g := ∑ z ∈ Finset.Ioo (-(L : ℤ)) L, cg z * c z with hg
  have approx : ∀ a : ℕ, L ≤ a → a ≤ b → |q a - (cA a * e' - a * M + g)| ≤ (a : ℝ) ^ 4 * ε := by
    intro a ha hab
    have hsub : Finset.Ioo (-(L : ℤ)) L ⊆ Finset.Icc (-(2 * a : ℤ)) (2 * a) := by
      intro z hz; rw [Finset.mem_Ioo] at hz; rw [Finset.mem_Icc]; omega
    have h1 : cA a * e' - a * M + g = ∑ z ∈ Finset.Ioo (-(L : ℤ)) L, corr a z * c z := by
      rw [he', hM, hg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_Ioo] at hz
      rw [corr_eq (abs_le.2 ⟨by omega, by omega⟩)]; ring
    rw [h1, hq a, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    calc _ ≤ ∑ z ∈ Finset.Icc (-(2 * a : ℤ)) (2 * a) \ Finset.Ioo (-(L : ℤ)) L, corr a z * ε := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
          rw [abs_mul, abs_of_nonneg (corr_nonneg _ _)]
          refine mul_le_mul_of_nonneg_left (hc z ?_ ?_) (corr_nonneg _ _)
          · simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioo, not_and, not_lt] at hz
            by_contra hcon
            have := abs_lt.1 (not_le.1 hcon)
            have := hz.2 this.1; omega
          · simp only [Finset.mem_sdiff, Finset.mem_Icc] at hz
            rw [abs_le]; omega
      _ ≤ ∑ z ∈ Finset.Icc (-(2 * a : ℤ)) (2 * a), corr a z * ε :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun z _ _ => mul_nonneg (corr_nonneg _ _) hε
      _ = _ := by rw [← Finset.sum_mul, sum_corr]
  have hb1 : (1 : ℝ) ≤ b' := by exact_mod_cast hb'
  have hb2 : 2 * (b' : ℝ) ≤ b := by exact_mod_cast hb
  have h1 := (abs_le.1 (approx b (by omega) le_rfl)).2
  have h2 := (abs_le.1 (approx (2 * b') (by omega) hb)).1
  have h3 := (abs_le.1 (approx b' hL (by omega))).2
  have he1 := (abs_le.1 he).1
  have he2 := (abs_le.1 he).2
  push_cast at h2
  -- the scale enters affinely
  set κ : ℝ := b / b' with hκ
  have hκb : κ * b' = b := by rw [hκ]; field_simp
  have hκ2 : 2 ≤ κ := by rw [hκ, le_div_iff₀ (by linarith)]; exact hb2
  have hA1 : cA b ≤ (b : ℝ) ^ 3 := cA_le (by omega)
  have hA2 : cA (2 * b') ≤ (2 * b' : ℝ) ^ 3 := by
    have := cA_le (b := 2 * b') (by omega); push_cast at this; exact this
  have hA3 : cA b' ≤ cA (2 * b') := by unfold cA; push_cast; nlinarith [pow_pos (by linarith : (0:ℝ) < b') 3]
  have hA0 := cA_nonneg b'
  have hA0' := cA_nonneg b
  have hb3 : κ * (2 * b' : ℝ) ^ 3 ≤ 2 * (b : ℝ) ^ 3 := by
    have : κ * (2 * b' : ℝ) ^ 3 = 2 * b * (2 * b') ^ 2 := by rw [← hκb]; ring
    rw [this]
    have : (2 * b' : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hb2 2
    nlinarith
  have hb4 : κ * (2 * b' : ℝ) ^ 4 ≤ 2 * (b : ℝ) ^ 4 := by
    have h : κ * (2 * b' : ℝ) ^ 4 = (κ * (2 * b' : ℝ) ^ 3) * (2 * b') := by ring
    rw [h]
    calc _ ≤ 2 * (b : ℝ) ^ 3 * b := by gcongr
      _ = _ := by ring
  have hb5 : κ * (b' : ℝ) ^ 4 ≤ (b : ℝ) ^ 4 / 8 := by nlinarith
  have hb6 : (b : ℝ) ^ 4 ≤ (b : ℝ) ^ 3 * n / 2 := by
    have : 0 ≤ (b : ℝ) ^ 3 := by positivity
    nlinarith
  set c0 := (κ - 1) * cA (2 * b') - (κ - 2) * cA b' with hc0
  have hc0' : 0 ≤ c0 := by nlinarith
  have hc0'' : c0 ≤ 2 * (b : ℝ) ^ 3 := by nlinarith [cA_nonneg (2 * b')]
  have hX : cA b * e' - b * M + g = cA b * e' - c0 * e'
      + (κ - 1) * (cA (2 * b') * e' - 2 * b' * M + g)
      - (κ - 2) * (cA b' * e' - b' * M + g) := by
    rw [hc0, ← hκb]; ring
  have hq2' := hq0 (2 * b')
  have hq1' := hq0 b'
  have hq2 : (κ - 1) * (cA (2 * b') * e' - 2 * b' * M + g)
      ≤ (κ - 1) * (q (2 * b') + (2 * b' : ℝ) ^ 4 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hq3 : -((κ - 2) * (cA b' * e' - b' * M + g)) ≤ (κ - 2) * ((b' : ℝ) ^ 4 * ε) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hnε : 0 ≤ n * ε := mul_nonneg (by linarith) hε
  have t1 : cA b * e' ≤ cA b * e + (b : ℝ) ^ 3 * (n * ε) := by
    have h5 : cA b * e' ≤ cA b * (e + n * ε) := mul_le_mul_of_nonneg_left (by linarith) hA0'
    have h6 := mul_le_mul_of_nonneg_right hA1 hnε
    linarith
  have t2 : -(c0 * e') ≤ 2 * (b : ℝ) ^ 3 * (n * ε) := by
    have h5 : c0 * (-e') ≤ c0 * (n * ε) := mul_le_mul_of_nonneg_left (by linarith) hc0'
    have h6 := mul_le_mul_of_nonneg_right hc0'' hnε
    linarith
  have t3 : (κ - 1) * (q (2 * b') + (2 * b' : ℝ) ^ 4 * ε) ≤ κ * q (2 * b') + 2 * (b : ℝ) ^ 4 * ε := by
    have h3 : 0 ≤ (2 * b' : ℝ) ^ 4 * ε := by positivity
    have h4 := mul_le_mul_of_nonneg_right hb4 hε
    linarith
  have t4 : (κ - 2) * ((b' : ℝ) ^ 4 * ε) ≤ (b : ℝ) ^ 4 / 8 * ε := by
    have h3 : 0 ≤ (b' : ℝ) ^ 4 * ε := by positivity
    have h4 := mul_le_mul_of_nonneg_right hb5 hε
    linarith
  have t5 := mul_le_mul_of_nonneg_right hb6 hε
  have t6 : 0 ≤ (b : ℝ) ^ 3 * (n * ε) := by positivity
  have t7 : (b : ℝ) ^ 3 * n / 2 * ε = (b : ℝ) ^ 3 * (n * ε) / 2 := by ring
  have t8 : 5 * (b : ℝ) ^ 3 * n * ε = 5 * ((b : ℝ) ^ 3 * (n * ε)) := by ring
  rw [t7] at t5
  rw [t8]
  linarith

end Superdiffusion
