import Superdiffusion.GreenKubo
import Superdiffusion.Conseq2
import Superdiffusion.Conseq3

/-!
# The theorems for the infinite spin-1/2 chain

`Dinf` is the `D(t)` of the paper with `J = 1`; `Dstar`, `Estar` are the running maxima of
`D(t)` and `E(t) = t D(t)`.  Each theorem is named after its number in the paper.
-/

open Filter MeasureTheory

namespace Superdiffusion

/-- **Theorem 1.2** (power-law lower bounds) -/
theorem theorem_1_2 {δ : ℝ} (hδ : 0 < δ) : ∃ T0 : ℝ, ∀ T, T0 ≤ T →
    T ^ (1 / 2 - δ) ≤ Dinf T * Dstar Dinf T ∧
    T ^ (2 - δ) ≤ T * Dinf T * Estar Dinf T ^ (2 / 3 : ℝ) ∧
    T ^ (1 / 4 - δ) ≤ Dstar Dinf T ∧
    T ^ (6 / 5 - δ) ≤ Estar Dinf T ∧
    T ^ (1 / 5 - δ) ≤ 1 / T * ∫ t in T..(2 * T), Dinf t ∧
    T ^ (2 + 1 / 5 - δ) ≤ ∫ t in Set.Ioi 0, Real.exp (-t / T) * (t * Dinf t) ∧
    ∃ t, T ≤ t ∧ t ≤ 2 * T ∧ 1 / 2 * t ^ (1 / 5 - δ) ≤ Dinf t := by
  have h := adm_Dinf
  exact eventually_atTop.1 <| (h.power_a hδ).and <| (h.power_b hδ).and <| (h.power_c1 hδ).and <|
    (h.power_c2 hδ).and <| (h.power_d hδ).and <| (h.power_lap hδ).and (h.power_exists hδ)

/-- **Theorem 1.4** (a larger exponent along arbitrarily large times) -/
theorem theorem_1_4 {b θ : ℝ} (hb : 1 / 5 ≤ b) (hb2 : b < 2 - Real.sqrt 3)
    (hθ : 1 / (1 - 2 * b) < θ) : ∃ X0 : ℝ, ∀ X, X0 ≤ X →
      ∃ t, X ≤ t ∧ t ≤ X ^ θ ∧ t ^ b ≤ Dinf t ∧
        t ^ b / 100 ≤ 1 / t * ∫ s in t..(2 * t), Dinf s :=
  eventually_atTop.1 (adm_Dinf.larger_exponent hb hb2 hθ)

/-- **Theorem 1.4**, last statement: `limsup ln D(t) / ln t ≥ 2 - √3` -/
theorem theorem_1_4_limsup : ((2 - Real.sqrt 3 : ℝ) : EReal)
    ≤ limsup (fun t : ℝ => ((Real.log (Dinf t) / Real.log t : ℝ) : EReal)) atTop :=
  adm_Dinf.limsup_exponent

/-- **Theorem 1.3(a)** (the exceptional times are sparse) -/
theorem theorem_1_3a {ε δ : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5) (hδ : 0 < δ) : ∃ T0 : ℝ, ∀ T, T0 ≤ T →
    volume ({t | 0 < t ∧ Dinf t < t ^ ε} ∩ Set.Icc 0 T)
      ≤ ENNReal.ofReal (T ^ (3 / 4 + 5 / 4 * ε + δ)) ∧
    (∀ a b : ℝ, 0 ≤ a → b ≤ 2 * T → T ^ (3 / 4 + 5 / 4 * ε + 2 * δ) ≤ b - a →
      ∃ t, a ≤ t ∧ t ≤ b ∧ 0 < t ∧ t ^ ε ≤ Dinf t) ∧
    (Dinf T < T ^ ε → T ^ (1 / 2 - ε - δ) ≤ Dstar Dinf T ∧
      T ^ (3 / 2 * (1 - ε) - δ) ≤ Estar Dinf T) := by
  have h := adm_Dinf
  refine eventually_atTop.1 <| (h.bad_measure hε hε5 hδ).and <| (h.bad_interval hε hε5 hδ).and ?_
  filter_upwards [h.bad_large ε hδ, eventually_gt_atTop (0 : ℝ)] with T h1 hT hb
  exact h1 ⟨hT, hb⟩

/-- **Theorem 1.3(b)** (after an exceptional time) -/
theorem theorem_1_3b {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 20) (hδ : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∃ T0 : ℝ, ∀ S, T0 ≤ S → Dinf S < S ^ ε →
      (∀ t, S ^ (4 / 3 + 2 * ε + 2 * δ) ≤ t → t ≤ S ^ (2 - 8 * ε - 5 * δ) → t ^ ε ≤ Dinf t) ∧
      (∀ t, S < t → Dinf t < t ^ ε →
        t ^ (3 / 2 * (1 - ε) - δ) ≤ 4 * Estar Dinf S ∨ S ^ (2 - 8 * ε - 5 * δ) < t) :=
  eventually_atTop.1 (adm_Dinf.gap hε hε1 hδ hδ1)

/-- **Theorem 1.3(c)** (long time intervals without exceptional times) -/
theorem theorem_1_3c {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 25) (hδ : 0 < δ) (hδ1 : δ < 1 / 100) :
    ∃ X0 : ℝ, ∀ X, X0 ≤ X → ∃ Y, X ≤ Y ∧ Y ≤ X ^ (2 + 3 * ε + 3 * δ) ∧
      ∀ t, Y ≤ t → t ≤ Y ^ (3 / 2 - 9 * ε - 6 * δ) → t ^ ε ≤ Dinf t :=
  eventually_atTop.1 (adm_Dinf.window hε hε1 hδ hδ1)

/-- **Theorem 13.1** (conditional: it assumes upper bounds at sparse times) -/
theorem theorem_13_1 {β θ : ℝ} (hβ1 : 1 < β) (hβ2 : β < 3 / 2) (hθ1 : 1 < θ) (hθ2 : θ < 6 / β - 3)
    (hyp : ∃ X0 : ℝ, ∀ X, X0 ≤ X → ∃ Z, X ≤ Z ∧ Z ≤ X ^ θ ∧ Estar Dinf Z ≤ Z ^ β) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ T0 : ℝ, ∀ t, T0 ≤ t → t ^ ε ≤ Dinf t := by
  obtain ⟨ε, hε, h⟩ := adm_Dinf.sparse hβ1 hβ2 hθ1 hθ2 (eventually_atTop.2 hyp)
  exact ⟨ε, hε, eventually_atTop.1 h⟩

/-- **Corollary 13.2** (conditional), (a), (b), (c) -/
theorem corollary_13_2 {δ : ℝ} (hδ : 0 < δ) :
    (∀ η t0 : ℝ, 0 < η → (∀ t, t0 ≤ t → Dinf t ≤ t ^ (1 / 2 - η)) →
      ∃ T0 : ℝ, ∀ T, T0 ≤ T → T ^ (η - δ) ≤ Dinf T) ∧
    (∀ Cs t0 : ℝ, (∀ t, t0 ≤ t → ∀ s, 0 < s → s ≤ t → Dinf s ≤ Cs * Dinf t) →
      ∃ T0 : ℝ, ∀ T, T0 ≤ T → T ^ (1 / 4 - δ) ≤ Dinf T) ∧
    (∀ Cs t0 : ℝ, (∀ t, t0 ≤ t → ∀ s, 0 < s → s ≤ t → s * Dinf s ≤ Cs * (t * Dinf t)) →
      ∃ T0 : ℝ, ∀ T, T0 ≤ T → T ^ (1 / 5 - δ) ≤ Dinf T) :=
  ⟨fun _ _ hη hyp => eventually_atTop.1 (adm_Dinf.cond_a hη hyp hδ),
    fun _ _ hyp => eventually_atTop.1 (adm_Dinf.cond_b hyp hδ),
    fun _ _ hyp => eventually_atTop.1 (adm_Dinf.cond_c hyp hδ)⟩

/-- **Theorem 6.1** (key inequality) -/
theorem theorem_6_1 : ∃ T0 : ℝ, ∀ T, T0 ≤ T →
    T / 705 ≤ T * Dinf T ∧
    ∀ ℓ : ℕ, 44 * Real.log T ^ 2 ≤ ℓ → (ℓ : ℝ) ≤ 44 * T →
      Real.exp (12 * Real.sqrt (Real.log T)) * Estar Dinf (ℓ / 44) * Estar Dinf T ≤ (ℓ : ℝ) ^ 3 →
      T ^ 2 / (65 * ℓ) ≤ T * Dinf T :=
  eventually_atTop.1 (adm_Dinf.key1.and adm_Dinf.key2)

end Superdiffusion
