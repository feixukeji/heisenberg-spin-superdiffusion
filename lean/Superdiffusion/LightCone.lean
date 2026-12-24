import Superdiffusion.Evol

/-!
# Light cone (paper: Lemma 2.1)

The estimate is proved directly in the trace norm `‖·‖`, which is all the power-law bounds need.
-/

open scoped BigOperators

namespace Superdiffusion

section Duhamel

variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜]
  {R : SpinRing N 𝒜}

lemma duhamel {K K' A : 𝒜} (hK : R.Skew K) {Bd b' : ℝ → ℝ} (h0 : Bd 0 = 0)
    (hB : ∀ s, HasDerivAt Bd (b' s) s) {t : ℝ} (ht : 0 ≤ t)
    (bound : ∀ s, 0 ≤ s → s ≤ t → ‖comm (K - K') (evol K' s A)‖ ≤ b' s) :
    ‖evol K t A - evol K' t A‖ ≤ Bd t := by
  set f : ℝ → 𝒜 := fun s => evol K (t - s) (evol K' s A) - evol K t A with hf
  have hd : ∀ s, HasDerivAt f (-(evol K (t - s) (comm (K - K') (evol K' s A)))) s := fun s => by
    have h1 : HasDerivAt (fun u => evol K' (t - u) A) (-(comm K' (evol K' (t - (t - s)) A)))
        (t - s) := by
      have := (hasDerivAt_evol' K' A (t - (t - s))).scomp (t - s)
        ((hasDerivAt_id (t - s)).const_sub t)
      refine this.congr_deriv ?_
      rw [neg_smul, one_smul]
    have h2 := (hasDerivAt_evol_comp K h1).scomp s ((hasDerivAt_id s).const_sub t)
    have h3 := h2.sub_const (evol K t A)
    simp only [Function.comp_def, id, sub_sub_cancel] at h3
    refine (show HasDerivAt f _ s from h3).congr_deriv ?_
    simp only [comm, sub_mul, mul_sub, map_sub, map_neg, neg_smul, one_smul]
    abel
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := f)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (B := Bd) (B' := b')
    (by simp [hf, h0]) hB
    (fun s hs => by rw [norm_neg, hK.norm_evol]; exact bound s hs.1 hs.2.le)
    (Set.right_mem_Icc.2 ht)
  rw [← norm_neg]
  simpa [hf] using key

end Duhamel

namespace SpinRing

variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

lemma supp_of_le {x : ZMod N} {k l : ℕ} (h : k ≤ l) {A : 𝒜} (hA : R.Supp x k A) :
    R.Supp x l A := fun z hz => hA z fun i h1 h2 => hz i (by omega) (by omega)

lemma supp_j (x : ZMod N) (c : Fin 3) : R.Supp x 0 (R.j x c) := fun z hz => by
  refine R.triv_j ?_ ?_ c
  · simpa using hz 0 (by simp) (by simp)
  · simpa using hz 1 (by simp) (by simp)

lemma supp_HB (x : ZMod N) (k : ℕ) : R.Supp x k (R.HB (bonds x k)) := fun z hz => by
  refine triv_HB fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := mem_bonds.1 hy
  refine ⟨hz i hi.1 (by omega), ?_⟩
  have := hz (i + 1) (by omega) (by omega)
  push_cast at this
  rwa [← add_assoc] at this

variable [CompleteSpace 𝒜]

variable {R} in
lemma Supp.evol {x : ZMod N} {k : ℕ} {K A : 𝒜} (hK : R.Supp x k K) (hA : R.Supp x k A) (t : ℝ) :
    R.Supp x k (Superdiffusion.evol K t A) := fun z hz => (hK z hz).evol (hA z hz) t

omit [CompleteSpace 𝒜] in
lemma norm_comm_h (x : ZMod N) (X : 𝒜) : ‖comm (R.h x) X‖ ≤ 3 / 2 * ‖X‖ := by
  unfold comm
  refine (norm_sub_le _ _).trans ?_
  linarith [R.norm_h_mul x X, R.norm_mul_h x X]

omit [CompleteSpace 𝒜] in
/-- Only the two bonds next to the support contribute. -/
lemma norm_comm_far {x : ZMod N} {k : ℕ} {B : Finset (ZMod N)} (hB : bonds x k ⊆ B) {X X' : 𝒜}
    (hX : R.Supp x k X) {β : ℝ} (hβ : ‖X - X'‖ ≤ β)
    (h1 : R.Triv (x + ((k + 1 : ℤ) : ZMod N)) X') (h2 : R.Triv (x + ((k + 2 : ℤ) : ZMod N)) X')
    (h3 : R.Triv (x + ((-k - 1 : ℤ) : ZMod N)) X') (h4 : R.Triv (x + ((-k : ℤ) : ZMod N)) X') :
    ‖comm (R.HB B - R.HB (bonds x k)) X‖ ≤ 3 * β := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have e : R.HB B - R.HB (bonds x k) = ∑ y ∈ B \ bonds x k, R.h y := by
    simp only [HB]
    rw [← Finset.sum_sdiff hB]; abel
  rw [e, comm_sum_left]
  set p : ZMod N := x + ((k + 1 : ℤ) : ZMod N) with hp
  set q : ZMod N := x + ((-k - 1 : ℤ) : ZMod N) with hq
  have hp1 : p + 1 = x + ((k + 2 : ℤ) : ZMod N) := by rw [hp]; push_cast; ring
  have hq1 : q + 1 = x + ((-k : ℤ) : ZMod N) := by rw [hq]; push_cast; ring
  have hzero : ∀ y ∈ B \ bonds x k, y ≠ p → y ≠ q → comm (R.h y) X = 0 := by
    intro y hy hyp hyq
    have hy' := (Finset.mem_sdiff.1 hy).2
    refine comm_eq_zero (R.commute_h (hX y ?_) (hX (y + 1) ?_))
    · intro i hi1 hi2 he
      rcases eq_or_lt_of_le hi2 with h | h
      · exact hyp (by rw [he, h])
      · exact hy' (mem_bonds.2 ⟨i, ⟨hi1, by omega⟩, he⟩)
    · intro i hi1 hi2 he
      have he' : y = x + ((i - 1 : ℤ) : ZMod N) := by
        have : y = y + 1 - 1 := by ring
        rw [this, he]; push_cast; ring
      rcases eq_or_lt_of_le hi1 with h | h
      · exact hyq (by rw [he', ← h])
      · exact hy' (mem_bonds.2 ⟨i - 1, ⟨by omega, by omega⟩, he'⟩)
  have hterm : ∀ y ∈ ({p, q} : Finset (ZMod N)), ‖comm (R.h y) X‖ ≤ 3 / 2 * β := by
    intro y hy
    have hc : Commute (R.h y) X' := by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact R.commute_h h1 (hp1 ▸ h2)
      · rw [Finset.mem_singleton.1 hy]; exact R.commute_h h3 (hq1 ▸ h4)
    have : comm (R.h y) X = comm (R.h y) (X - X') := by
      rw [comm_sub, comm_eq_zero hc, sub_zero]
    rw [this]
    exact (R.norm_comm_h y _).trans (by gcongr)
  calc ‖∑ y ∈ B \ bonds x k, comm (R.h y) X‖
      ≤ ∑ y ∈ B \ bonds x k, ‖comm (R.h y) X‖ := norm_sum_le _ _
    _ ≤ ∑ y ∈ ({p, q} : Finset (ZMod N)), ‖comm (R.h y) X‖ := by
        rw [← Finset.sum_filter_ne_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
        by_contra hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact hy2 (by rw [hzero y hy1 hc.1 hc.2, norm_zero])
    _ ≤ ({p, q} : Finset (ZMod N)).card • (3 / 2 * β) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ 3 * β := by
        have : (({p, q} : Finset (ZMod N)).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
        rw [nsmul_eq_mul]; nlinarith

/-- **Light cone.** For `A` supported on `{x, x+1}`, the evolution by all bonds of `B` differs from
the evolution by the bonds `x-k, …, x+k` by at most `‖A‖ (3t)^(k+1)/(k+1)!`. -/
theorem lightCone {c : ℂ} (hc : ‖c‖ = 1) (hsk : ∀ B : Finset (ZMod N), R.Skew (c • R.HB B))
    {x : ZMod N} {A : 𝒜} (hA : R.Supp x 0 A) (k : ℕ) (hk : 2 * k + 4 ≤ N) :
    ∀ B : Finset (ZMod N), bonds x k ⊆ B → ∀ t : ℝ, 0 ≤ t →
    ‖evol (c • R.HB B) t A - evol (c • R.HB (bonds x k)) t A‖
      ≤ ‖A‖ * ((3 * t) ^ (k + 1) / (k + 1).factorial) := by
  have hderiv : ∀ (k : ℕ) (s : ℝ), HasDerivAt
      (fun s : ℝ => ‖A‖ * ((3 * s) ^ (k + 1) / (k + 1).factorial))
      (3 * (‖A‖ * ((3 * s) ^ k / k.factorial))) s := fun k s => by
    have h1 : HasDerivAt (fun s : ℝ => 3 * s) 3 s := by simpa using (hasDerivAt_id s).const_mul 3
    have h2 := ((h1.pow (k + 1)).div_const ((k + 1).factorial : ℝ)).const_mul ‖A‖
    refine h2.congr_deriv ?_
    rw [Nat.factorial_succ]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hSupp : ∀ (k : ℕ) (s : ℝ), R.Supp x k (evol (c • R.HB (bonds x k)) s A) := fun k s =>
    Supp.evol (fun z hz => (R.supp_HB x k z hz).smul c) (R.supp_of_le (Nat.zero_le k) hA) s
  have hfac : ∀ (B B' : Finset (ZMod N)) (X : 𝒜),
      ‖comm (c • R.HB B - c • R.HB B') X‖ = ‖comm (R.HB B - R.HB B') X‖ := fun B B' X => by
    rw [← smul_sub, comm_smul, norm_smul, hc, one_mul]
  induction k with
  | zero =>
    intro B hB t ht
    refine duhamel (hsk B) (by simp) (hderiv 0) ht fun s hs _ => ?_
    rw [hfac]
    refine R.norm_comm_far hB (hSupp 0 s) (X' := 0) ?_ triv_zero triv_zero triv_zero triv_zero
    rw [sub_zero, (hsk _).norm_evol]; simp
  | succ k ih =>
    intro B hB t ht
    refine duhamel (hsk B) (by simp) (hderiv (k + 1)) ht fun s hs _ => ?_
    rw [hfac]
    have hT : ∀ m : ℤ, (k : ℤ) + 1 < m ∨ m < -k → |m| ≤ k + 3 →
        R.Triv (x + (m : ZMod N)) (evol (c • R.HB (bonds x k)) s A) := by
      intro m hm hm'
      refine hSupp k s _ fun i hi1 hi2 he => ?_
      have habs := abs_le.1 hm'
      have : m = i := site_inj (by rw [abs_lt]; constructor <;> omega) he
      omega
    refine R.norm_comm_far hB (hSupp (k + 1) s)
      (ih (by omega) _ (bonds_subset x (Nat.le_succ k)) s hs) ?_ ?_ ?_ ?_
    · exact hT _ (by push_cast; omega) (by rw [abs_le]; push_cast; omega)
    · exact hT _ (by push_cast; omega) (by rw [abs_le]; push_cast; omega)
    · exact hT _ (by push_cast; omega) (by rw [abs_le]; push_cast; omega)
    · exact hT _ (by push_cast; omega) (by rw [abs_le]; push_cast; omega)

end SpinRing
end Superdiffusion
