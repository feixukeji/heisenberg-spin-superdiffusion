import Superdiffusion.Limit

/-!
# `t D(t)` as a mean square, and the properties `Adm` for the infinite chain
-/

open scoped BigOperators Matrix.Norms.Frobenius Matrix
open Filter MeasureTheory Topology intervalIntegral

namespace Superdiffusion

open SpinRing

/-! ### The double integral -/

/-- `∫_0^t (t - s) f(s) ds` -/
noncomputable def dbl (f : ℝ → ℝ) (t : ℝ) : ℝ := t * (∫ s in (0:ℝ)..t, f s) - ∫ s in (0:ℝ)..t, s * f s

lemma hasDerivAt_dbl {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (dbl f) (∫ s in (0:ℝ)..t, f s) t := by
  have h1 := integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hg : Continuous fun s => s * f s := continuous_id.mul hf
  have h2 := integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h3 := ((hasDerivAt_id t).mul h1).sub h2
  refine (show HasDerivAt (dbl f) _ t from h3).congr_deriv ?_
  simp

lemma dbl_sub_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {t c : ℝ} (ht : 0 ≤ t)
    (h : ∀ s, 0 ≤ s → s ≤ t → |f s - g s| ≤ c) : |dbl f t - dbl g t| ≤ t ^ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0 le_rfl ht)
  have e : dbl f t - dbl g t = ∫ s in (0:ℝ)..t, (t - s) * (f s - g s) := by
    have i1 : ∀ {u : ℝ → ℝ}, Continuous u → IntervalIntegrable u volume 0 t :=
      fun hu => hu.intervalIntegrable 0 t
    have key : ∀ {u : ℝ → ℝ}, Continuous u → dbl u t = ∫ s in (0:ℝ)..t, (t - s) * u s := by
      intro u hu
      rw [dbl, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (i1 (hu.const_mul t))
          (i1 (show Continuous fun s => s * u s from continuous_id.mul hu))]
      refine integral_congr fun s _ => ?_
      ring
    rw [key hf, key hg, ← intervalIntegral.integral_sub]
    · refine integral_congr fun s _ => ?_
      ring
    · exact i1 ((continuous_const.sub continuous_id).mul hf)
    · exact i1 ((continuous_const.sub continuous_id).mul hg)
  rw [e]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := t * c)
    (f := fun s => (t - s) * (f s - g s)) (fun s hs => by
      rw [Set.uIoc_of_le ht] at hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      exact mul_le_mul (by linarith [hs.1]) (h s hs.1.le hs.2) (abs_nonneg _) ht)
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- `t ∫_{-t}^t (1-|s|/t) f(s) ds = 2 ∫_0^t (t-s) f(s) ds` for even `f` -/
lemma mul_integral_even {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    t * ∫ s in (-t)..t, (1 - |s| / t) * f s
      = t * (∫ s in (-t)..t, f s) - ∫ s in (-t)..t, |s| * f s := by
  by_cases ht : t = 0
  · subst ht; simp
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub]
  · refine integral_congr fun s _ => ?_
    field_simp
  · exact (hf.const_mul t).intervalIntegrable _ _
  · exact (continuous_abs.mul hf).intervalIntegrable _ _

lemma mul_integral_eq_dbl {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ s, f (-s) = f s) {t : ℝ}
    (ht : 0 ≤ t) : t * ∫ s in (-t)..t, (1 - |s| / t) * f s = 2 * dbl f t := by
  rw [mul_integral_even hf]
  have key : ∀ {g : ℝ → ℝ}, Continuous g → (∀ s, g (-s) = g s) →
      ∫ s in (-t)..t, g s = 2 * ∫ s in (0:ℝ)..t, g s := by
    intro g hg hge
    rw [← integral_add_adjacent_intervals (hg.intervalIntegrable (-t) 0)
      (hg.intervalIntegrable 0 t)]
    have : ∫ s in (-t)..0, g s = ∫ s in (0:ℝ)..t, g s := by
      have h1 := integral_comp_neg (a := 0) (b := t) g
      rw [neg_zero] at h1
      rw [← h1]
      exact integral_congr fun s _ => hge s
    rw [this]; ring
  rw [key hf he, key (g := fun s => |s| * f s) (continuous_abs.mul hf)
    (fun s => by simp only [abs_neg, he]), dbl]
  have : ∫ s in (0:ℝ)..t, |s| * f s = ∫ s in (0:ℝ)..t, s * f s := by
    refine integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    simp only [abs_of_nonneg hs.1]
  rw [this]; ring

/-! ### The ring -/

section ring
variable {N : ℕ} [NeZero N]

lemma H_eq : (Rm N).HB Finset.univ = (Rm N).H := rfl

/-- `C_N(s) = ⟨𝖩 𝖩(-s)⟩ / N` -/
lemma CN_eq (s : ℝ) :
    CN N s = (Rm N).ip (Rm N).J (evol (Complex.I • (Rm N).H) (-s) (Rm N).J) / (N * 2 ^ N) := by
  set R := Rm N with hR
  set K := Complex.I • R.H with hK
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hshK : R.shift K = K := by
    have := R.shift_G
    rw [G_eq_neg, map_neg, neg_inj] at this
    exact this
  have hsh : ∀ x y z : ZMod N, R.ip (R.j (x + z) 2) (evol K (-s) (R.j (y + z) 2))
      = R.ip (R.j x 2) (evol K (-s) (R.j y 2)) := by
    intro x y z
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod N) = z := ⟨z.val, by simp⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih]
      have e : ∀ w : ZMod N, w + ((n + 1 : ℕ) : ZMod N) = w + (n : ZMod N) + 1 := fun w => by
        push_cast; ring
      rw [e, e, ← R.shift_j, ← R.shift_j]
      nth_rewrite 1 [← hshK]
      rw [← map_evol _ (continuous_of_norm _ R.norm_shift), R.ip_shift]
  have e1 : R.ip R.J (evol K (-s) R.J) = N * ∑ x : ZMod N, R.ip (R.j x 2) (evol K (-s) (R.j 0 2)) := by
    rw [SpinRing.J]
    simp only [map_sum, sum_apply]
    have : ∀ y : ZMod N, ∑ x : ZMod N, R.ip (R.j x 2) (evol K (-s) (R.j y 2))
        = ∑ x : ZMod N, R.ip (R.j x 2) (evol K (-s) (R.j 0 2)) := fun y => by
      rw [← Equiv.sum_comp (Equiv.addRight y)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := hsh x 0 y
      rw [zero_add] at this; exact this
    simp only [this]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [e1, CN]
  simp only [uu]
  rw [← Finset.sum_div]
  field_simp
  rfl

lemma CN_even (hN : 3 ≤ N) (s : ℝ) : CN N (-s) = CN N s := by
  have h := (skI hN Finset.univ).ip_evol_left s (Rm N).J (Rm N).J
  rw [H_eq] at h
  rw [CN_eq, CN_eq, neg_neg, ← h, (Rm N).ip_comm]

lemma CN_continuous : Continuous (CN N) := by
  have : CN N = fun s => (Rm N).ip (Rm N).J (evol (Complex.I • (Rm N).H) (-s) (Rm N).J)
      / (N * 2 ^ N) := funext CN_eq
  rw [this]
  exact (((Rm N).ip (Rm N).J).continuous.comp
    ((continuous_evol _ _).comp continuous_neg)).div_const _

/-- the Green–Kubo formula on the ring -/
lemma E_eq_dbl (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) : (Rm N).E t = 2 * dbl (CN N) t := by
  set R := Rm N with hR
  set K := R.G Finset.univ with hK
  have hsk : R.Skew K := R.skew_G (ne_succ hN) _
  have hKI : ∀ s A, evol K s A = evol (Complex.I • R.H) (-s) A := fun s A => by
    rw [hK, G_eq_neg, evol_neg_gen]; rfl
  have hd : R.d = 2 ^ N := Rm_d N
  have hNd : (N : ℝ) * R.d ≠ 0 := by
    rw [hd]; have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    positivity
  have hE : ∀ t, R.E t = R.ip (intEvol K R.J t) (intEvol K R.J t) / (N * R.d) := fun t => by
    rw [E, R.sum_b_eq, R.ip_self]
  have hder : ∀ t, HasDerivAt R.E (2 * ∫ s in (0:ℝ)..t, CN N s) t := by
    intro t
    have h1 := hasDerivAt_intEvol K R.J t
    have h2 := ((R.ip.hasFDerivAt (x := intEvol K R.J t)).comp_hasDerivAt t h1).clm_apply h1
    have h3 := h2.div_const (N * R.d)
    have hfun : R.E = fun t => R.ip (intEvol K R.J t) (intEvol K R.J t) / (N * R.d) := funext hE
    rw [hfun]
    -- `⟨∫_0^t J(-u) du, J(-t)⟩ = ∫_0^t ⟨J, J(-(t-u))⟩ du`
    have h4 : R.ip (evol K t R.J) (intEvol K R.J t) = (N * R.d) * ∫ s in (0:ℝ)..t, CN N s := by
      rw [intEvol, ← (R.ip (evol K t R.J)).intervalIntegral_comp_comm
        (intEvol_intervalIntegrable _ _ 0 t), ← intervalIntegral.integral_const_mul]
      have h5 : ∀ u, R.ip (evol K t R.J) (evol K u R.J) = N * R.d * CN N (t - u) := by
        intro u
        have h6 : evol K t R.J = evol K u (evol K (t - u) R.J) := by
          rw [← evol_add, add_sub_cancel]
        rw [h6, hsk.ip_evol, R.ip_comm, hKI, CN_eq, hd]
        field_simp
        rfl
      simp only [h5]
      rw [integral_comp_sub_left (fun v => N * R.d * CN N v) t]
      simp
    have h7 : R.ip (intEvol K R.J t) (evol K t R.J) = R.ip (evol K t R.J) (intEvol K R.J t) :=
      R.ip_comm _ _
    refine (show HasDerivAt _ _ t from h3).congr_deriv ?_
    change (R.ip (evol K t R.J) (intEvol K R.J t) + R.ip (intEvol K R.J t) (evol K t R.J))
      / (N * R.d) = _
    rw [h7, h4, div_eq_iff hNd]; ring
  have h0 : R.E 0 = 0 := by rw [hE]; simp
  have hz : ∀ t, HasDerivAt (fun t => R.E t - 2 * dbl (CN N) t) 0 t := fun t => by
    have h := (hder t).sub ((hasDerivAt_dbl (CN_continuous (N := N)) t).const_mul 2)
    exact h.congr_deriv (sub_self _)
  have hcst := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) t 0
  simp only [h0, dbl, integral_same] at hcst
  simp only [dbl]
  linarith

end ring

/-! ### The infinite chain -/

/-- a ring size `N ≈ 400 T` -/
lemma exists_ring {T : ℝ} (hT : 1 ≤ T) : ∃ N : ℕ, 6 ≤ N ∧ 400 * T ≤ N ∧ (N : ℝ) ≤ 401 * T := by
  refine ⟨⌈400 * T⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · have h1 : 400 * T ≤ ⌈400 * T⌉₊ := Nat.le_ceil _
    have h2 : (6 : ℝ) ≤ ⌈400 * T⌉₊ := by linarith
    exact_mod_cast h2
  · linarith [(Nat.ceil_lt_add_one (a := 400 * T) (by linarith)).le]

lemma Wc_nonneg : 0 ≤ Wc := tsum_nonneg wgt_nonneg

lemma CC_sub_CN' {N : ℕ} [NeZero N] (hN : 6 ≤ N) {T : ℝ} (hN1 : 400 * T ≤ N) {s : ℝ}
    (hs : |s| ≤ 2 * T) : |CC s - CN N s| ≤ Wc * Real.exp (3 - 82 * T) := by
  refine (CC_sub_CN hN s).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) Wc_nonneg

lemma err_tendsto : Tendsto (fun T : ℝ => Wc * Real.exp (3 - 82 * T)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => 3 - 82 * T) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 82)))
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul Wc

lemma CC_even (s : ℝ) : CC (-s) = CC s := by
  -- both are limits of the even functions `C_N`
  have key : ∀ᶠ T : ℝ in atTop, |CC (-s) - CC s| ≤ 2 * (Wc * Real.exp (3 - 82 * T)) := by
    filter_upwards [eventually_ge_atTop (max 1 |s|)] with T hT
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hTs : |s| ≤ T := (le_max_right _ _).trans hT
    obtain ⟨N, hN6, hN1, _⟩ := exists_ring hT1
    have : NeZero N := ⟨by omega⟩
    have h1 := CC_sub_CN' hN6 hN1 (s := s) (by linarith)
    have h2 := CC_sub_CN' hN6 hN1 (s := -s) (by rw [abs_neg]; linarith)
    rw [CN_even (by omega)] at h2
    rw [abs_sub_comm] at h1
    calc _ ≤ _ := abs_sub_le _ (CN N s) _
      _ ≤ _ := by linarith
  have h3 : Tendsto (fun T : ℝ => 2 * (Wc * Real.exp (3 - 82 * T))) atTop (𝓝 0) := by
    simpa using err_tendsto.const_mul 2
  have := ge_of_tendsto h3 key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- `C` is continuous. -/
theorem CC_continuous : Continuous CC := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h3 := err_tendsto.eventually (gt_mem_nhds (by linarith : 0 < ε / 3))
  obtain ⟨T, hT, hTe⟩ := ((eventually_ge_atTop (max 1 (|s| + 1))).and h3).exists
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTs : |s| + 1 ≤ T := (le_max_right _ _).trans hT
  obtain ⟨N, hN6, hN1, _⟩ := exists_ring hT1
  have : NeZero N := ⟨by omega⟩
  have hc := Metric.continuousAt_iff'.1 ((CN_continuous (N := N)).continuousAt (x := s)) (ε / 3) (by linarith)
  filter_upwards [hc, Metric.ball_mem_nhds s (by norm_num : (0:ℝ) < 1)] with u hu hu1
  rw [Metric.mem_ball, Real.dist_eq] at hu1
  have hu2 : |u| ≤ |s| + 1 := by
    have := abs_add_le (u - s) s; rw [sub_add_cancel] at this; linarith
  have a1 := CC_sub_CN' hN6 hN1 (s := s) (by linarith [abs_nonneg s])
  have a2 := CC_sub_CN' hN6 hN1 (s := u) (by linarith [abs_nonneg s])
  rw [Real.dist_eq] at hu ⊢
  rw [abs_sub_comm] at a1
  have e : CC u - CC s = (CC u - CN N u) + (CN N u - CN N s) + (CN N s - CC s) := by ring
  rw [e]
  have b1 := abs_add_le ((CC u - CN N u) + (CN N u - CN N s)) (CN N s - CC s)
  have b2 := abs_add_le (CC u - CN N u) (CN N u - CN N s)
  linarith

/-- `t D(t) = 2 ∫_0^t (t-s) C(s) ds` -/
lemma tD_eq {t : ℝ} (ht : 0 ≤ t) : tD Dinf t = 2 * dbl CC t := by
  rw [tD, Dinf, mul_integral_eq_dbl CC_continuous CC_even ht]

/-- `|E(t) - E_N(t)|` is exponentially small for `t ≤ 2T`, `N ≥ 400 T` -/
lemma E_sub_le {N : ℕ} [NeZero N] (hN : 6 ≤ N) {T : ℝ} (hN1 : 400 * T ≤ N) {t : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ 2 * T) :
    |tD Dinf t - (Rm N).E t| ≤ 2 * t ^ 2 * (Wc * Real.exp (3 - 82 * T)) := by
  rw [tD_eq ht, E_eq_dbl (by omega) ht, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine dbl_sub_le CC_continuous CN_continuous ht fun s h0 h1 => ?_
  exact CC_sub_CN' hN hN1 (by rw [abs_of_nonneg h0]; linarith)

/-- a relation between finitely many values of `E` that holds on all large rings
passes to the infinite chain -/
lemma E_limit (t : ℝ) (ht : 0 ≤ t) : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∀ N : ℕ, ∀ _ : NeZero N,
    6 ≤ N → 400 * T ≤ N → |tD Dinf t - (Rm N).E t| ≤ ε := by
  intro ε hε
  have h1 : Tendsto (fun T : ℝ => 2 * t ^ 2 * (Wc * Real.exp (3 - 82 * T))) atTop (𝓝 0) := by
    simpa using err_tendsto.const_mul (2 * t ^ 2)
  filter_upwards [h1.eventually (gt_mem_nhds hε), eventually_ge_atTop t] with T h2 h3 N _ hN hN1
  exact (E_sub_le hN hN1 ht (by linarith)).trans h2.le

/-- a sequence of rings along which `E_N(t) → E(t)` for every `t` -/
noncomputable def Nn (n : ℕ) : ℕ := 400 * (n + 1)
instance (n : ℕ) : NeZero (Nn n) := ⟨by unfold Nn; omega⟩

lemma Nn_tendsto {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (Rm (Nn n)).E t) atTop (𝓝 (tD Dinf t)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (E_limit t ht (ε / 2) (by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine ⟨M, fun n hn => ?_⟩
  have := hM n hn.le (Nn n) inferInstance (by unfold Nn; omega) (by unfold Nn; push_cast; linarith)
  rw [Real.dist_eq, abs_sub_comm]; linarith

lemma sqrtE_ring_sub {N : ℕ} [NeZero N] (hN : 3 ≤ N) (s t : ℝ) :
    Real.sqrt ((Rm N).E (s + t)) ≤ Real.sqrt ((Rm N).E s) + Real.sqrt ((Rm N).E t) ∧
    Real.sqrt ((Rm N).E s) ≤ Real.sqrt ((Rm N).E (s + t)) + Real.sqrt ((Rm N).E t) := by
  set R := Rm N
  have hd := Rm_d_pos N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsk := R.skew_G (ne_succ hN) Finset.univ
  have hE : ∀ t, Real.sqrt (R.E t) = ‖intEvol (R.G Finset.univ) R.J t‖ / Real.sqrt (N * R.d) :=
    fun t => by
      rw [E, R.sum_b_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hq : 0 < Real.sqrt (N * R.d) := Real.sqrt_pos.2 (mul_pos hN0 hd)
  simp only [hE]
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hq, div_le_div_iff_of_pos_right hq]
  constructor
  · rw [intEvol_add]
    refine (norm_add_le _ _).trans ?_
    rw [hsk.norm_evol]
  · have h1 : evol (R.G Finset.univ) t (intEvol (R.G Finset.univ) R.J s)
        = intEvol (R.G Finset.univ) R.J (s + t) - intEvol (R.G Finset.univ) R.J t := by
      rw [add_comm s t, intEvol_add]; abel
    rw [← hsk.norm_evol t, h1]
    exact norm_sub_le _ _

/-- For the infinite chain, the inequalities of Theorem 6.1 with explicit threshold of the
order of `e^400` (the threshold also depends on the constant `Wc`). -/
(the threshold also depends on the constant `Wc`). -/
theorem adm_Dinf : Adm Dinf := by
  have hquad : ∀ t, 0 ≤ t → tD Dinf t ≤ t ^ 2 / 8 := fun t ht =>
    le_of_tendsto (Nn_tendsto ht) (Eventually.of_forall fun n =>
      (Rm (Nn n)).E_quad (by unfold Nn; omega) (Rm_d_pos _) ht)
  have hE0 : ∀ t, 0 ≤ t → 0 ≤ tD Dinf t := fun t ht =>
    ge_of_tendsto (Nn_tendsto ht) (Eventually.of_forall fun n => (Rm (Nn n)).E_nonneg t)
  have hcont : Continuous (tD Dinf) := by
    have h1 : tD Dinf = fun t => t * (∫ s in (-t)..t, CC s) - ∫ s in (-t)..t, |s| * CC s :=
      funext fun t => mul_integral_even CC_continuous t
    have h2 : ∀ {g : ℝ → ℝ}, Continuous g → Continuous fun t => ∫ s in (-t)..t, g s := by
      intro g hg
      have h3 : (fun t => ∫ s in (-t)..t, g s)
          = fun t => (∫ s in (0:ℝ)..t, g s) - ∫ s in (0:ℝ)..(-t), g s := funext fun t =>
        (integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
      rw [h3]
      have h4 : Continuous fun t => ∫ s in (0:ℝ)..t, g s :=
        continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
      exact h4.sub (h4.comp continuous_neg)
    rw [h1]
    exact (continuous_id.mul (h2 CC_continuous)).sub (h2 (continuous_abs.mul CC_continuous))
  have hsqrt : ∀ {t : ℝ}, 0 ≤ t →
      Tendsto (fun n => Real.sqrt ((Rm (Nn n)).E t)) atTop (𝓝 (Real.sqrt (tD Dinf t))) :=
    fun ht => (Real.continuous_sqrt.tendsto _).comp (Nn_tendsto ht)
  have hsub : ∀ s t, 0 ≤ s → 0 ≤ t →
      Real.sqrt (tD Dinf (s + t)) ≤ Real.sqrt (tD Dinf s) + Real.sqrt (tD Dinf t) :=
    fun s t hs ht => le_of_tendsto_of_tendsto (hsqrt (add_nonneg hs ht)) ((hsqrt hs).add (hsqrt ht))
      (Eventually.of_forall fun n => (sqrtE_ring_sub (by unfold Nn; omega) s t).1)
  have hrev : ∀ s t, 0 ≤ s → 0 ≤ t →
      Real.sqrt (tD Dinf s) ≤ Real.sqrt (tD Dinf (s + t)) + Real.sqrt (tD Dinf t) :=
    fun s t hs ht => le_of_tendsto_of_tendsto (hsqrt hs) ((hsqrt (add_nonneg hs ht)).add (hsqrt ht))
      (Eventually.of_forall fun n => (sqrtE_ring_sub (by unfold Nn; omega) s t).2)
  -- comparison error on `[0, T]`
  have herr : ∀ᶠ T : ℝ in atTop, 2 * T ^ 2 * (Wc * Real.exp (3 - 82 * T)) ≤ 1 / 10 ^ 6 := by
    filter_upwards [eventually_ge_atTop (max 1 (Wc * 10 ^ 9))] with T hT
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hT2 : Wc * 10 ^ 9 ≤ T := (le_max_right _ _).trans hT
    have h1 : T ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ Real.exp T :=
      Real.pow_div_factorial_le_exp T (by linarith) 4
    have h2 : Real.exp (3 - 82 * T) ≤ Real.exp (-T) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-T) * Real.exp T = 1 := by rw [← Real.exp_add]; simp
    have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h4, div_le_iff₀ (by norm_num)] at h1
    have h5 : T ^ 4 * Real.exp (-T) ≤ 24 := by
      calc _ ≤ Real.exp T * 24 * Real.exp (-T) := by gcongr
        _ = 24 * (Real.exp (-T) * Real.exp T) := by ring
        _ = 24 := by rw [h3, mul_one]
    have hW := Wc_nonneg
    have hp := Real.exp_pos (-T)
    calc _ ≤ 2 * T ^ 2 * (Wc * Real.exp (-T)) := by gcongr
      _ = 2 * (Wc * 10 ^ 9) * (T ^ 2 * Real.exp (-T)) / 10 ^ 9 := by ring
      _ ≤ 2 * T * (T ^ 2 * Real.exp (-T)) / 10 ^ 9 := by gcongr
      _ = 2 * (T ^ 3 * Real.exp (-T)) / 10 ^ 9 := by ring
      _ ≤ 2 * (T ^ 4 * Real.exp (-T)) / 10 ^ 9 := by
          gcongr
          norm_num
      _ ≤ 2 * 24 / 10 ^ 9 := by gcongr
      _ ≤ _ := by norm_num
  have hlog : ∀ᶠ T : ℝ in atTop, 400 ≤ Real.log T := Real.tendsto_log_atTop.eventually_ge_atTop 400
  refine ⟨hcont, ?_, hquad, hsub, hrev, ?_, ?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht'
    · simp [Dinf]
    · have := hE0 t ht
      unfold tD at this
      exact nonneg_of_mul_nonneg_right this ht'
  · filter_upwards [herr, hlog, eventually_ge_atTop (1 : ℝ),
      log_sq_le (c := 1) (ε := 1) (by norm_num) (by norm_num)] with T h1 h2 hT1 h3
    have hT0 : 0 < T := by linarith
    rw [Real.rpow_one, one_mul] at h3
    have hT4 : 160000 ≤ T := by nlinarith
    obtain ⟨N, hN6, hN1, hN2⟩ := exists_ring hT1
    have : NeZero N := ⟨by omega⟩
    have h4 := (Rm N).ring_one (Rm_d_pos N) hT0 h2 hN1 hN2 (s := T)
      (by nlinarith [sq_nonneg (Real.log T)]) le_rfl
    have h5 := (abs_le.1 (E_sub_le hN6 hN1 hT0.le (by linarith))).1
    have h6 : T / 704.5 - T / 705 = T * (0.5 / (704.5 * 705)) := by
      field_simp; norm_num
    have h7 : 1 / 10 ^ 6 ≤ T * (0.5 / (704.5 * 705)) := by norm_num; linarith
    linarith
  · filter_upwards [herr, hlog, eventually_ge_atTop (1 : ℝ)] with T h1 h2 hT1 ℓ hℓ1 hℓ2 hcond
    have hT0 : 0 < T := by linarith
    obtain ⟨N, hN6, hN1, hN2⟩ := exists_ring hT1
    have : NeZero N := ⟨by omega⟩
    have hL2 : 160000 ≤ Real.log T ^ 2 := by nlinarith
    have hℓ0 : (0 : ℝ) < ℓ := by linarith
    have hs1 : Real.log T ^ 2 ≤ (ℓ : ℝ) / 44 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have hs2 : (ℓ : ℝ) / 44 ≤ T := by rw [div_le_iff₀ (by norm_num)]; linarith
    have hbdd : ∀ S, BddAbove (tD Dinf '' Set.Icc 0 S) := fun S =>
      (isCompact_Icc.image hcont).bddAbove
    have hle : ∀ {u S : ℝ}, 0 ≤ u → u ≤ S → tD Dinf u ≤ Estar Dinf S := fun h0 h3 =>
      le_csSup (hbdd _) ⟨_, ⟨h0, h3⟩, rfl⟩
    have herr' : ∀ u, 0 ≤ u → u ≤ T → |tD Dinf u - (Rm N).E u| ≤ 1 / 10 ^ 6 := fun u h0 h3 => by
      refine (E_sub_le hN6 hN1 h0 (by linarith)).trans (le_trans ?_ h1)
      have := Wc_nonneg
      gcongr
    have k1 := (Rm N).ring_one (Rm_d_pos N) hT0 h2 hN1 hN2 hs1 hs2
    have k2 := (abs_le.1 (herr' _ (by positivity) hs2)).1
    have k3 := hle (u := (ℓ : ℝ) / 44) (by positivity) le_rfl
    have k4 : 227 ≤ (ℓ : ℝ) / 44 / 704.5 := by rw [le_div_iff₀ (by norm_num)]; linarith
    set V := Estar Dinf ((ℓ : ℝ) / 44) with hV
    set Em := Estar Dinf T with hEm
    have hV1 : 200 ≤ V := by linarith
    have hEmV : V ≤ Em := csSup_le ⟨_, 0, ⟨le_rfl, by positivity⟩, rfl⟩ (by
      rintro _ ⟨u, hu, rfl⟩; exact hle hu.1 (hu.2.trans hs2))
    have hEmq : Em ≤ T ^ 2 / 8 := csSup_le ⟨_, 0, ⟨le_rfl, hT0.le⟩, rfl⟩ (by
      rintro _ ⟨u, hu, rfl⟩
      refine (hquad u hu.1).trans ?_
      have := pow_le_pow_left₀ hu.1 hu.2 2
      linarith)
    have hG : 0 < GT T := GT_pos T
    have m1 := (Rm N).ring_two (Rm_d_pos N) hT0 h2 hN1 hN2 hℓ1 hℓ2 (V0 := 2 * V) (Em := 2 * Em)
      (fun u h0 h3 => by
        have := (abs_le.1 (herr' u h0 (h3.trans hs2))).1
        have := hle h0 h3
        linarith)
      (by linarith)
      (fun u h0 h3 => by
        have := (abs_le.1 (herr' u h0 h3)).1
        have := hle h0 h3
        linarith)
      (by nlinarith [sq_nonneg T])
      (by nlinarith)
    have m2 := (abs_le.1 (herr' T hT0.le le_rfl)).1
    have m3 : T ^ 2 / (64 * ℓ) - T ^ 2 / (65 * ℓ) = T ^ 2 / (4160 * ℓ) := by field_simp; norm_num
    have m4 : 1 / 10 ^ 6 ≤ T ^ 2 / (4160 * ℓ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith

end Superdiffusion
