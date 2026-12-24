import Superdiffusion.RingKey
import Superdiffusion.Conseq
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The key inequality on a ring of about `400 T` sites, for `T ≥ e^400`

All "sufficiently large" statements and all light-cone errors are made explicit here.
-/

open Filter

namespace Superdiffusion

open SpinRing (eta)

/-- `xⁿ/n! ≤ e^{e x - n}` -/
lemma pow_div_factorial_le' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / n.factorial ≤ Real.exp (3 * x - n) := by
  have h := Real.pow_div_factorial_le_exp (Real.exp 1 * x) (by positivity) n
  rw [mul_pow, mul_div_assoc] at h
  have h1 : Real.exp 1 ^ n = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
  rw [h1] at h
  have h2 : Real.exp 1 * x ≤ 3 * x := by
    have := Real.exp_one_lt_three; nlinarith
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  calc _ = Real.exp n * (x ^ n / n.factorial) := by ring
    _ ≤ _ := h.trans (Real.exp_le_exp.2 h2)

lemma eta_le {μ : ℕ} {s : ℝ} (hs : 0 ≤ s) : SpinRing.eta μ s ≤ Real.exp (9 * s - (μ + 1)) := by
  have := pow_div_factorial_le' (x := 3 * s) (by positivity) (μ + 1)
  unfold SpinRing.eta
  refine this.trans (Real.exp_le_exp.2 ?_)
  push_cast; linarith

/-- half of an integer length, as a truncation radius -/
lemma exists_radius {ℓ : ℕ} (h : 2 ≤ ℓ) : ∃ μ : ℕ, 2 * μ + 2 ≤ ℓ ∧ (ℓ : ℝ) / 2 - 1 / 2 ≤ μ + 1 := by
  refine ⟨ℓ / 2 - 1, by omega, ?_⟩
  have h1 : ℓ ≤ 2 * (ℓ / 2 - 1) + 3 := by omega
  have h2 : (ℓ : ℝ) ≤ 2 * ((ℓ / 2 - 1 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
  linarith

/-- parameters for a given cut-off length -/
lemma exists_params {N ℓ : ℕ} (hℓ : 12 ≤ ℓ) (hN : 6 * ℓ + 4 ≤ N) : ∃ b M μ : ℕ,
    SpinRing.Params N ℓ b M μ ∧ (ℓ : ℝ) / 4 ≤ b ∧ (ℓ : ℝ) / 2 - 1 / 2 ≤ μ + 1 := by
  obtain ⟨μ, h1, h2⟩ := exists_radius (ℓ := ℓ) (by omega)
  refine ⟨ℓ / 3, ℓ + 3 * (ℓ / 3) - 2, μ, ⟨by omega, by omega, by omega, h1, hN⟩, ?_, h2⟩
  have : ℓ ≤ 4 * (ℓ / 3) := by omega
  have h3 : (ℓ : ℝ) ≤ 4 * ((ℓ / 3 : ℕ) : ℝ) := by exact_mod_cast this
  linarith

/-- `T⁵ e^{-2 (ln T)²}` is tiny -/
lemma tiny {T : ℝ} (hT : 0 < T) (hL : 400 ≤ Real.log T) {c : ℝ} (hc : 2 ≤ c) :
    T ^ 5 * Real.exp (1 - c * Real.log T ^ 2) ≤ 1 / 10 ^ 9 := by
  set L := Real.log T
  have e : T = Real.exp L := (Real.exp_log hT).symm
  have h1 : T ^ 5 * Real.exp (1 - c * L ^ 2) ≤ Real.exp (-40) := by
    rw [e, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast; nlinarith
  refine h1.trans ?_
  have h2 : Real.exp (-40) = (Real.exp 1 ^ 40)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  rw [h2, one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (10 : ℝ) ^ 9 ≤ 2 ^ 40 := by norm_num
    _ ≤ Real.exp 1 ^ 40 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        gcongr

namespace SpinRing

variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] [NeZero N]
  (R : SpinRing N 𝒜)

lemma E_quad (hN : 3 ≤ N) (hd : 0 < R.d) {s : ℝ} (hs : 0 ≤ s) : R.E s ≤ s ^ 2 / 8 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : ‖∑ x : ZMod N, R.b x 2 s‖ ≤ s * ‖R.J‖ := by
    rw [R.sum_b_eq]
    exact norm_intEvol_le (fun u => (R.skew_G (ne_succ hN) _).norm_evol u _) hs
  have h2 : ‖R.J‖ ^ 2 = N * R.d / 8 := by
    rw [← R.ip_self]
    nth_rewrite 1 [R.J_eq_Y (M := 1) le_rfl]
    rw [R.ip_Y_J _ le_rfl (by omega)]; simp
  rw [E, div_le_iff₀ (by positivity)]
  calc _ ≤ (s * ‖R.J‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := by rw [mul_pow, h2]; ring

/-- **Theorem 6.1(i) on the ring.** -/
theorem ring_one (hd : 0 < R.d) {T : ℝ} (hT : 0 < T) (hL : 400 ≤ Real.log T)
    (hN1 : 400 * T ≤ N) (hN2 : (N : ℝ) ≤ 401 * T) {s : ℝ} (hs1 : Real.log T ^ 2 ≤ s) (hs2 : s ≤ T) :
    s / 704.5 ≤ R.E s := by
  have hs3 : 160000 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  have hTT : 1 ≤ T := by linarith
  set ℓ := ⌈44 * s⌉₊ with hℓ
  have l1 : 44 * s ≤ ℓ := Nat.le_ceil _
  have l2 : (ℓ : ℝ) ≤ 44 * s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hℓ12 : 12 ≤ ℓ := by
    have : (12 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hNℓ : 6 * ℓ + 4 ≤ N := by
    have : 6 * (ℓ : ℝ) + 4 ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨b, M, μ, P, _, hμ⟩ := exists_params hℓ12 hNℓ
  have key := R.key_one hd P hs0.le
  -- the error term
  have herr : s * (N * eta μ s / 4) ≤ 1 / 10 ^ 6 := by
    have h1 := eta_le (μ := μ) hs0.le
    have h2 : Real.exp (9 * s - (μ + 1)) ≤ Real.exp (1 - 2 * Real.log T ^ 2) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 := tiny hT hL (le_refl 2)
    have h0 := eta_nonneg (μ := μ) hs0.le
    calc s * (N * eta μ s / 4) ≤ T * (401 * T * Real.exp (1 - 2 * Real.log T ^ 2) / 4) := by
          gcongr; exact h1.trans h2
      _ ≤ 101 * (T ^ 5 * Real.exp (1 - 2 * Real.log T ^ 2)) := by
          have h4 : T ^ 2 ≤ T ^ 5 := pow_le_pow_right₀ hTT (by norm_num)
          have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (1 - 2 * Real.log T ^ 2)).le
          have h6 := Real.exp_pos (1 - 2 * Real.log T ^ 2)
          nlinarith [mul_nonneg (sq_nonneg T) h6.le]
      _ ≤ 101 * (1 / 10 ^ 9) := by gcongr
      _ ≤ _ := by norm_num
  have hE := R.E_nonneg s
  have h1 : s * (1 / 8 - 1 / 10 ^ 6) ≤ Real.sqrt (ℓ / 4 * R.E s) := by
    rw [Real.sqrt_mul (by positivity)]
    refine le_trans ?_ key
    gcongr
  have h2 := (Real.le_sqrt (by norm_num; positivity) (by positivity)).1 h1
  have h3 : s ^ 2 * (1 / 8 - 1 / 10 ^ 6) ^ 2 ≤ (44 * s + 1) / 4 * R.E s := by
    calc _ = (s * (1 / 8 - 1 / 10 ^ 6)) ^ 2 := by ring
      _ ≤ _ := h2
      _ ≤ _ := by gcongr
  rw [div_le_iff₀ (by norm_num)]
  have h4 : s * ((44 * s + 1) / 4) ≤ (R.E s * 704.5) * ((44 * s + 1) / 4) := by
    have : s * ((44 * s + 1) / 4) ≤ 704.5 * (s ^ 2 * (1 / 8 - 1 / 10 ^ 6) ^ 2) := by
      norm_num; nlinarith
    calc _ ≤ _ := this
      _ ≤ 704.5 * ((44 * s + 1) / 4 * R.E s) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- the growth factor of the window bound -/
lemma growth {T : ℝ} (hT : 0 < T) (hL : 400 ≤ Real.log T) :
    ∃ m k : ℕ, 2 ≤ m ∧ 2 * (m : ℝ) ≤ 44 * m * Real.log T ^ 2 ∧
      T ≤ ((m : ℝ) / 2) ^ k ∧
      16 * 9 ^ k * (2 * (m : ℝ) ^ 2 + (44 * m * Real.log T ^ 2) ^ 3) * 10 ^ 9 ≤ GT T := by
  set L := Real.log T with hLdef
  set r := Real.sqrt L with hr
  have hL0 : 0 ≤ L := by linarith
  have hr2 : r ^ 2 = L := Real.sq_sqrt hL0
  have hr20 : 20 ≤ r := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have he1 : 1 ≤ Real.exp r := Real.one_le_exp (by linarith)
  set c := ⌈Real.exp r⌉₊ with hc
  have c1 : Real.exp r ≤ c := Nat.le_ceil _
  have c2 : (c : ℝ) ≤ 2 * Real.exp r := by
    linarith [(Nat.ceil_lt_add_one (a := Real.exp r) (by positivity)).le]
  set k := ⌈r⌉₊ with hk
  have k1 : r ≤ k := Nat.le_ceil _
  have k2 : (k : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ c := he1.trans c1
    exact_mod_cast this
  refine ⟨2 * c, k, by omega, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    push_cast
    have hc0 : (0 : ℝ) ≤ c := by positivity
    nlinarith [mul_nonneg hc0 (by linarith : (0:ℝ) ≤ L ^ 2 - 1)]
  · push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    calc T = Real.exp L := (Real.exp_log hT).symm
      _ ≤ Real.exp (k * r) := Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp r ^ k := Real.exp_nat_mul _ _
      _ ≤ (c : ℝ) ^ k := by gcongr
  · push_cast
    have r4 : r ^ 4 ≤ 24 * Real.exp r := by
      have h := Real.pow_div_factorial_le_exp r (by linarith) 4
      have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h4, div_le_iff₀ (by norm_num)] at h; linarith
    have hL4 : L ^ 2 = r ^ 4 := by rw [← hr2]; ring
    have h9 : (9 : ℝ) ^ k ≤ 27 * Real.exp (3 * r) := by
      have h3 : (9 : ℝ) ≤ Real.exp 3 := by
        have h := Real.quadratic_le_exp_of_nonneg (x := 3) (by norm_num)
        have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [h2]
        calc (9 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ _ := by gcongr
      have h27 : Real.exp 3 ≤ 27 := by
        have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc _ ≤ (3 : ℝ) ^ 3 := by gcongr; exact Real.exp_one_lt_three.le
          _ = 27 := by norm_num
      calc (9 : ℝ) ^ k ≤ Real.exp 3 ^ k := by gcongr
        _ = Real.exp (k * 3) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (3 + 3 * r) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 3 * Real.exp (3 * r) := Real.exp_add _ _
        _ ≤ _ := by gcongr
    have hB : 44 * (2 * (c : ℝ)) * L ^ 2 ≤ 4224 * Real.exp (2 * r) := by
      rw [hL4]
      have e2 : Real.exp (2 * r) = Real.exp r * Real.exp r := by rw [two_mul, Real.exp_add]
      rw [e2]
      calc 44 * (2 * (c : ℝ)) * r ^ 4 ≤ 44 * (2 * (2 * Real.exp r)) * (24 * Real.exp r) := by gcongr
        _ = _ := by ring
    have hB3 : (44 * (2 * (c : ℝ)) * L ^ 2) ^ 3 ≤ 4224 ^ 3 * Real.exp (6 * r) := by
      calc _ ≤ (4224 * Real.exp (2 * r)) ^ 3 := by gcongr
        _ = 4224 ^ 3 * Real.exp (6 * r) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hm2 : 2 * (2 * (c : ℝ)) ^ 2 ≤ 32 * Real.exp (6 * r) := by
      calc _ ≤ 2 * (2 * (2 * Real.exp r)) ^ 2 := by gcongr
        _ = 32 * Real.exp r ^ 2 := by ring
        _ = 32 * Real.exp (2 * r) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ _ := by gcongr; norm_num
    have e9 : Real.exp (3 * r) * Real.exp (6 * r) = Real.exp (9 * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hfin : (16 * 27 * (32 + 4224 ^ 3) * 10 ^ 9 : ℝ) ≤ Real.exp (3 * r) := by
      have : Real.exp 1 ^ 60 ≤ Real.exp (3 * r) := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      refine le_trans ?_ this
      have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc _ ≤ (2.7 : ℝ) ^ 60 := by norm_num
        _ ≤ _ := by gcongr
    calc _ ≤ 16 * (27 * Real.exp (3 * r))
          * (32 * Real.exp (6 * r) + 4224 ^ 3 * Real.exp (6 * r)) * 10 ^ 9 := by gcongr
      _ = (16 * 27 * (32 + 4224 ^ 3) * 10 ^ 9) * (Real.exp (3 * r) * Real.exp (6 * r)) := by ring
      _ ≤ Real.exp (3 * r) * Real.exp (9 * r) := by rw [e9]; gcongr
      _ = GT T := by rw [GT, ← Real.exp_add, ← hLdef, ← hr]; congr 1; ring

set_option maxHeartbeats 1000000 in
/-- **Theorem 6.1(ii) on the ring.** `V0`, `Em` are bounds for `E` on `[0, ℓ/44]` and
`[0, T]`. -/
theorem ring_two (hd : 0 < R.d) {T : ℝ} (hT : 0 < T) (hL : 400 ≤ Real.log T)
    (hN1 : 400 * T ≤ N) (hN2 : (N : ℝ) ≤ 401 * T) {ℓ : ℕ} (hℓ1 : 44 * Real.log T ^ 2 ≤ ℓ)
    (hℓ2 : (ℓ : ℝ) ≤ 44 * T) {V0 Em : ℝ} (hV0 : ∀ u : ℝ, 0 ≤ u → u ≤ ℓ / 44 → R.E u ≤ V0)
    (hV1 : 1 ≤ V0) (hEm : ∀ u, 0 ≤ u → u ≤ T → R.E u ≤ Em) (hEm2 : Em ≤ T ^ 2)
    (hcond : GT T * V0 * Em ≤ 4 * (ℓ : ℝ) ^ 3) : T ^ 2 / (64 * ℓ) ≤ R.E T := by
  set L := Real.log T with hLdef
  have hL2 : 160000 ≤ L ^ 2 := by nlinarith
  have hTT : 1 ≤ T := by linarith
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓ12 : 12 ≤ ℓ := by
    have : (12 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hNℓ : 6 * ℓ + 4 ≤ N := by
    have : 6 * (ℓ : ℝ) + 4 ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨b, M, μ, P, hb4, hμ⟩ := exists_params hℓ12 hNℓ
  obtain ⟨m, k, hm, hB0, hmk, hG⟩ := growth hT hL
  rw [← hLdef] at hB0 hG
  have hEm0 : 0 ≤ Em := (R.E_nonneg 0).trans (hEm 0 le_rfl hT.le)
  set s0 : ℝ := ℓ / 44 with hs0def
  have hs0 : 0 < s0 := by positivity
  have hs0L : L ^ 2 ≤ s0 := by rw [hs0def, le_div_iff₀ (by norm_num)]; linarith
  have hs0T : s0 ≤ T := by rw [hs0def, div_le_iff₀ (by norm_num)]; linarith
  set B0 := 44 * (m : ℝ) * L ^ 2 with hB0def
  set K := (m : ℝ) ^ 2 * (V0 + 1) + B0 ^ 3 with hK
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hB00 : 0 ≤ B0 := by positivity
  -- the window bound
  have hbℓ : 3 * (b : ℝ) ≤ ℓ := by exact_mod_cast P.hbℓ
  have hb0 : (0 : ℝ) < b := by linarith
  have hw := R.vv_bound hN3 hd hm (B0 := B0) (smax := s0) (Emax := V0) (K := K) hB0
    (fun u h0 h1 => hV0 u h0 h1) (by rw [hK]; linarith [pow_nonneg hB00 3])
    (by rw [hK]; linarith [mul_nonneg (sq_nonneg (m : ℝ)) (by linarith : (0:ℝ) ≤ V0 + 1)])
    (fun b' s' hs' h22 hBb hb'N => by
      have hb'L : 22 * L ^ 2 ≤ b' := by
        have : B0 / (2 * m) = 22 * L ^ 2 := by rw [hB0def]; field_simp; ring
        rwa [this] at hBb
      have hb'2 : 2 ≤ b' := by
        have : (2 : ℝ) ≤ b' := by linarith
        exact_mod_cast this
      obtain ⟨μ', h1, h2⟩ := exists_radius hb'2
      refine ⟨μ', h1, ?_⟩
      have h3 := eta_le (μ := μ') hs'
      have h4 : Real.exp (9 * s' - (μ' + 1)) ≤ Real.exp (1 - 2 * L ^ 2) :=
        Real.exp_le_exp.2 (by linarith)
      have h5 := tiny hT hL (le_refl 2)
      have h6 : s' ≤ 19 * T := by
        have : (b' : ℝ) ≤ N := by exact_mod_cast hb'N
        linarith
      have h0 := eta_nonneg (μ := μ') hs'
      calc 5 / 4 * N * s' ^ 2 * eta μ' s'
          ≤ 5 / 4 * (401 * T) * (19 * T) ^ 2 * Real.exp (1 - 2 * L ^ 2) := by
            gcongr; exact h3.trans h4
        _ = 5 / 4 * 401 * 19 ^ 2 * (T ^ 3 * Real.exp (1 - 2 * L ^ 2)) := by ring
        _ ≤ 5 / 4 * 401 * 19 ^ 2 * (T ^ 5 * Real.exp (1 - 2 * L ^ 2)) := by
            gcongr
            norm_num
        _ ≤ 5 / 4 * 401 * 19 ^ 2 * (1 / 10 ^ 9) := by gcongr
        _ ≤ 1 := by norm_num)
  set V := 16 * (9 ^ k * K) with hVdef
  have hV : ∀ u, 0 ≤ u → u ≤ s0 → R.vv b u ≤ V := by
    intro u h0 h1
    have h2 := R.vv_time hN3 b 4 (u / 4)
    have e : ((4 : ℕ) : ℝ) * (u / 4) = u := by push_cast; ring
    rw [e] at h2
    refine h2.trans ?_
    have h3 := hw k b (u / 4) P.hb (by have := P.hbℓ; omega) (by positivity) (by linarith)
      (by rw [hs0def, le_div_iff₀ (by norm_num)] at h1; linarith)
      (by
        have h5 : (b : ℝ) ≤ 15 * T := by linarith
        have h6 : 15 ≤ B0 := by
          have : (2 : ℝ) ≤ m := by exact_mod_cast hm
          rw [hB0def]; nlinarith
        calc (b : ℝ) ≤ 15 * T := h5
          _ ≤ _ := by gcongr)
    rw [hVdef]; push_cast
    calc _ ≤ (4 : ℝ) ^ 2 * (9 ^ k * K) := by gcongr
      _ = _ := by norm_num
  have key := R.key_two hd P (s0 := s0) (T := T) (V := V) (Em := Em) hs0 hT.le hV hEm
  -- size of `V`
  have hVG : V * 10 ^ 9 ≤ GT T * V0 := by
    have h1 : K ≤ (2 * (m : ℝ) ^ 2 + B0 ^ 3) * V0 := by
      rw [hK]
      have h2 := pow_nonneg hB00 3
      have h3 := sq_nonneg (m : ℝ)
      nlinarith [mul_nonneg h2 (by linarith : (0:ℝ) ≤ V0 - 1),
        mul_nonneg h3 (by linarith : (0:ℝ) ≤ V0 - 1)]
    calc V * 10 ^ 9 = 16 * 9 ^ k * K * 10 ^ 9 := by rw [hVdef]; ring
      _ ≤ 16 * 9 ^ k * ((2 * (m : ℝ) ^ 2 + B0 ^ 3) * V0) * 10 ^ 9 := by gcongr
      _ = (16 * 9 ^ k * (2 * (m : ℝ) ^ 2 + B0 ^ 3) * 10 ^ 9) * V0 := by ring
      _ ≤ _ := by gcongr
  have hKnn : 0 ≤ K := by rw [hK]; positivity
  have hVnn : 0 ≤ V := by rw [hVdef]; positivity
  -- `√(V/b) √Em ≤ ℓ / 7000`
  have hmain : Real.sqrt (V / b) * Real.sqrt Em ≤ ℓ / 7000 := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : V * Em * 10 ^ 9 ≤ 4 * (ℓ : ℝ) ^ 3 := by
      calc _ = (V * 10 ^ 9) * Em := by ring
        _ ≤ (GT T * V0) * Em := by gcongr
        _ ≤ _ := hcond
    rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
    have h2 : V * Em ≤ 4 * (ℓ : ℝ) ^ 3 / 10 ^ 9 := by rw [le_div_iff₀ (by norm_num)]; exact h1
    calc _ ≤ 4 * (ℓ : ℝ) ^ 3 / 10 ^ 9 := h2
      _ ≤ (ℓ / 7000) ^ 2 * (ℓ / 4) := by ring_nf; nlinarith [pow_pos hℓ0 3]
      _ ≤ _ := by gcongr
  -- exponentially small terms
  set η := eta μ s0 with hη
  have hη0 : 0 ≤ η := eta_nonneg hs0.le
  have hη1 : T ^ 5 * η ≤ 1 / 10 ^ 9 := by
    refine le_trans ?_ (tiny hT hL (le_refl 2))
    have h1 := eta_le (μ := μ) hs0.le
    have h2 : Real.exp (9 * s0 - (μ + 1)) ≤ Real.exp (1 - 2 * L ^ 2) :=
      Real.exp_le_exp.2 (by
        have : (ℓ : ℝ) = 44 * s0 := by rw [hs0def]; ring
        linarith)
    gcongr; exact h1.trans h2
  have hpow : ∀ n : ℕ, n ≤ 5 → T ^ n * η ≤ 1 / 10 ^ 9 := fun n hn =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hTT hn) hη0).trans hη1
  have hsq : Real.sqrt Em ≤ T := Real.sqrt_le_iff.2 ⟨hT.le, hEm2⟩
  have hsq0 := Real.sqrt_nonneg Em
  have t1 : s0 * (N * η / 4) ≤ 1 / 10 ^ 6 := by
    calc _ ≤ T * (401 * T * η / 4) := by gcongr
      _ = 401 / 4 * (T ^ 2 * η) := by ring
      _ ≤ 401 / 4 * (1 / 10 ^ 9) := by gcongr; exact hpow 2 (by norm_num)
      _ ≤ _ := by norm_num
  have hbinv : s0 / b ≤ 1 / 11 := by
    rw [div_le_div_iff₀ hb0 (by norm_num), hs0def]; linarith
  have t2 : DD N b μ s0 V * Real.sqrt Em / s0 ≤ 1 / 17 := by
    have h1 : DD N b μ s0 V * Real.sqrt Em / s0
        = (2 + 4 * (s0 / b)) * (Real.sqrt (V / b) * Real.sqrt Em) / s0
          + (2 * N * η + 4 * N * (s0 * η)) * Real.sqrt Em := by
      rw [DD, ← hη]; field_simp; ring
    rw [h1]
    have h2 : (2 + 4 * (s0 / b)) * (Real.sqrt (V / b) * Real.sqrt Em) / s0
        ≤ (2 + 4 * (1 / 11)) * (ℓ / 7000) / s0 := by gcongr
    have h3 : (2 + 4 * (1 / 11)) * ((ℓ : ℝ) / 7000) / s0 = 104 / 7000 := by
      rw [hs0def]; field_simp; norm_num
    have h4 : (2 * N * η + 4 * N * (s0 * η)) * Real.sqrt Em
        ≤ (2 * (401 * T) * η + 4 * (401 * T) * (T * η)) * T := by gcongr
    have h5 : (2 * (401 * T) * η + 4 * (401 * T) * (T * η)) * T
        = 802 * (T ^ 2 * η) + 1604 * (T ^ 3 * η) := by ring
    have h6 := hpow 2 (by norm_num); have h7 := hpow 3 (by norm_num)
    rw [h3] at h2
    rw [h5] at h4
    norm_num at *
    linarith
  have hX : T * (1 / 16) ≤ Real.sqrt (ℓ / 4) * Real.sqrt (R.E T) := by
    refine le_trans ?_ key
    gcongr
    norm_num at *
    linarith
  rw [← Real.sqrt_mul (by positivity)] at hX
  have h2 := (Real.le_sqrt (by positivity) (by have := R.E_nonneg T; positivity)).1 hX
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end SpinRing
end Superdiffusion
