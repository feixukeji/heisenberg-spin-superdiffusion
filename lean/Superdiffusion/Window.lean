import Superdiffusion.Current
import Superdiffusion.Tri

/-!
# Variance of the current through a finite window (paper: Section 4)
-/

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Superdiffusion
namespace SpinRing
variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)
variable [CompleteSpace 𝒜] [NeZero N]

lemma triv_G_of_supp {μ : ℕ} {y : ZMod N} {A : 𝒜}
    (h : ∀ i : ℤ, -(μ : ℤ) ≤ i → i ≤ μ + 1 → R.Triv (y + (i : ZMod N)) A) :
    Commute (R.G (bonds y μ)) A := by
  refine Commute.smul_left (Commute.sum_left _ _ _ fun z hz => ?_) _
  obtain ⟨i, hi, rfl⟩ := mem_bonds.1 hz
  refine R.commute_h (h i hi.1 (by omega)) ?_
  have := h (i + 1) (by omega) (by omega)
  push_cast at this
  rwa [← add_assoc] at this

/-- truncated integrated currents with disjoint light cones are orthogonal -/
lemma ip_bt_bt (hN : 3 ≤ N) {μ : ℕ} {x y : ZMod N}
    (hxy : ∀ i : ℤ, |i| < 2 * μ + 2 → y ≠ x + (i : ZMod N)) (c : Fin 3) (s : ℝ) :
    R.ip (R.bt μ x c s) (R.bt μ y c s) = 0 := by
  have hT : ∀ i : ℤ, -(μ : ℤ) ≤ i → i ≤ μ + 1 → R.Triv (y + (i : ZMod N)) (R.bt μ x c s) := by
    intro i hi1 hi2
    refine R.supp_bt μ x c s _ fun k hk1 hk2 he => ?_
    refine hxy (k - i) (by rw [abs_lt]; constructor <;> omega) ?_
    push_cast
    rw [add_sub, ← he]; ring
  have hc := R.triv_G_of_supp hT
  have h0 : R.ip (R.bt μ x c s) (R.j y c) = 0 := by
    have t0 : R.Triv y (R.bt μ x c s) := by simpa using hT 0 (by omega) (by omega)
    have hy := ne_succ hN y
    simp only [j, map_sub]
    rw [R.S_comm y (y + 1) _ _ hy, R.S_comm y (y + 1) _ _ hy,
      R.ip_triv_mul_S t0 (R.triv_S hy _), R.ip_triv_mul_S t0 (R.triv_S hy _), sub_zero]
  have h1 : ∀ u, R.ip (R.bt μ x c s) (evol (R.G (bonds y μ)) u (R.j y c)) = 0 := fun u => by
    have := (R.skew_G (ne_succ hN) (bonds y μ)).ip_evol u (R.bt μ x c s) (R.j y c)
    rw [evol_eq_self hc] at this
    rw [this, h0]
  conv_lhs => rw [bt.eq_def (R := R) (x := y)]
  rw [intEvol, ← (R.ip (R.bt μ x c s)).intervalIntegral_comp_comm
    (intEvol_intervalIntegrable _ _ 0 s)]
  simp [h1]

/-- integrated currents with disjoint light cones are almost orthogonal -/
lemma abs_ip_b_b_le (hN : 3 ≤ N) {μ : ℕ} (hμ : 2 * μ + 4 ≤ N) {x y : ZMod N}
    (hxy : ∀ i : ℤ, |i| < 2 * μ + 2 → y ≠ x + (i : ZMod N)) (c : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    |R.ip (R.b x c s) (R.b y c s)| ≤ s ^ 2 * (R.d / 4) * eta μ s := by
  have hd := R.d_nonneg
  have hη := eta_nonneg (μ := μ) hs
  set J0 := Real.sqrt (R.d / 8) with hJ0
  have hJ : J0 * J0 = R.d / 8 := Real.mul_self_sqrt (by positivity)
  have hJ' : 0 ≤ J0 := Real.sqrt_nonneg _
  have e : R.ip (R.b x c s) (R.b y c s)
      = R.ip (R.b x c s - R.bt μ x c s) (R.b y c s)
        + R.ip (R.bt μ x c s) (R.b y c s - R.bt μ y c s) := by
    simp only [map_sub, sub_apply, R.ip_bt_bt hN hxy]; ring
  have nj : ∀ x, ‖R.j x c‖ = J0 := fun x => by
    rw [hJ0, ← R.norm_j_sq (ne_succ hN) x c, Real.sqrt_sq (norm_nonneg _)]
  have b1 := R.norm_b_sub_bt hN hμ x c hs
  have b2 := R.norm_b_sub_bt hN hμ y c hs
  have b3 := R.norm_b_le hN y c hs
  have b4 := R.norm_bt_le hN μ x c hs
  rw [nj] at b1 b2 b3 b4
  rw [e]
  calc _ ≤ |R.ip (R.b x c s - R.bt μ x c s) (R.b y c s)|
        + |R.ip (R.bt μ x c s) (R.b y c s - R.bt μ y c s)| := abs_add_le _ _
    _ ≤ (s * (J0 * eta μ s)) * (s * J0) + (s * J0) * (s * (J0 * eta μ s)) := by
        refine add_le_add ((R.abs_ip_le _ _).trans ?_) ((R.abs_ip_le _ _).trans ?_)
        · gcongr
        · gcongr
    _ = s ^ 2 * (2 * (J0 * J0)) * eta μ s := by ring
    _ = _ := by rw [hJ]; ring

/-- integrated current through a triangular window of half-width `a` centred at `x` -/
noncomputable def Wn (a : ℕ) (x : ZMod N) (c : Fin 3) (s : ℝ) : 𝒜 :=
  ∑ z ∈ Finset.Icc (-(a : ℤ)) a, tri a z • R.b (x + (z : ZMod N)) c s

/-- the kernel `z ↦ ⟨b_0, b_z⟩` -/
noncomputable def ker (s : ℝ) (z : ℤ) : ℝ := R.ip (R.b 0 2 s) (R.b (z : ZMod N) 2 s)

lemma ip_Wn (a : ℕ) (x : ZMod N) (s : ℝ) :
    ‖R.Wn a x 2 s‖ ^ 2 = ∑ z ∈ Finset.Icc (-(2 * a : ℤ)) (2 * a), corr a z * R.ker s z := by
  rw [← quad_eq, ← R.ip_self]
  simp only [Wn, map_sum, sum_apply, map_smul,
    smul_apply, smul_eq_mul]
  have key : ∀ u v : ℤ, R.ip (R.b (x + (u : ZMod N)) 2 s) (R.b (x + (v : ZMod N)) 2 s)
      = R.ker s (v - u) := fun u v => by
    have := R.ip_b_shift 0 ((v - u : ℤ) : ZMod N) (x + (u : ZMod N)) 2 s
    rw [ker, ← this]; congr 2
    · rw [zero_add]
    · push_cast; ring_nf
  have key' : ∀ u v : ℤ, R.ker s (u - v) = R.ker s (v - u) := fun u v => by
    rw [← key, ← key, R.ip_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [key, key']; ring

/-- the squared norm of a window, independent of its position and of the component -/
noncomputable def q (a : ℕ) (s : ℝ) : ℝ := ‖R.Wn a 0 2 s‖ ^ 2

lemma q_nonneg (a : ℕ) (s : ℝ) : 0 ≤ R.q a s := sq_nonneg _

lemma norm_Wn_sq (a : ℕ) (x : ZMod N) (c : Fin 3) (s : ℝ) : ‖R.Wn a x c s‖ ^ 2 = R.q a s := by
  have h2 : ∀ x, ‖R.Wn a x 2 s‖ ^ 2 = R.q a s := fun x => by rw [q, R.ip_Wn, R.ip_Wn]
  have hr : ∀ c, ‖R.Wn a x (c + 1) s‖ = ‖R.Wn a x c s‖ := fun c => by
    rw [← R.norm_rot (R.Wn a x c s)]
    simp only [Wn, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← R.rot_b, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  have h0 : ‖R.Wn a x 0 s‖ = ‖R.Wn a x 2 s‖ := hr 2
  have h1 : ‖R.Wn a x 1 s‖ = ‖R.Wn a x 0 s‖ := hr 0
  fin_cases c
  · show ‖R.Wn a x 0 s‖ ^ 2 = _; rw [h0, h2]
  · show ‖R.Wn a x 1 s‖ ^ 2 = _; rw [h1, h0, h2]
  · exact h2 x

lemma norm_Wn (a : ℕ) (x : ZMod N) (c : Fin 3) (s : ℝ) :
    ‖R.Wn a x c s‖ = Real.sqrt (R.q a s) := by
  rw [← R.norm_Wn_sq a x c s, Real.sqrt_sq (norm_nonneg _)]

lemma Wn_add (a : ℕ) (x : ZMod N) (c : Fin 3) (s t : ℝ) :
    R.Wn a x c (s + t) = R.Wn a x c s + evol (R.G Finset.univ) s (R.Wn a x c t) := by
  simp only [Wn, map_sum, map_smul, R.b_add, smul_add, Finset.sum_add_distrib]

lemma b_zero (x : ZMod N) (c : Fin 3) : R.b x c 0 = 0 := intEvol_zero _ _

/-- splitting the time interval into `n` pieces -/
lemma q_time (hN : 3 ≤ N) (a n : ℕ) (s : ℝ) : R.q a (n * s) ≤ (n : ℝ) ^ 2 * R.q a s := by
  have h : ‖R.Wn a 0 2 (n * s)‖ ≤ n * ‖R.Wn a 0 2 s‖ := by
    induction n with
    | zero => simp [Wn, R.b_zero]
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) * s = n * s + s := by push_cast; ring
      rw [e, Wn_add]
      refine (norm_add_le _ _).trans ?_
      rw [(R.skew_G (ne_succ hN) _).norm_evol]
      push_cast; linarith
  rw [q, q, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma sum_ker (hN : 3 ≤ N) {μ : ℕ} (hμ : 4 * μ + 4 ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    |‖∑ x : ZMod N, R.b x 2 s‖ ^ 2 / N
      - ∑ z ∈ Finset.Ioo (-((2 * μ + 2 : ℕ) : ℤ)) (2 * μ + 2 : ℕ), R.ker s z|
      ≤ N * (s ^ 2 * (R.d / 4) * eta μ s) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e1 : ‖∑ x : ZMod N, R.b x 2 s‖ ^ 2 / N = ∑ y : ZMod N, R.ip (R.b 0 2 s) (R.b y 2 s) := by
    rw [← R.ip_self]
    simp only [map_sum, sum_apply]
    have : ∀ x : ZMod N, ∑ y : ZMod N, R.ip (R.b x 2 s) (R.b y 2 s)
        = ∑ y : ZMod N, R.ip (R.b 0 2 s) (R.b y 2 s) := fun x => by
      rw [← Equiv.sum_comp (Equiv.addRight x)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := R.ip_b_shift 0 y x 2 s
      rw [zero_add] at this
      exact this
    first
    | simp only [this]
    | (rw [Finset.sum_comm]; simp only [this])
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  set I := Finset.Ioo (-((2 * μ + 2 : ℕ) : ℤ)) (2 * μ + 2 : ℕ) with hI
  have hinj : Set.InjOn (fun z : ℤ => (z : ZMod N)) I := by
    intro z hz w hw h
    simp only [hI, Finset.coe_Ioo, Set.mem_Ioo] at hz hw
    exact zcast_inj (by rw [abs_lt]; push_cast at hz hw; constructor <;> omega) h
  have e2 : ∑ z ∈ I, R.ker s z
      = ∑ y ∈ I.image (fun z : ℤ => (z : ZMod N)), R.ip (R.b 0 2 s) (R.b y 2 s) := by
    rw [Finset.sum_image hinj]; rfl
  have hε : 0 ≤ s ^ 2 * (R.d / 4) * eta μ s := by
    have := R.d_nonneg; have := eta_nonneg (μ := μ) hs; positivity
  rw [e1, e2, ← Finset.sum_sdiff (Finset.subset_univ (I.image fun z : ℤ => (z : ZMod N))),
    add_sub_cancel_right]
  calc _ ≤ ∑ y ∈ Finset.univ \ I.image (fun z : ℤ => (z : ZMod N)),
        s ^ 2 * (R.d / 4) * eta μ s := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
        refine R.abs_ip_b_b_le hN (by omega) (fun i hi he => ?_) 2 hs
        refine (Finset.mem_sdiff.1 hy).2 (Finset.mem_image.2 ⟨i, ?_, by rw [he, zero_add]⟩)
        rw [hI, Finset.mem_Ioo]
        have := abs_lt.1 hi
        push_cast; constructor <;> omega
    _ ≤ ∑ _y : ZMod N, s ^ 2 * (R.d / 4) * eta μ s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hε
    _ = _ := by simp [ZMod.card]

/-- normalised window variance `v = q / (d a³)` -/
noncomputable def vv (a : ℕ) (s : ℝ) : ℝ := R.q a s / (R.d * (a : ℝ) ^ 3)

lemma vv_nonneg (a : ℕ) (s : ℝ) : 0 ≤ R.vv a s :=
  div_nonneg (R.q_nonneg _ _) (mul_nonneg R.d_nonneg (by positivity))

/-- comparison of two widths, for the current -/
theorem vv_scale (hN : 3 ≤ N) (hd : 0 < R.d) {μ b' b : ℕ} (hμ : 2 * μ + 2 ≤ b')
    (hb : 2 * b' ≤ b) (hbN : 2 * b + b' ≤ N) {s : ℝ} (hs : 0 ≤ s) :
    R.vv b s ≤ R.E s + 8 * (b' / b : ℝ) ^ 2 * R.vv (2 * b') s
      + 5 / 4 * N * s ^ 2 * eta μ s := by
  set ε := s ^ 2 * (R.d / 4) * eta μ s with hε
  have hη := eta_nonneg (μ := μ) hs
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hb'0 : (0 : ℝ) < b' := by exact_mod_cast (by omega : 0 < b')
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have key := window_lemma (c := R.ker s) (L := 2 * μ + 2) (b' := b') (b := b) (ε := ε)
    (e := ‖∑ x : ZMod N, R.b x 2 s‖ ^ 2 / N) (n := N) hμ (by omega) hb hε0
    (fun z hz1 hz2 => by
      refine R.abs_ip_b_b_le hN (by omega) (fun i hi he => ?_) 2 hs
      rw [zero_add] at he
      have h1 := abs_lt.1 hi
      have h2 := abs_le.1 hz2
      have : z = i := zcast_inj (by rw [abs_lt]; constructor <;> omega) he
      rw [this] at hz1; push_cast at hz1; omega)
    (R.sum_ker hN (by omega) hs) (by positivity) (by exact_mod_cast (by omega : 2 * b ≤ N))
    (q := fun a => R.q a s) (fun a => R.ip_Wn a 0 s) (fun a => R.q_nonneg a s)
  have hE : ‖∑ x : ZMod N, R.b x 2 s‖ ^ 2 / N = R.E s * R.d := by
    rw [E]; field_simp
  rw [hE] at key
  have hE0 : 0 ≤ R.E s := by unfold E; positivity
  have hcA := cA_le (b := b) (by omega)
  have h2 : R.q (2 * b') s = R.vv (2 * b') s * (R.d * (2 * b' : ℝ) ^ 3) := by
    rw [vv]; push_cast; field_simp
  rw [vv, div_le_iff₀ (by positivity)]
  calc R.q b s ≤ _ := key
    _ ≤ (b : ℝ) ^ 3 * (R.E s * R.d) + (b / b' : ℝ) * R.q (2 * b') s + 5 * (b : ℝ) ^ 3 * N * ε := by
        have : 0 ≤ R.E s * R.d := by positivity
        gcongr
    _ = _ := by
        rw [h2, hε]; field_simp; ring

lemma vv_time (hN : 3 ≤ N) (a n : ℕ) (s : ℝ) : R.vv a (n * s) ≤ (n : ℝ) ^ 2 * R.vv a s := by
  rw [vv, vv, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (R.q_time hN a n s) (mul_nonneg R.d_nonneg (by positivity))

/-- trivial bound -/
lemma vv_trivial (hN : 3 ≤ N) (hd : 0 < R.d) {a : ℕ} (ha : 1 ≤ a) {s : ℝ} (hs : 0 ≤ s) :
    R.vv a s ≤ a * s ^ 2 / 8 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : ‖R.Wn a 0 2 s‖ ≤ (a : ℝ) ^ 2 * (s * Real.sqrt (R.d / 8)) := by
    rw [← sum_tri, Finset.sum_mul, Wn]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (tri_nonneg _ _)
    have := R.norm_b_le hN (0 + (z : ZMod N)) 2 hs
    rwa [← R.norm_j_sq (ne_succ hN) (0 + (z : ZMod N)) 2, Real.sqrt_sq (norm_nonneg _)]
  have h2 : R.q a s ≤ ((a : ℝ) ^ 2 * (s * Real.sqrt (R.d / 8))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : ((a : ℝ) ^ 2 * (s * Real.sqrt (R.d / 8))) ^ 2 = (a : ℝ) ^ 4 * s ^ 2 * (R.d / 8) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [h3] at h2
  rw [vv, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h2
    _ = _ := by ring

/-- **Window variance** (paper: Proposition 4.3), before the choice of parameters. -/
theorem vv_bound (hN : 3 ≤ N) (hd : 0 < R.d) {m : ℕ} (hm : 2 ≤ m) {B0 smax Emax K : ℝ}
    (hB0 : 2 * (m : ℝ) ≤ B0) (hE : ∀ u, 0 ≤ u → u ≤ smax → R.E u ≤ Emax)
    (hK1 : (m : ℝ) ^ 2 * (Emax + 1) ≤ K) (hK2 : B0 ^ 3 ≤ K)
    (herr : ∀ (b' : ℕ) (s : ℝ), 0 ≤ s → 22 * s ≤ b' → B0 / (2 * m) ≤ b' → b' ≤ N →
      ∃ μ : ℕ, 2 * μ + 2 ≤ b' ∧ 5 / 4 * N * s ^ 2 * eta μ s ≤ 1) :
    ∀ (k : ℕ) (b : ℕ) (s : ℝ), 1 ≤ b → 3 * b ≤ N → 0 ≤ s → s ≤ smax → 44 * s ≤ b →
      (b : ℝ) ≤ B0 * ((m : ℝ) / 2) ^ k → R.vv b s ≤ 9 ^ k * K := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hB00 : 0 ≤ B0 := by linarith
  have hK0 : 0 ≤ K := le_trans (by positivity) hK2
  have base : ∀ (b : ℕ) (s : ℝ), 1 ≤ b → 0 ≤ s → 44 * s ≤ b → (b : ℝ) ≤ B0 → R.vv b s ≤ K := by
    intro b s hb hs h44 hbB
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    refine (R.vv_trivial hN hd hb hs).trans ?_
    calc (b : ℝ) * s ^ 2 / 8 ≤ b * b ^ 2 / 1 := by
          have : s ≤ b := by linarith
          gcongr; norm_num
      _ = (b : ℝ) ^ 3 := by ring
      _ ≤ B0 ^ 3 := by gcongr
      _ ≤ K := hK2
  intro k
  induction k with
  | zero =>
    intro b s hb _ hs _ h44 hbB
    simpa using base b s hb hs h44 (by simpa using hbB)
  | succ k ih =>
    intro b s hb hbN hs hsm h44 hbB
    have h9 : (1 : ℝ) ≤ 9 ^ (k + 1) := one_le_pow₀ (by norm_num)
    by_cases hbb : (b : ℝ) ≤ B0
    · exact (base b s hb hs h44 hbb).trans (le_mul_of_one_le_left hK0 h9)
    push Not at hbb
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    set b' := ⌈(b : ℝ) / (2 * m)⌉₊ with hb'
    have l1 : (b : ℝ) / (2 * m) ≤ b' := Nat.le_ceil _
    have l2 : (b' : ℝ) ≤ b / m := by
      have h := (Nat.ceil_lt_add_one (a := (b : ℝ) / (2 * m)) (by positivity)).le
      have : (1 : ℝ) ≤ b / (2 * m) := by rw [le_div_iff₀ (by positivity)]; linarith
      calc (b' : ℝ) ≤ b / (2 * m) + 1 := h
        _ ≤ b / (2 * m) + b / (2 * m) := by linarith
        _ = b / m := by field_simp; ring
    have l3 : 2 * (b' : ℝ) ≤ b := by
      have : (b : ℝ) / m ≤ b / 2 := by gcongr
      linarith
    have l3' : 2 * b' ≤ b := by exact_mod_cast l3
    have l4 : (0 : ℝ) < b' := lt_of_lt_of_le (by positivity) l1
    have l4' : 0 < b' := by exact_mod_cast l4
    set t := s / m with ht
    have hst : s = m * t := by rw [ht]; field_simp
    have ht0 : 0 ≤ t := by positivity
    have hts : t ≤ s := by rw [hst]; nlinarith
    have h22 : 22 * t ≤ b' := by
      refine le_trans ?_ l1
      rw [ht, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    obtain ⟨μ, hμ, hμe⟩ := herr b' t ht0 h22
      (le_trans (by gcongr) l1) (by omega)
    have h1 := R.vv_scale hN hd hμ l3' (by omega) ht0
    have h2 := ih (2 * b') t (by omega) (by omega) ht0 (hts.trans hsm)
      (by push_cast; linarith) (by
        push_cast
        have : 2 * (b' : ℝ) ≤ 2 * (b / m) := by linarith
        refine this.trans ?_
        rw [pow_succ] at hbB
        have h5 : 2 * ((b : ℝ) / m) ≤ 2 * ((B0 * ((m / 2) ^ k * (m / 2))) / m) := by gcongr
        refine h5.trans (le_of_eq ?_)
        field_simp)
    have h3 := R.vv_time hN b m t
    rw [← hst] at h3
    have h4 : (m : ℝ) ^ 2 * (b' / b : ℝ) ^ 2 ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (by positivity) ?_
      rw [mul_div_assoc', div_le_one (by linarith)]
      rw [le_div_iff₀ (by linarith)] at l2
      linarith
    have hv := R.vv_nonneg (2 * b') t
    calc R.vv b s ≤ (m : ℝ) ^ 2 * R.vv b t := h3
      _ ≤ (m : ℝ) ^ 2 * (Emax + 8 * (b' / b : ℝ) ^ 2 * R.vv (2 * b') t + 1) := by
          have := hE t ht0 (hts.trans hsm)
          gcongr
          linarith
      _ = (m : ℝ) ^ 2 * (Emax + 1) + 8 * ((m : ℝ) ^ 2 * (b' / b : ℝ) ^ 2) * R.vv (2 * b') t := by
          ring
      _ ≤ K + 8 * 1 * (9 ^ k * K) := by gcongr
      _ ≤ 9 ^ (k + 1) * K := by
          have : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
          rw [pow_succ]; nlinarith

end SpinRing
end Superdiffusion
