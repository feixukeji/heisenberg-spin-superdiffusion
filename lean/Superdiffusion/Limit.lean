import Superdiffusion.Defs
import Superdiffusion.RingEv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# From rings to the infinite chain (paper: Lemma 2.2)
-/

open scoped BigOperators Matrix.Norms.Frobenius Matrix
open Filter MeasureTheory Topology

namespace Superdiffusion

open SpinRing

/-- shorthand for the matrix model -/
noncomputable abbrev Rm (N : ℕ) [NeZero N] : SpinRing N (Op (ZMod N)) := ringModel N

section
variable (N : ℕ) [NeZero N]

lemma Rm_d : (Rm N).d = 2 ^ N := by
  rw [SpinRing.d, ← (Rm N).ip_self]
  show ((1 : Op (ZMod N))ᴴ * 1).trace.re = _
  rw [Matrix.conjTranspose_one, mul_one, Matrix.trace_one, card_cfg, ZMod.card]
  norm_cast

lemma Rm_d_pos : 0 < (Rm N).d := by rw [Rm_d]; positivity

/-- `⟨j_x α_{-s}(j_0)⟩` when only the bonds in `B` are present -/
noncomputable def uu (B : Finset (ZMod N)) (x : ZMod N) (s : ℝ) : ℝ :=
  (Rm N).ip ((Rm N).j x 2) (evol (Complex.I • (Rm N).HB B) (-s) ((Rm N).j 0 2)) / 2 ^ N

variable {N}

lemma skI (hN : 3 ≤ N) (B : Finset (ZMod N)) : (Rm N).Skew (Complex.I • (Rm N).HB B) :=
  (Rm N).ip_comm_HB (ne_succ hN) B

/-- light cone, for both signs of the time -/
lemma lightCone_abs (hN : 3 ≤ N) (k : ℕ) (hk : 2 * k + 4 ≤ N) (s : ℝ) :
    ‖evol (Complex.I • (Rm N).HB Finset.univ) (-s) ((Rm N).j 0 2)
      - evol (Complex.I • (Rm N).HB (bonds 0 k)) (-s) ((Rm N).j 0 2)‖
      ≤ ‖(Rm N).j 0 2‖ * eta k |s| := by
  rcases le_total 0 s with hs | hs
  · have h := (Rm N).lightCone (c := -Complex.I) (by simp)
      (fun B => by rw [neg_smul]; exact (skI hN B).neg) ((Rm N).supp_j 0 2) k hk Finset.univ
      (Finset.subset_univ _) s hs
    simp only [neg_smul, evol_neg_gen] at h
    rwa [abs_of_nonneg hs]
  · have h := (Rm N).lightCone (c := Complex.I) (by simp)
      (fun B => skI hN B) ((Rm N).supp_j 0 2) k hk Finset.univ
      (Finset.subset_univ _) (-s) (by linarith)
    rwa [abs_of_nonpos hs]

lemma uu_sub_le (hN : 3 ≤ N) (k : ℕ) (hk : 2 * k + 4 ≤ N) (x : ZMod N) (s : ℝ) :
    |uu N Finset.univ x s - uu N (bonds 0 k) x s| ≤ eta k |s| / 8 := by
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [uu, uu, ← sub_div, ← map_sub, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  refine ((Rm N).abs_ip_le _ _).trans ?_
  have h1 := lightCone_abs hN k hk s
  have hj : ∀ x, ‖(Rm N).j x 2‖ = Real.sqrt ((Rm N).d / 8) := fun x => (Rm N).norm_j hN x 2
  rw [hj] at h1 ⊢
  calc _ ≤ Real.sqrt ((Rm N).d / 8) * (Real.sqrt ((Rm N).d / 8) * eta k |s|) := by gcongr
    _ = (Rm N).d / 8 * eta k |s| := by
        rw [← mul_assoc, Real.mul_self_sqrt (by have := (Rm N).d_nonneg; positivity)]
    _ = _ := by rw [Rm_d]; ring

lemma uu_bonds_zero (hN : 3 ≤ N) {k : ℕ} {x : ℤ} (h1 : (k : ℤ) + 2 ≤ |x|)
    (h2 : |x| + k + 2 ≤ N) (s : ℝ) : uu N (bonds 0 k) (x : ZMod N) s = 0 := by
  have hs : (Rm N).Supp 0 k (evol (Complex.I • (Rm N).HB (bonds 0 k)) (-s) ((Rm N).j 0 2)) :=
    Supp.evol (fun z hz => ((Rm N).supp_HB 0 k z hz).smul _)
      ((Rm N).supp_of_le (Nat.zero_le k) ((Rm N).supp_j 0 2)) _
  have ht : (Rm N).Triv (x : ZMod N)
      (evol (Complex.I • (Rm N).HB (bonds 0 k)) (-s) ((Rm N).j 0 2)) := by
    refine hs _ fun i hi1 hi2 he => ?_
    rw [zero_add] at he
    have h3 := abs_sub x i
    have : x = i := zcast_inj (by
      rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h1 h2 <;> rw [abs_lt] <;>
        constructor <;> omega) he
    rw [this] at h1
    rcases abs_cases i with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h1 <;> omega
  have hx := ne_succ hN (x : ZMod N)
  rw [uu, (Rm N).ip_comm]
  generalize evol (Complex.I • (Rm N).HB (bonds 0 k)) (-s) ((Rm N).j 0 2) = X at ht ⊢
  simp only [SpinRing.j, map_sub]
  rw [(Rm N).S_comm _ _ _ _ hx, (Rm N).S_comm _ _ _ _ hx,
    (Rm N).ip_triv_mul_S ht ((Rm N).triv_S hx _), (Rm N).ip_triv_mul_S ht ((Rm N).triv_S hx _)]
  simp

lemma uu_far (hN : 3 ≤ N) {x : ℤ} (h1 : 2 ≤ |x|) (h2 : 2 * |x| ≤ N) (s : ℝ) :
    |uu N Finset.univ (x : ZMod N) s| ≤ eta (|x| - 2).toNat |s| / 8 := by
  have h := uu_sub_le hN (|x| - 2).toNat (by omega) (x : ZMod N) s
  rwa [uu_bonds_zero hN (by omega) (by omega), sub_zero] at h

end

/-! ### Open chains inside rings -/

section openchain
variable {N : ℕ} [NeZero N]

/-- representative in `[-k, k+1]` of a site of the open chain -/
def rep (k : ℕ) (z : ZMod (2 * k + 2)) : ℤ :=
  if z.val ≤ k + 1 then (z.val : ℤ) else (z.val : ℤ) - (2 * k + 2)

lemma rep_mem (k : ℕ) (z : ZMod (2 * k + 2)) : -(k : ℤ) ≤ rep k z ∧ rep k z ≤ k + 1 := by
  have := ZMod.val_lt z
  unfold rep; split_ifs <;> omega

lemma rep_cast (k : ℕ) (z : ZMod (2 * k + 2)) : ((rep k z : ℤ) : ZMod (2 * k + 2)) = z := by
  have h0 : ((2 * k + 2 : ℤ) : ZMod (2 * k + 2)) = 0 := by
    have := ZMod.natCast_self (2 * k + 2); exact_mod_cast this
  unfold rep; split_ifs
  · simp
  · rw [Int.cast_sub, h0, sub_zero]; simp

lemma rep_of_mem {k : ℕ} {i : ℤ} (h1 : -(k : ℤ) ≤ i) (h2 : i ≤ k + 1) :
    rep k (i : ZMod (2 * k + 2)) = i := by
  have h3 := rep_mem k (i : ZMod (2 * k + 2))
  exact zcast_inj (N := 2 * k + 2) (by rw [abs_lt]; push_cast; constructor <;> omega)
    (rep_cast k _)

/-- the open chain as a segment of the ring -/
def seg (k : ℕ) (hk : 2 * k + 2 ≤ N) : ZMod (2 * k + 2) ↪ ZMod N where
  toFun z := ((rep k z : ℤ) : ZMod N)
  inj' z w h := by
    have hz := rep_mem k z; have hw := rep_mem k w
    have := zcast_inj (by rw [abs_lt]; constructor <;> omega) h
    rw [← rep_cast k z, this, rep_cast]

lemma seg_cast {k : ℕ} (hk : 2 * k + 2 ≤ N) {i : ℤ} (h1 : -(k : ℤ) ≤ i) (h2 : i ≤ k + 1) :
    seg k hk (i : ZMod (2 * k + 2)) = (i : ZMod N) := by
  show ((rep k (i : ZMod (2 * k + 2)) : ℤ) : ZMod N) = _
  rw [rep_of_mem h1 h2]

lemma seg_cast_succ {k : ℕ} (hk : 2 * k + 2 ≤ N) {i : ℤ} (h1 : -(k : ℤ) ≤ i) (h2 : i ≤ k) :
    seg k hk ((i : ZMod (2 * k + 2)) + 1) = (i : ZMod N) + 1 := by
  have := seg_cast hk (i := i + 1) (by omega) (by omega)
  push_cast at this; exact this

lemma emb_openH {k : ℕ} (hk : 2 * k + 2 ≤ N) :
    emb (seg k hk) (openH k) = (Rm N).HB (bonds 0 k) := by
  rw [openH, map_sum, SpinRing.HB, bonds, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.1 hi
    rw [zero_add, bond, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, emb_spin, emb_spin, seg_cast hk hi'.1 (by omega), seg_cast_succ hk hi'.1 hi'.2]
    rfl
  · intro i hi l hl h
    have hi' := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have hl' := Finset.mem_Icc.1 (Finset.mem_coe.1 hl)
    exact site_inj (by rw [abs_lt]; constructor <;> omega) h

lemma emb_cur {k : ℕ} (hk : 2 * k + 2 ≤ N) {i : ℤ} (h1 : -(k : ℤ) ≤ i) (h2 : i ≤ k) :
    emb (seg k hk) (cur (i : ZMod (2 * k + 2))) = (Rm N).j (i : ZMod N) 2 := by
  rw [cur, map_sub, map_mul, map_mul, emb_spin, emb_spin, emb_spin, emb_spin,
    seg_cast hk h1 (by omega), seg_cast_succ hk h1 h2]
  rfl

lemma cur_star {n : ℕ} [NeZero n] (hn : ∀ x : ZMod n, x ≠ x + 1) (x : ZMod n) :
    (cur x)ᴴ = cur x := by
  rw [cur, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [spin_star]
  rw [spin_comm _ _ (hn x).symm, spin_comm _ _ (hn x).symm]

/-- the open-chain correlation computed inside any ring that contains the chain -/
lemma corrk_eq (hN : 3 ≤ N) {k : ℕ} (hk : 2 * k + 2 ≤ N) {x : ℤ} (hx : |x| ≤ k) (s : ℝ) :
    corrk k x s = uu N (bonds 0 k) (x : ZMod N) s := by
  have hx' := abs_le.1 hx
  have h0 : emb (seg k hk) (cur (0 : ZMod (2 * k + 2))) = (Rm N).j 0 2 := by
    have := emb_cur hk (i := 0) (by omega) (by omega)
    simpa using this
  have e1 : emb (seg k hk) (heis (openH k) s (cur (x : ZMod (2 * k + 2))))
      = evol (Complex.I • (Rm N).HB (bonds 0 k)) s ((Rm N).j (x : ZMod N) 2) := by
    have := map_evol (emb (seg k hk)) (continuous_emb _) (Complex.I • openH k) s
      (cur (x : ZMod (2 * k + 2)))
    rw [map_smul, emb_openH, emb_cur hk hx'.1 hx'.2, evol_apply] at this
    rw [heis]; exact this
  rw [corrk, ← ntr_emb (seg k hk), map_mul, e1, h0, uu, ntr, ZMod.card]
  have h2 : ((2 : ℂ) ^ N) = ((2 ^ N : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.div_ofReal_re]
  congr 1
  rw [← (skI hN (bonds 0 k)).ip_evol_left, (Rm N).ip_comm]
  show _ = (((Rm N).j 0 2)ᴴ * _).trace.re
  have h3 : ((Rm N).j 0 2)ᴴ = (Rm N).j 0 2 := cur_star (ne_succ hN) 0
  rw [h3, Matrix.trace_mul_comm]

end openchain

/-! ### The thermodynamic limit -/

lemma eta_tendsto (s : ℝ) : Tendsto (fun k => eta k s) atTop (𝓝 0) := by
  have := (FloorSemiring.tendsto_pow_div_factorial_atTop (3 * s)).comp (tendsto_add_atTop_nat 1)
  exact this

lemma corrk_sub_le {k l : ℕ} (hkl : k ≤ l) {x : ℤ} (hx : |x| ≤ k) (s : ℝ) :
    |corrk l x s - corrk k x s| ≤ eta l |s| / 8 + eta k |s| / 8 := by
  have : NeZero (2 * l + 4) := ⟨by omega⟩
  have hN : 3 ≤ 2 * l + 4 := by omega
  rw [corrk_eq (N := 2 * l + 4) hN (k := l) (by omega) (by omega),
    corrk_eq (N := 2 * l + 4) hN (k := k) (by omega) hx]
  have h1 := uu_sub_le hN l (by omega) (x : ZMod (2 * l + 4)) s
  have h2 := uu_sub_le hN k (by omega) (x : ZMod (2 * l + 4)) s
  rw [abs_sub_comm] at h1
  calc _ ≤ _ := abs_sub_le _ (uu (2 * l + 4) Finset.univ (x : ZMod (2 * l + 4)) s) _
    _ ≤ _ := add_le_add h1 h2

/-- The limit defining the infinite-chain correlations exists. -/
theorem corrk_tendsto (x : ℤ) (s : ℝ) :
    Tendsto (fun k => corrk k x s) atTop (𝓝 (corrInf x s)) := by
  refine tendsto_nhds_limUnder ?_
  refine cauchySeq_tendsto_of_complete ?_
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  have h := (eta_tendsto |s|).eventually (gt_mem_nhds hε)
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  refine ⟨max K x.natAbs, fun l hl => ?_⟩
  have h1 := corrk_sub_le hl (x := x) (by
    have := le_max_right K x.natAbs; have := Int.abs_eq_natAbs x; omega) s
  rw [Real.dist_eq]
  have h2 := hK l ((le_max_left _ _).trans hl)
  have h3 := hK (max K x.natAbs) (le_max_left _ _)
  linarith

lemma corrInf_sub_corrk {k : ℕ} {x : ℤ} (hx : |x| ≤ k) (s : ℝ) :
    |corrInf x s - corrk k x s| ≤ eta k |s| / 8 := by
  have h1 : Tendsto (fun l => |corrk l x s - corrk k x s|) atTop
      (𝓝 |corrInf x s - corrk k x s|) := ((corrk_tendsto x s).sub_const _).abs
  have h2 : Tendsto (fun l => eta l |s| / 8 + eta k |s| / 8) atTop (𝓝 (0 / 8 + eta k |s| / 8)) :=
    ((eta_tendsto |s|).div_const 8).add_const _
  have := le_of_tendsto_of_tendsto h1 h2
    ((eventually_ge_atTop k).mono fun l hl => corrk_sub_le hl hx s)
  simpa using this

section
variable {N : ℕ} [NeZero N]

lemma corrInf_sub_uu (hN : 3 ≤ N) {k : ℕ} (hk : 2 * k + 4 ≤ N) {x : ℤ} (hx : |x| ≤ k) (s : ℝ) :
    |corrInf x s - uu N Finset.univ (x : ZMod N) s| ≤ eta k |s| / 4 := by
  have h1 := corrInf_sub_corrk hx s
  have h2 := uu_sub_le hN k hk (x : ZMod N) s
  rw [← corrk_eq hN (by omega) hx, abs_sub_comm] at h2
  calc _ ≤ _ := abs_sub_le _ (corrk k x s) _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

end

lemma corrInf_far {x : ℤ} (hx : 2 ≤ |x|) (s : ℝ) :
    |corrInf x s| ≤ eta (|x| - 2).toNat |s| / 8 := by
  have h2 : Tendsto (fun l => eta l |s| / 4 + eta (|x| - 2).toNat |s| / 8) atTop
      (𝓝 (0 / 4 + eta (|x| - 2).toNat |s| / 8)) := ((eta_tendsto |s|).div_const 4).add_const _
  rw [zero_div, zero_add] at h2
  refine ge_of_tendsto h2 ((eventually_ge_atTop x.natAbs).mono fun l hl => ?_)
  have : NeZero (2 * l + 4) := ⟨by omega⟩
  have hN : 3 ≤ 2 * l + 4 := by omega
  have hx' := Int.abs_eq_natAbs x
  have a1 := corrInf_sub_uu (N := 2 * l + 4) hN (k := l) le_rfl (x := x) (by omega) s
  have a2 := uu_far (N := 2 * l + 4) hN hx (by push_cast; omega) s
  have a3 := abs_add_le (corrInf x s - uu (2 * l + 4) Finset.univ (x : ZMod (2 * l + 4)) s)
    (uu (2 * l + 4) Finset.univ (x : ZMod (2 * l + 4)) s)
  rw [sub_add_cancel] at a3
  linarith

/-- the summable weight used to compare the ring with the infinite chain -/
noncomputable def wgt (x : ℤ) : ℝ := Real.exp (-(|x| : ℤ) / 2)

lemma summable_wgt : Summable wgt := by
  have h : Summable fun n : ℕ => Real.exp (-(n : ℝ) / 2) := by
    have := Real.summable_exp_nat_mul_iff.2 (show (-1 / 2 : ℝ) < 0 by norm_num)
    refine this.congr fun n => ?_
    congr 1; ring
  refine Summable.of_nat_of_neg ?_ ?_
  · refine h.congr fun n => ?_
    simp [wgt]
  · refine h.congr fun n => ?_
    simp [wgt]

noncomputable def Wc : ℝ := ∑' x : ℤ, wgt x

lemma wgt_nonneg (x : ℤ) : 0 ≤ wgt x := (Real.exp_pos _).le

lemma corrInf_bound (x : ℤ) (s : ℝ) :
    ‖corrInf x s‖ ≤ (Real.exp (9 * |s| + 1) + ‖corrInf 0 s‖ + ‖corrInf 1 s‖ + ‖corrInf (-1) s‖)
      * Real.exp 1 * wgt x := by
  have hn : ∀ y : ℤ, 0 ≤ ‖corrInf y s‖ := fun _ => norm_nonneg _
  have he := Real.exp_pos (9 * |s| + 1)
  by_cases hx : 2 ≤ |x|
  · have h1 := corrInf_far hx s
    have h2 := eta_le (μ := (|x| - 2).toNat) (abs_nonneg s)
    have h3 : (((|x| - 2).toNat : ℕ) : ℝ) = ((|x| : ℤ) : ℝ) - 2 := by
      have : (((|x| - 2).toNat : ℕ) : ℤ) = |x| - 2 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have h4 : (2 : ℝ) ≤ ((|x| : ℤ) : ℝ) := by exact_mod_cast hx
    have h5 : ‖corrInf x s‖ ≤ Real.exp (9 * |s| + 1) * wgt x := by
      rw [Real.norm_eq_abs, wgt, ← Real.exp_add]
      calc _ ≤ _ := h1
        _ ≤ eta (|x| - 2).toNat |s| := by
            have := eta_nonneg (μ := (|x| - 2).toNat) (abs_nonneg s); linarith
        _ ≤ _ := h2
        _ ≤ _ := Real.exp_le_exp.2 (by rw [h3]; linarith)
    have h6 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h7 := wgt_nonneg x
    calc _ ≤ _ := h5
      _ ≤ (Real.exp (9 * |s| + 1) + ‖corrInf 0 s‖ + ‖corrInf 1 s‖ + ‖corrInf (-1) s‖) * 1
          * wgt x := by
          rw [mul_one]
          gcongr
          linarith [hn 0, hn 1, hn (-1)]
      _ ≤ _ := by gcongr
  · push Not at hx
    have h8 : 1 ≤ Real.exp 1 * wgt x := by
      rw [wgt, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have : ((|x| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : |x| ≤ 1)
      linarith
    have h9 : x = 0 ∨ x = 1 ∨ x = -1 := by
      rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
    have h10 : ‖corrInf x s‖
        ≤ Real.exp (9 * |s| + 1) + ‖corrInf 0 s‖ + ‖corrInf 1 s‖ + ‖corrInf (-1) s‖ := by
      rcases h9 with rfl | rfl | rfl <;> linarith [hn 0, hn 1, hn (-1)]
    rw [mul_assoc]
    exact h10.trans (le_mul_of_one_le_right (by linarith [hn 0, hn 1, hn (-1)]) h8)

/-- The series defining `C(s)` converges absolutely. -/
theorem corrInf_summable (s : ℝ) : Summable fun x : ℤ => corrInf x s :=
  Summable.of_norm_bounded (summable_wgt.mul_left _) fun x => corrInf_bound x s

section
variable {N : ℕ} [NeZero N]

/-- the current correlation function of the ring -/
noncomputable def CN (N : ℕ) [NeZero N] (s : ℝ) : ℝ := ∑ x : ZMod N, uu N Finset.univ x s

/-- **Lemma 2.2**: the ring approximates the infinite chain. -/
theorem CC_sub_CN (hN : 6 ≤ N) (s : ℝ) :
    |CC s - CN N s| ≤ Wc * Real.exp (9 * |s| + 3 - N / 4) := by
  set h : ℕ := N / 2 with hh
  set I : Finset ℤ := Finset.Ico (-(h : ℤ)) (N - h) with hI
  have hN3 : 3 ≤ N := by omega
  -- the ring sum as a sum over representatives
  have e1 : CN N s = ∑ x ∈ I, uu N Finset.univ ((x : ℤ) : ZMod N) s := by
    rw [CN]
    symm
    refine Finset.sum_bij (fun (x : ℤ) _ => (x : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro x hx y hy hxy
      rw [hI, Finset.mem_Ico] at hx hy
      exact zcast_inj (by rw [abs_lt]; constructor <;> omega) hxy
    · intro z _
      have hv := ZMod.val_lt z
      by_cases hz : (z.val : ℤ) < N - h
      · exact ⟨z.val, by rw [hI, Finset.mem_Ico]; omega, by simp⟩
      · refine ⟨(z.val : ℤ) - N, by rw [hI, Finset.mem_Ico]; omega, ?_⟩
        push_cast; simp
  have e2 : CN N s = ∑' x : ℤ, if x ∈ I then uu N Finset.univ ((x : ℤ) : ZMod N) s else 0 := by
    rw [e1, tsum_eq_sum (s := I) (fun x hx => by rw [if_neg hx])]
    exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx]
  have hsumN : Summable fun x : ℤ => if x ∈ I then uu N Finset.univ ((x : ℤ) : ZMod N) s else 0 :=
    summable_of_ne_finset_zero (s := I) fun x hx => by rw [if_neg hx]
  set k := h - 2 with hk
  have hkR : (N : ℝ) / 2 - 1 / 2 - 2 ≤ k := by
    have : N ≤ 2 * k + 5 := by omega
    have : (N : ℝ) ≤ 2 * k + 5 := by exact_mod_cast this
    linarith
  set X := Real.exp (9 * |s| + 3 - N / 4) with hX
  have term : ∀ x : ℤ, ‖corrInf x s - (if x ∈ I then uu N Finset.univ ((x : ℤ) : ZMod N) s else 0)‖
      ≤ X * wgt x := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hxk : |x| ≤ k
    · have hxI : x ∈ I := by
        have := abs_le.1 hxk
        rw [hI, Finset.mem_Ico]; omega
      rw [if_pos hxI]
      have h1 := corrInf_sub_uu hN3 (k := k) (by omega) hxk s
      have h2 := eta_le (μ := k) (abs_nonneg s)
      have h0 := eta_nonneg (μ := k) (abs_nonneg s)
      have h3 : ((|x| : ℤ) : ℝ) ≤ k := by exact_mod_cast hxk
      calc _ ≤ _ := h1
        _ ≤ eta k |s| := by linarith
        _ ≤ _ := h2
        _ ≤ _ := by
            rw [hX, wgt, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith)
    · push Not at hxk
      have hx2 : 2 ≤ |x| := by omega
      have h1 := corrInf_far hx2 s
      have h2 := eta_le (μ := (|x| - 2).toNat) (abs_nonneg s)
      have h0 := eta_nonneg (μ := (|x| - 2).toNat) (abs_nonneg s)
      have h3 : (((|x| - 2).toNat : ℕ) : ℝ) = ((|x| : ℤ) : ℝ) - 2 := by
        have : (((|x| - 2).toNat : ℕ) : ℤ) = |x| - 2 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have h4 : (k : ℝ) + 1 ≤ ((|x| : ℤ) : ℝ) := by exact_mod_cast (by omega : (k : ℤ) + 1 ≤ |x|)
      have h5 : |corrInf x s - (if x ∈ I then uu N Finset.univ ((x : ℤ) : ZMod N) s else 0)|
          ≤ eta (|x| - 2).toNat |s| := by
        split_ifs with hxI
        · have h6 := uu_far hN3 hx2 (by
            rw [hI, Finset.mem_Ico] at hxI
            rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega) s
          have := abs_sub (corrInf x s) (uu N Finset.univ ((x : ℤ) : ZMod N) s)
          linarith
        · rw [sub_zero]; linarith
      calc _ ≤ _ := h5
        _ ≤ _ := h2
        _ ≤ _ := by
            rw [hX, wgt, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by rw [h3]; linarith)
  rw [CC, e2, ← (corrInf_summable s).tsum_sub hsumN, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded ((summable_wgt.mul_left X).hasSum) term).trans ?_
  rw [tsum_mul_left, Wc, mul_comm]

end

end Superdiffusion
