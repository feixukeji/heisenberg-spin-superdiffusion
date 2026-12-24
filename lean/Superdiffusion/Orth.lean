import Superdiffusion.Eom

/-!
# Orthogonality of the terms `P_y × S_y` and the norm of `𝒴_w`
-/

open scoped BigOperators

namespace Superdiffusion
namespace SpinRing

variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

/-- `A` is supported on the sites `y + σ i`, `1 ≤ i ≤ M` (`σ = ±1`: right or left of `y`). -/
def Side (σ : ℤ) (M : ℕ) (y : ZMod N) (A : 𝒜) : Prop :=
  ∀ z : ZMod N, (∀ i : ℤ, 1 ≤ i → i ≤ M → z ≠ y + ((σ * i : ℤ) : ZMod N)) → R.Triv z A

variable {R}
lemma Side.mono {σ : ℤ} {M M' : ℕ} {y : ZMod N} {A : 𝒜} (h : R.Side σ M y A) (hM : M ≤ M') :
    R.Side σ M' y A := fun z hz => h z fun i h1 h2 => hz i h1 (by omega)
lemma Side.neg {σ : ℤ} {M : ℕ} {y : ZMod N} {A : 𝒜} (h : R.Side σ M y A) :
    R.Side σ M y (-A) := fun z hz => (h z hz).neg
lemma Side.add {σ : ℤ} {M : ℕ} {y : ZMod N} {A B : 𝒜} (h : R.Side σ M y A)
    (h' : R.Side σ M y B) : R.Side σ M y (A + B) := fun z hz => (h z hz).add (h' z hz)
lemma Side.sub {σ : ℤ} {M : ℕ} {y : ZMod N} {A B : 𝒜} (h : R.Side σ M y A)
    (h' : R.Side σ M y B) : R.Side σ M y (A - B) := fun z hz => (h z hz).sub (h' z hz)
lemma Side.mul {σ : ℤ} {M : ℕ} {y : ZMod N} {A B : 𝒜} (h : R.Side σ M y A)
    (h' : R.Side σ M y B) : R.Side σ M y (A * B) := fun z hz => (h z hz).mul (h' z hz)
lemma side_zero {σ : ℤ} {M : ℕ} {y : ZMod N} : R.Side σ M y 0 := fun _ _ => triv_zero

lemma Side.triv_self {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {M : ℕ} (hM : 2 * M < N) {y : ZMod N} {A : 𝒜}
    (h : R.Side σ M y A) : R.Triv y A := h y fun i h1 h2 he => by
  have : (0 : ℤ) = σ * i := site_inj (N := N) (x := y)
    (by rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> omega) (by simpa using he)
  rcases hσ with rfl | rfl <;> omega
variable (R)

/-- One of two one-sided blocks avoids the other's end point. -/
lemma side_dichotomy {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {M : ℕ} (hM : 2 * M < N) (y y' : ZMod N) :
    (∀ i : ℤ, 1 ≤ i → i ≤ M → y' ≠ y + ((σ * i : ℤ) : ZMod N)) ∨
    (∀ i : ℤ, 1 ≤ i → i ≤ M → y ≠ y' + ((σ * i : ℤ) : ZMod N)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨i, hi1, hi2, e1⟩, ⟨k, hk1, hk2, e2⟩⟩ := hcon
  have e3 : y + ((0 : ℤ) : ZMod N) = y + ((σ * i + σ * k : ℤ) : ZMod N) := by
    push_cast at e1 e2 ⊢
    rw [add_zero, ← add_assoc, ← e1]; exact e2
  have := site_inj (N := N) (x := y)
    (by rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> omega) e3
  rcases hσ with rfl | rfl <;> omega

/-- the block operator `∑_c Q_c S_y^c` -/
def blk (Q : Fin 3 → 𝒜) (y : ZMod N) : 𝒜 := ∑ c, Q c * R.S y c

lemma ip_blk_same {y : ZMod N} {Q Q' : Fin 3 → 𝒜} (h : ∀ c, R.Triv y (Q c))
    (h' : ∀ c, R.Triv y (Q' c)) :
    R.ip (R.blk Q y) (R.blk Q' y) = (1 / 4) * ∑ c, R.ip (Q c) (Q' c) := by
  simp only [blk, map_sum, sum_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · exact R.ip_mul_S_mul_S_same _ _ _
  · intro b _ hb
    exact R.ip_mul_S_mul_S (h _) (h' _) hb
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ip_blk_diff {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {M : ℕ} (hM : 2 * M < N) {y y' : ZMod N}
    (hy : y ≠ y') {Q Q' : Fin 3 → 𝒜} (h : ∀ c, R.Side σ M y (Q c))
    (h' : ∀ c, R.Side σ M y' (Q' c)) : R.ip (R.blk Q y) (R.blk Q' y') = 0 := by
  rcases side_dichotomy hσ hM y y' with hd | hd
  · have t : R.Triv y' (R.blk Q y) :=
      Triv.sum fun c _ => (h c y' hd).mul (R.triv_S hy.symm c)
    change R.ip (R.blk Q y) (∑ c, Q' c * R.S y' c) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun c _ => R.ip_triv_mul_S t ((h' c).triv_self hσ hM) c
  · have t : R.Triv y (R.blk Q' y') :=
      Triv.sum fun c _ => (h' c y hd).mul (R.triv_S hy c)
    rw [R.ip_comm]
    change R.ip (R.blk Q' y') (∑ c, Q c * R.S y c) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun c _ => R.ip_triv_mul_S t ((h c).triv_self hσ hM) c

lemma ip_sum_blk [NeZero N] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {M : ℕ} (hM : 2 * M < N)
    {Q Q' : ZMod N → Fin 3 → 𝒜} (h : ∀ y c, R.Side σ M y (Q y c))
    (h' : ∀ y c, R.Side σ M y (Q' y c)) :
    R.ip (∑ y, R.blk (Q y) y) (∑ y, R.blk (Q' y) y)
      = ∑ y : ZMod N, (1 / 4) * ∑ c, R.ip (Q y c) (Q' y c) := by
  simp only [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [R.ip_blk_same (fun c => (h y c).triv_self hσ hM) (fun c => (h' y c).triv_self hσ hM)]
  · intro b _ hb
    exact R.ip_blk_diff hσ hM hb (h b) (h' y)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- if every block has norm at most `β`, the sum over the ring has norm at most `√N β` -/
lemma norm_sum_blk_le [NeZero N] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {M : ℕ} (hM : 2 * M < N)
    {Q : ZMod N → Fin 3 → 𝒜} (h : ∀ y c, R.Side σ M y (Q y c)) {β : ℝ}
    (hβ : ∀ y, ‖R.blk (Q y) y‖ ≤ β) :
    ‖∑ y, R.blk (Q y) y‖ ≤ Real.sqrt N * β := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0)
  have e : ‖∑ y, R.blk (Q y) y‖ ^ 2 = ∑ y : ZMod N, ‖R.blk (Q y) y‖ ^ 2 := by
    rw [← R.ip_self, R.ip_sum_blk hσ hM h h]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← R.ip_self, R.ip_blk_same (fun c => (h y c).triv_self hσ hM)
      (fun c => (h y c).triv_self hσ hM)]
  have h2 : ‖∑ y, R.blk (Q y) y‖ ^ 2 ≤ (Real.sqrt N * β) ^ 2 := by
    rw [e, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc _ ≤ ∑ _y : ZMod N, β ^ 2 := by
          refine Finset.sum_le_sum fun y _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hβ y) 2
      _ = N * β ^ 2 := by simp [ZMod.card]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2

/-- `cr u (S y)` as a block -/
def crQ (u : Fin 3 → 𝒜) : Fin 3 → 𝒜 := ![-u 1, u 0, 0]

lemma cr_eq_blk (u : Fin 3 → 𝒜) (y : ZMod N) : cr u (R.S y) = R.blk (crQ u) y := by
  simp only [cr, blk, crQ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  noncomm_ring

lemma side_crQ {σ : ℤ} {M : ℕ} {y : ZMod N} {u : Fin 3 → 𝒜} (h : ∀ c, R.Side σ M y (u c)) :
    ∀ c, R.Side σ M y (crQ u c) := by
  intro c
  fin_cases c
  · exact (h 1).neg
  · exact h 0
  · exact side_zero

/-- the squared norm of the identity (the dimension of the Hilbert space) -/
noncomputable def d (_ : SpinRing N 𝒜) : ℝ := ‖(1 : 𝒜)‖ ^ 2

lemma d_nonneg : 0 ≤ R.d := sq_nonneg _

lemma ip_S_S (x : ZMod N) (a : Fin 3) : R.ip (R.S x a) (R.S x a) = R.d / 4 := by
  have := R.ip_mul_S_mul_S_same (z := x) 1 1 a
  rw [one_mul, R.ip_self 1] at this
  rw [this, d]; ring

lemma ip_S_S_ne {x y : ZMod N} (hxy : x ≠ y) (a b : Fin 3) : R.ip (R.S x a) (R.S y b) = 0 := by
  have := R.ip_triv_mul_S (z := y) (X := R.S x a) (Z := 1) (R.triv_S hxy.symm a) triv_one b
  rwa [one_mul] at this

section
variable [NeZero N]

/-- the `y`-block of `𝒴_w` -/
noncomputable def YQ (w : ℕ → ℝ) (M : ℕ) (y : ZMod N) : Fin 3 → 𝒜 :=
  ∑ r ∈ Finset.range M, w (r + 1) • R.S (y - ((r + 1 : ℕ) : ZMod N))

lemma Y_eq (w : ℕ → ℝ) (M : ℕ) : R.Y w M = ∑ y, R.blk (crQ (R.YQ w M y)) y := by
  simp only [← R.cr_eq_blk]
  simp only [Y, YQ, cr_sum_left, cr_smul_left]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight ((r + 1 : ℕ) : ZMod N))
      (fun y => w (r + 1) • cr (R.S (y - ((r + 1 : ℕ) : ZMod N))) (R.S y))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]

omit [NeZero N] in
lemma side_YQ (w : ℕ → ℝ) (M : ℕ) (y : ZMod N) (c : Fin 3) :
    R.Side (-1) M y (R.YQ w M y c) := by
  intro z hz
  rw [YQ, Finset.sum_apply]
  refine Triv.sum fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  refine Triv.rsmul (R.triv_S ?_ c) _
  have := hz (r + 1) (by omega) (by omega)
  push_cast at this ⊢
  rwa [neg_one_mul, ← sub_eq_add_neg] at this

omit [NeZero N] in
lemma ip_YQ (w w' : ℕ → ℝ) {M : ℕ} (hM : 2 * M < N) (y : ZMod N) (c : Fin 3) :
    R.ip (R.YQ w M y c) (R.YQ w' M y c)
      = R.d / 4 * ∑ r ∈ Finset.range M, w (r + 1) * w' (r + 1) := by
  simp only [YQ, Finset.sum_apply, Pi.smul_apply, map_sum, sum_apply,
    map_smul, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  rw [Finset.sum_eq_single r]
  · rw [R.ip_S_S]; ring
  · intro b hb hbr
    have hb' := Finset.mem_range.1 hb
    have : y - ((b + 1 : ℕ) : ZMod N) ≠ y - ((r + 1 : ℕ) : ZMod N) := fun h => by
      have h1 : (((b + 1 : ℕ) : ℤ) : ZMod N) = ((r + 1 : ℕ) : ℤ) := by
        push_cast; push_cast at h; exact sub_right_injective h
      have := zcast_inj (by rw [abs_lt]; push_cast; constructor <;> omega) h1
      omega
    rw [R.ip_S_S_ne this]; ring
  · intro h; exact absurd hr h

/-- `⟨𝒴_w, 𝒴_w'⟩ = N d /8 ∑ w w'` -/
theorem ip_Y_Y (w w' : ℕ → ℝ) {M : ℕ} (hM : 2 * M < N) :
    R.ip (R.Y w M) (R.Y w' M)
      = N * R.d / 8 * ∑ r ∈ Finset.range M, w (r + 1) * w' (r + 1) := by
  rw [R.Y_eq, R.Y_eq, R.ip_sum_blk (Or.inr rfl) hM (fun y => R.side_crQ (R.side_YQ w M y))
    (fun y => R.side_crQ (R.side_YQ w' M y))]
  have : ∀ y : ZMod N, ∑ c, R.ip (crQ (R.YQ w M y) c) (crQ (R.YQ w' M y) c)
      = R.d / 2 * ∑ r ∈ Finset.range M, w (r + 1) * w' (r + 1) := fun y => by
    rw [Fin.sum_univ_three]
    simp only [crQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg,
      neg_apply, neg_neg, map_zero, add_zero]
    rw [R.ip_YQ w w' hM, R.ip_YQ w w' hM]; ring
  simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

lemma J_eq_Y {M : ℕ} (hM : 1 ≤ M) : R.J = R.Y (fun r => if r = 1 then 1 else 0) M := by
  rw [J, Y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp [R.j_two]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `⟨𝒴_w, 𝖩⟩ = N d w(1) / 8` -/
theorem ip_Y_J (w : ℕ → ℝ) {M : ℕ} (hM1 : 1 ≤ M) (hM : 2 * M < N) :
    R.ip (R.Y w M) R.J = N * R.d / 8 * w 1 := by
  rw [R.J_eq_Y hM1, R.ip_Y_Y _ _ hM, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end

lemma norm_j_sq (hN : ∀ x : ZMod N, x ≠ x + 1) (x : ZMod N) (c : Fin 3) :
    ‖R.j x c‖ ^ 2 = R.d / 8 := by
  have t : ∀ c, R.Triv (x + 1) (R.S x c) := fun c => R.triv_S (hN x).symm c
  have key : ∀ a b : Fin 3, a ≠ b →
      ‖R.S x a * R.S (x+1) b - R.S x b * R.S (x+1) a‖ ^ 2 = R.d / 8 := fun a b hab => by
    rw [← R.ip_self]
    simp only [map_sub, sub_apply]
    rw [R.ip_mul_S_mul_S_same, R.ip_mul_S_mul_S_same, R.ip_S_S, R.ip_S_S,
      R.ip_mul_S_mul_S (t _) (t _) hab, R.ip_mul_S_mul_S (t _) (t _) hab.symm]
    ring
  exact key _ _ (by fin_cases c <;> decide)

end SpinRing
end Superdiffusion
