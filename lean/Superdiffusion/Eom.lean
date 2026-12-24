import Superdiffusion.Comm

/-!
# The bilocal operator and its equation of motion (paper: Lemma 3.1)
-/

open scoped BigOperators

namespace Superdiffusion

/-- third component of the cross product of two operator-valued vectors (order preserved) -/
def cr {𝒜 : Type*} [Ring 𝒜] (u v : Fin 3 → 𝒜) : 𝒜 := u 0 * v 1 - u 1 * v 0

section cr
variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]

lemma cr_add_left (u u' v : Fin 3 → 𝒜) : cr (u + u') v = cr u v + cr u' v := by
  simp only [cr, Pi.add_apply]; noncomm_ring
lemma cr_sub_left (u u' v : Fin 3 → 𝒜) : cr (u - u') v = cr u v - cr u' v := by
  simp only [cr, Pi.sub_apply]; noncomm_ring
lemma cr_add_right (u v v' : Fin 3 → 𝒜) : cr u (v + v') = cr u v + cr u v' := by
  simp only [cr, Pi.add_apply]; noncomm_ring
lemma cr_sub_right (u v v' : Fin 3 → 𝒜) : cr u (v - v') = cr u v - cr u v' := by
  simp only [cr, Pi.sub_apply]; noncomm_ring
lemma cr_smul_left (c : ℝ) (u v : Fin 3 → 𝒜) : cr (c • u) v = c • cr u v := by
  simp only [cr, Pi.smul_apply, smul_mul_assoc, smul_sub]
lemma cr_sum_left {ι : Type*} (s : Finset ι) (u : ι → Fin 3 → 𝒜) (v : Fin 3 → 𝒜) :
    cr (∑ i ∈ s, u i) v = ∑ i ∈ s, cr (u i) v := by
  simp only [cr, Finset.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib]
lemma comm_cr (K : 𝒜) (u v : Fin 3 → 𝒜) :
    comm K (cr u v) = cr (fun c => comm K (u c)) v + cr u (fun c => comm K (v c)) := by
  simp only [cr, comm_sub, comm_mul]; abel
end cr

namespace SpinRing

variable {N : ℕ} {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] (R : SpinRing N 𝒜)

/-- the bilocal operator `𝒴_w = ∑_x ∑_{1 ≤ r ≤ M} w(r) (S_x × S_{x+r})³` -/
noncomputable def Y [NeZero N] (w : ℕ → ℝ) (M : ℕ) : 𝒜 :=
  ∑ x : ZMod N, ∑ r ∈ Finset.range M, w (r + 1) • cr (R.S x) (R.S (x + ((r + 1 : ℕ) : ZMod N)))

/-- the total current `𝖩 = ∑_x j³_x` -/
def J [NeZero N] : 𝒜 := ∑ x : ZMod N, R.j x 2

lemma j_two (x : ZMod N) : R.j x 2 = cr (R.S x) (R.S (x + 1)) := rfl

/-- `i [H, S_x] = j_{x-1} - j_x` -/
lemma comm_H_S [NeZero N] (hN : 3 ≤ N) (x : ZMod N) (a : Fin 3) :
    comm (Complex.I • R.H) (R.S x a) = R.j (x - 1) a - R.j x a := by
  have ne1 : ∀ y : ZMod N, y ≠ y + 1 := fun y h => by
    have := site_inj (N := N) (x := y) (a := 0) (b := 1) (by simp; omega) (by simpa using h)
    omega
  have ne2 : x - 1 ≠ x := fun h => by
    have := ne1 (x - 1); rw [sub_add_cancel] at this; exact this h
  rw [comm_smul, H, HB, comm_sum_left]
  have h0 : ∀ y ∈ (Finset.univ : Finset (ZMod N)), y ∉ ({x - 1, x} : Finset (ZMod N)) →
      comm (R.h y) (R.S x a) = 0 := fun y _ hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    refine comm_eq_zero (R.commute_h (R.triv_S hy.2 a) (R.triv_S ?_ a))
    intro h; exact hy.1 (by rw [← h]; ring)
  rw [← Finset.sum_subset (Finset.subset_univ _) h0, Finset.sum_pair ne2, smul_add]
  have hI : ∀ (A : 𝒜), Complex.I • ((Complex.I / 2) • A) = -((1 / 2 : ℂ) • A) := fun A => by
    rw [smul_smul, ← neg_smul]; congr 1
    have := Complex.I_mul_I; linear_combination (1 / 2) * this
  have hI' : ∀ (A : 𝒜), Complex.I • ((-(Complex.I / 2)) • A) = ((1 / 2 : ℂ) • A) := fun A => by
    rw [smul_smul]; congr 1
    have := Complex.I_mul_I; linear_combination -(1 / 2) * this
  have half : ∀ (A : 𝒜), (1 / 2 : ℂ) • A + (1 / 2 : ℂ) • A = A := fun A => by
    rw [← add_smul]; norm_num
  -- the commutators at one site
  have c1 : Complex.I • comm (R.S x (a + 1)) (R.S x a) = R.S x (a + 2) := by
    rw [comm, R.S_mul, R.S_mul', smul_sub, hI, hI', sub_neg_eq_add, half]
  have c2 : Complex.I • comm (R.S x (a + 2)) (R.S x a) = - R.S x (a + 1) := by
    have e1 := R.S_mul x (a + 2)
    have e2 := R.S_mul' x (a + 2)
    have h3 : a + 2 + 1 = a := by fin_cases a <;> rfl
    have h4 : a + 2 + 2 = a + 1 := by fin_cases a <;> rfl
    rw [h3, h4] at e1 e2
    rw [comm, e1, e2, smul_sub, hI, hI', ← neg_add', half]
  have c0 : comm (R.S x a) (R.S x a) = 0 := comm_eq_zero (Commute.refl _)
  have sum3 : ∀ f : Fin 3 → 𝒜, ∑ b, f b = f a + f (a + 1) + f (a + 2) := fun f => by
    rw [Fin.sum_univ_three]; fin_cases a
    · rfl
    · show f 0 + f 1 + f 2 = f 1 + f 2 + f 0; abel
    · show f 0 + f 1 + f 2 = f 2 + f 0 + f 1; abel
  have e1 : Complex.I • comm (R.h x) (R.S x a) = - R.j x a := by
    have : ∀ b, Complex.I • comm (R.S x b * R.S (x + 1) b) (R.S x a)
        = (Complex.I • comm (R.S x b) (R.S x a)) * R.S (x + 1) b := fun b => by
      have := R.S_comm x (x + 1) a b (ne1 x)
      rw [smul_mul_assoc]; congr 1
      simp only [comm, sub_mul, mul_assoc]
      rw [← this]
    rw [h, comm_sum_left, Finset.smul_sum]
    simp only [this]
    rw [sum3, c0, c1, c2, j]; simp only [smul_zero, zero_mul]; noncomm_ring
  have e2 : Complex.I • comm (R.h (x - 1)) (R.S x a) = R.j (x - 1) a := by
    have : ∀ b, Complex.I • comm (R.S (x - 1) b * R.S x b) (R.S x a)
        = R.S (x - 1) b * (Complex.I • comm (R.S x b) (R.S x a)) := fun b => by
      have := R.S_comm (x - 1) x b a ne2
      rw [mul_smul_comm]; congr 1
      simp only [comm, mul_sub, ← mul_assoc]
      rw [← this]
    rw [h, comm_sum_left, Finset.smul_sum]
    simp only [sub_add_cancel, this]
    rw [sum3, c0, c1, c2, j]; simp only [smul_zero, mul_zero, sub_add_cancel]; noncomm_ring
  rw [e1, e2]; abel

/-- the contact terms: `S_x × j_x - j_x × S_{x+1} = (S_x - S_{x+1})/2` -/
lemma contact (hN : ∀ x : ZMod N, x ≠ x + 1) (x : ZMod N) :
    cr (R.S x) (R.j x) - cr (R.j x) (R.S (x + 1))
      = (1 / 2 : ℂ) • R.S x 2 - (1 / 2 : ℂ) • R.S (x + 1) 2 := by
  have c := fun a b => R.S_comm x (x + 1) a b (hN x)
  have s0 := R.S_sq x 0; have s1 := R.S_sq x 1
  have t0 := R.S_sq (x + 1) 0; have t1 := R.S_sq (x + 1) 1
  have x01 : R.S x 0 * R.S x 1 = (Complex.I / 2) • R.S x 2 := R.S_mul x 0
  have x12 : R.S x 1 * R.S x 2 = (Complex.I / 2) • R.S x 0 := R.S_mul x 1
  have x20 : R.S x 2 * R.S x 0 = (Complex.I / 2) • R.S x 1 := R.S_mul x 2
  have x10 : R.S x 1 * R.S x 0 = (-(Complex.I / 2)) • R.S x 2 := R.S_mul' x 0
  have x21 : R.S x 2 * R.S x 1 = (-(Complex.I / 2)) • R.S x 0 := R.S_mul' x 1
  have x02 : R.S x 0 * R.S x 2 = (-(Complex.I / 2)) • R.S x 1 := R.S_mul' x 2
  have y01 : R.S (x+1) 0 * R.S (x+1) 1 = (Complex.I / 2) • R.S (x+1) 2 := R.S_mul (x+1) 0
  have y12 : R.S (x+1) 1 * R.S (x+1) 2 = (Complex.I / 2) • R.S (x+1) 0 := R.S_mul (x+1) 1
  have y20 : R.S (x+1) 2 * R.S (x+1) 0 = (Complex.I / 2) • R.S (x+1) 1 := R.S_mul (x+1) 2
  have y10 : R.S (x+1) 1 * R.S (x+1) 0 = (-(Complex.I / 2)) • R.S (x+1) 2 := R.S_mul' (x+1) 0
  have y21 : R.S (x+1) 2 * R.S (x+1) 1 = (-(Complex.I / 2)) • R.S (x+1) 0 := R.S_mul' (x+1) 1
  have j0 : R.j x 0 = R.S x 1 * R.S (x+1) 2 - R.S x 2 * R.S (x+1) 1 := rfl
  have j1 : R.j x 1 = R.S x 2 * R.S (x+1) 0 - R.S x 0 * R.S (x+1) 2 := rfl
  -- S_x × j_x
  have A : cr (R.S x) (R.j x) = (Complex.I / 2) • (R.S x 0 * R.S (x+1) 1)
      * 0 + ((-(Complex.I / 2)) • R.S x 1 * R.S (x+1) 0 - (1/4 : ℂ) • R.S (x+1) 2
        - ((1/4 : ℂ) • R.S (x+1) 2 - (Complex.I / 2) • R.S x 0 * R.S (x+1) 1)) := by
    simp only [cr, j0, j1, mul_sub, ← mul_assoc, s0, s1, x02, x12, smul_mul_assoc, one_mul,
      mul_zero, zero_add]
  have B : cr (R.j x) (R.S (x+1)) =
      (R.S x 1 * ((-(Complex.I / 2)) • R.S (x+1) 0) - (1/4 : ℂ) • R.S x 2)
        - ((1/4 : ℂ) • R.S x 2 - R.S x 0 * ((Complex.I / 2) • R.S (x+1) 1)) := by
    simp only [cr, j0, j1, sub_mul, mul_assoc, t0, t1, y21, y20, mul_smul_comm, mul_one]
  rw [A, B]
  simp only [mul_zero, zero_add, mul_smul_comm, smul_mul_assoc]
  have q : ∀ Z : 𝒜, (1 / 2 : ℂ) • Z = (1 / 4 : ℂ) • Z + (1 / 4 : ℂ) • Z := fun Z => by
    rw [← add_smul]; norm_num
  rw [q, q]; abel

section
variable [NeZero N]

/-- `(a × (S to the right)) ` rearranged: `PL a y = ∑_r v(r) a_{y-r-1}` -/
noncomputable def PL (v : ℕ → ℝ) (M : ℕ) (a : ZMod N → Fin 3 → 𝒜) (y : ZMod N) : Fin 3 → 𝒜 :=
  ∑ r ∈ Finset.range M, v (r + 1) • a (y - ((r + 2 : ℕ) : ZMod N))

/-- `PR a y = ∑_r v(r) a_{y+r}` -/
noncomputable def PR (v : ℕ → ℝ) (M : ℕ) (a : ZMod N → Fin 3 → 𝒜) (y : ZMod N) : Fin 3 → 𝒜 :=
  ∑ r ∈ Finset.range M, v (r + 1) • a (y + ((r + 1 : ℕ) : ZMod N))

/-- `∑_x (a_x × m_x)³` with `m_x = ∑_r v(r) (S_{x+r+1} + S_{x-r})`, grouped by the site of `S` -/
noncomputable def F (v : ℕ → ℝ) (M : ℕ) (a : ZMod N → Fin 3 → 𝒜) : 𝒜 :=
  ∑ y : ZMod N, cr (PL v M a y) (R.S y) + ∑ y : ZMod N, cr (PR v M a y) (R.S y)

lemma F_eq_sum (v : ℕ → ℝ) (M : ℕ) (a : ZMod N → Fin 3 → 𝒜) :
    R.F v M a = ∑ y : ZMod N, ∑ r ∈ Finset.range M,
      (v (r + 1) • cr (a (y - ((r + 2 : ℕ) : ZMod N))) (R.S y)
        + v (r + 1) • cr (a (y + ((r + 1 : ℕ) : ZMod N))) (R.S y)) := by
  simp only [F, PL, PR, cr_sum_left, cr_smul_left, Finset.sum_add_distrib]

private lemma abel1 (w : ℕ → ℝ) (U : ℕ → 𝒜) (M : ℕ) :
    ∑ r ∈ Finset.range M, w (r + 1) • (U (r + 2) - U (r + 1))
      = w (M + 1) • U (M + 1) - w 1 • U 1
        + ∑ r ∈ Finset.range M, (w (r + 1) - w (r + 2)) • U (r + 2) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; module

private lemma abel2 (w : ℕ → ℝ) (W : ℕ → 𝒜) (M : ℕ) :
    ∑ r ∈ Finset.range M, w (r + 1) • (W r - W (r + 1))
      = w 1 • W 0 - w (M + 1) • W M
        - ∑ r ∈ Finset.range M, (w (r + 1) - w (r + 2)) • W (r + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; module

/-- **Equation of motion** (paper: Lemma 3.1): `i[H, 𝒴_w] = ∑_x (j_x × m_x)³`; there is no
contact term. -/
theorem comm_H_Y (w : ℕ → ℝ) (M : ℕ) (hN : M + 3 ≤ N) (hw : w (M + 1) = 0) :
    comm (Complex.I • R.H) (R.Y w M) = R.F (fun r => w r - w (r + 1)) M R.j := by
  have ne1 : ∀ y : ZMod N, y ≠ y + 1 := fun y h => by
    have := site_inj (N := N) (x := y) (a := 0) (b := 1) (by simp; omega) (by simpa using h)
    omega
  set U : ℕ → 𝒜 := fun r => ∑ x : ZMod N, cr (R.j x) (R.S (x + (r : ZMod N))) with hU
  set W : ℕ → 𝒜 := fun r => ∑ x : ZMod N, cr (R.S x) (R.j (x + (r : ZMod N))) with hW
  have step : ∀ r : ℕ, ∑ x : ZMod N,
      comm (Complex.I • R.H) (cr (R.S x) (R.S (x + ((r + 1 : ℕ) : ZMod N))))
      = (U (r + 2) - U (r + 1)) + (W r - W (r + 1)) := by
    intro r
    have e : ∀ x : ZMod N,
        comm (Complex.I • R.H) (cr (R.S x) (R.S (x + ((r + 1 : ℕ) : ZMod N))))
        = (cr (R.j (x - 1)) (R.S (x + ((r + 1 : ℕ) : ZMod N)))
            - cr (R.j x) (R.S (x + ((r + 1 : ℕ) : ZMod N))))
          + (cr (R.S x) (R.j (x + (r : ZMod N)))
            - cr (R.S x) (R.j (x + ((r + 1 : ℕ) : ZMod N)))) := by
      intro x
      rw [comm_cr, ← cr_sub_left, ← cr_sub_right]
      have h1 : (fun c => comm (Complex.I • R.H) (R.S x c)) = R.j (x - 1) - R.j x := by
        funext c; rw [R.comm_H_S (by omega)]; rfl
      have h2 : (fun c => comm (Complex.I • R.H) (R.S (x + ((r + 1 : ℕ) : ZMod N)) c))
          = R.j (x + (r : ZMod N)) - R.j (x + ((r + 1 : ℕ) : ZMod N)) := by
        funext c; rw [R.comm_H_S (by omega)]
        have : x + ((r + 1 : ℕ) : ZMod N) - 1 = x + (r : ZMod N) := by push_cast; ring
        rw [this]; rfl
      rw [h1, h2]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 2
    rw [hU]
    simp only
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    congr 2; push_cast; ring
  have e0 : comm (Complex.I • R.H) (R.Y w M)
      = ∑ r ∈ Finset.range M, w (r + 1) • ((U (r + 2) - U (r + 1)) + (W r - W (r + 1))) := by
    rw [Y, comm_sum]
    simp only [comm_sum, comm_rsmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.smul_sum, step]
  have contact0 : W 0 - U 1 = 0 := by
    simp only [hU, hW, Nat.cast_zero, add_zero, Nat.cast_one]
    rw [← Finset.sum_sub_distrib]
    simp only [R.contact ne1]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun x => (1 / 2 : ℂ) • R.S x 2).symm
  have hWr : ∀ r ∈ Finset.range M, - W (r + 1)
      = ∑ x : ZMod N, cr (R.j (x + ((r + 1 : ℕ) : ZMod N))) (R.S x) := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    simp only [hW]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have t : ∀ c, R.Triv x (R.j (x + ((r + 1 : ℕ) : ZMod N)) c) := fun c => by
      refine R.triv_j ?_ ?_ c
      · intro h
        have := site_inj (N := N) (x := x) (a := 0) (b := r + 1)
          (by rw [abs_lt]; constructor <;> omega) (by push_cast at h ⊢; simpa using h)
        omega
      · intro h
        have := site_inj (N := N) (x := x) (a := 0) (b := r + 2)
          (by rw [abs_lt]; constructor <;> omega)
          (by push_cast at h ⊢; rw [add_zero]; calc x = _ := h
                _ = _ := by ring)
        omega
    simp only [cr]
    rw [(t 1 0).eq, (t 0 1).eq]; abel
  rw [e0]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [abel1, abel2, hw, zero_smul, zero_smul, zero_sub, sub_zero]
  have : -(w 1 • U 1) + ∑ r ∈ Finset.range M, (w (r + 1) - w (r + 2)) • U (r + 2)
      + (w 1 • W 0 - ∑ r ∈ Finset.range M, (w (r + 1) - w (r + 2)) • W (r + 1))
      = w 1 • (W 0 - U 1) + (∑ r ∈ Finset.range M, (w (r + 1) - w (r + 2)) • U (r + 2)
        + ∑ r ∈ Finset.range M, (w (r + 1) - w (r + 2)) • (- W (r + 1))) := by
    simp only [smul_neg, Finset.sum_neg_distrib]; module
  rw [this, contact0, smul_zero, zero_add, F]
  congr 1
  · simp only [PL, cr_sum_left, cr_smul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.smul_sum]; congr 1
    simp only [hU]
    rw [← Equiv.sum_comp (Equiv.addRight ((r + 2 : ℕ) : ZMod N))
      (fun y => cr (R.j (y - ((r + 2 : ℕ) : ZMod N))) (R.S y))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  · simp only [PR, cr_sum_left, cr_smul_left]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hWr r hr, ← Finset.smul_sum]

end
end SpinRing
end Superdiffusion
