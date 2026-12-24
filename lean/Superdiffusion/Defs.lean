import Superdiffusion.Model
import Superdiffusion.Evol
import Superdiffusion.Conseq

/-!
# The finite-time Green–Kubo integral `D(t)` of the infinite chain (paper: Section 1.2)

`J = 1`.  Infinite-volume correlations are limits of open chains on `{-k, …, k+1}`.
-/

open scoped BigOperators Matrix.Norms.Frobenius
open Filter MeasureTheory

namespace Superdiffusion

section
variable {n : ℕ} [NeZero n]

/-- `h_x = S_x · S_{x+1}`, sites labelled by `ℤ/n` -/
noncomputable def bond (x : ZMod n) : Op (ZMod n) := ∑ a : Fin 3, spin x a * spin (x + 1) a

/-- the spin current `j_x = S¹_x S²_{x+1} - S²_x S¹_{x+1}` (components numbered 0,1,2) -/
noncomputable def cur (x : ZMod n) : Op (ZMod n) := spin x 0 * spin (x + 1) 1 - spin x 1 * spin (x + 1) 0

/-- Heisenberg evolution `e^{iHt} A e^{-iHt}` -/
noncomputable def heis (H : Op (ZMod n)) (t : ℝ) (A : Op (ZMod n)) : Op (ZMod n) :=
  NormedSpace.exp (t • (Complex.I • H)) * A * NormedSpace.exp (-(t • (Complex.I • H)))

end

/-- the open chain with the `2k+2` sites `-k, …, k+1` and the bonds `h_x`, `-k ≤ x ≤ k`.
Its sites are labelled modulo `2k+2`; the bond joining `k+1` to `-k` is absent. -/
noncomputable def openH (k : ℕ) : Op (ZMod (2 * k + 2)) :=
  ∑ x ∈ Finset.Icc (-(k : ℤ)) k, bond (x : ZMod (2 * k + 2))

/-- `⟨α_s(j_x) j_0⟩` for the open chain `-k, …, k+1` (normalised trace) -/
noncomputable def corrk (k : ℕ) (x : ℤ) (s : ℝ) : ℝ :=
  (ntr (heis (openH k) s (cur (x : ZMod (2 * k + 2))) * cur 0)).re

/-- `⟨α_s(j_x) j_0⟩` for the infinite chain -/
noncomputable def corrInf (x : ℤ) (s : ℝ) : ℝ := limUnder atTop fun k => corrk k x s

/-- `C(s) = ∑_{x ∈ ℤ} ⟨α_s(j_x) j_0⟩` -/
noncomputable def CC (s : ℝ) : ℝ := ∑' x : ℤ, corrInf x s

/-- `D(t) = ∫_{-t}^{t} (1 - |s|/t) C(s) ds` -/
noncomputable def Dinf (t : ℝ) : ℝ := ∫ s in (-t)..t, (1 - |s| / t) * CC s

end Superdiffusion
