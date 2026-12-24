import Superdiffusion

/-! Axiom audit.  Run with `lake env lean Audit.lean`. -/

open Lean Elab Command

-- the final statements
#print axioms Superdiffusion.theorem_1_2
#print axioms Superdiffusion.theorem_1_4
#print axioms Superdiffusion.theorem_1_4_limsup
#print axioms Superdiffusion.theorem_1_3a
#print axioms Superdiffusion.theorem_1_3b
#print axioms Superdiffusion.theorem_1_3c
#print axioms Superdiffusion.theorem_13_1
#print axioms Superdiffusion.corollary_13_2
#print axioms Superdiffusion.corollary_13_2_special
#print axioms Superdiffusion.theorem_6_1
-- the definition of `D(t)` makes sense
#print axioms Superdiffusion.corrk_tendsto
#print axioms Superdiffusion.corrInf_summable
#print axioms Superdiffusion.CC_continuous
#print axioms Superdiffusion.CC_even
#print axioms Superdiffusion.CC_posdef
#print axioms Superdiffusion.CC_zero
#print axioms Superdiffusion.abs_CC_le
#print axioms Superdiffusion.adm_Dinf
#print axioms Superdiffusion.Estar_isGreatest
#print axioms Superdiffusion.Dstar_isGreatest
#print axioms Superdiffusion.DJ_eq
-- the example of Proposition 13.6
#print axioms Superdiffusion.exC_continuous
#print axioms Superdiffusion.exC_posdef
#print axioms Superdiffusion.exE_eq_integral
#print axioms Superdiffusion.proposition_13_6_log
#print axioms Superdiffusion.proposition_13_6_small
#print axioms Superdiffusion.proposition_13_6_key

-- every declaration of the project: which axioms occur at all, and are any declared here
run_cmd do
  let env ← getEnv
  let mut n := 0
  let mut own : Array Name := #[]
  let mut used : NameSet := {}
  for (c, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (`Superdiffusion).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    n := n + 1
    if ci matches .axiomInfo _ then own := own.push c
    for a in ← liftCoreM (collectAxioms c) do used := used.insert a
  logInfo m!"declarations checked: {n}\naxioms declared in the project: {own}\naxioms used anywhere: {used.toList}"
