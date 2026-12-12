import ContinuityChoice
import Lean.Util.CollectAxioms

/-! Exhaustive axiom audit of the `ContinuityChoice` namespace. -/

open Lean Elab Command

set_option maxRecDepth 10000
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (`ContinuityChoice).isPrefixOf name then
      let deps ← Lean.collectAxioms name
      for d in deps do
        unless allowed.contains d do throwError "Unexpected axiom {d} in {name}"
      count := count + 1
  logInfo m!"Audited {count} ContinuityChoice declarations: \
    only propext, Classical.choice, Quot.sound."

#print axioms ContinuityChoice.main
#print axioms ContinuityChoice.sharp_choice
#print axioms ContinuityChoice.crisp_em
#print axioms ContinuityChoice.negneg_le_sharp
#print axioms ContinuityChoice.piHomEquiv
#print axioms ContinuityChoice.piUnlift_natural
#print axioms ContinuityChoice.scCons_eq
#print axioms ContinuityChoice.sharpChoiceUnsharp_eq_top
#print axioms ContinuityChoice.sharpRec_over
#print axioms ContinuityChoice.sharpSub_eq_negneg
