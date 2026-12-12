import InternalHeight
import Lean.Util.CollectAxioms

/-! Exhaustive axiom audit of the `InternalHeight` namespace. -/

open Lean Elab Command

set_option maxRecDepth 10000
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (`InternalHeight).isPrefixOf name then
      let deps ← Lean.collectAxioms name
      for d in deps do
        unless allowed.contains d do throwError "Unexpected axiom {d} in {name}"
      count := count + 1
  logInfo m!"Audited {count} InternalHeight declarations: only propext, Classical.choice, Quot.sound."

#print axioms InternalHeight.main
#print axioms InternalHeight.finiteHeight
#print axioms InternalHeight.sfh_all
#print axioms InternalHeight.unboundedDepth
#print axioms InternalHeight.countableChoice
