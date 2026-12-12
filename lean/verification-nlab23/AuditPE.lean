import PointlessEnd
import Lean.Util.CollectAxioms

/-! Exhaustive axiom audit of the `PointlessEnd` namespace. -/

open Lean Elab Command

set_option maxRecDepth 10000
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (`PointlessEnd).isPrefixOf name then
      let deps ← Lean.collectAxioms name
      for d in deps do
        unless allowed.contains d do throwError "Unexpected axiom {d} in {name}"
      count := count + 1
  logInfo m!"Audited {count} PointlessEnd declarations: only propext, Classical.choice, Quot.sound."

#print axioms PointlessEnd.Chart.main
#print axioms PointlessEnd.Chart.cohesive
#print axioms PointlessEnd.Chart.sharp_choice
#print axioms PointlessEnd.Chart.FiveConditions.dense
#print axioms PointlessEnd.Chart.fullContinuity
