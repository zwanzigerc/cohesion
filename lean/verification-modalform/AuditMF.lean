import ModalForm
import Lean.Util.CollectAxioms

/-! Exhaustive axiom audit of the `ModalForm` namespace. -/

open Lean Elab Command

set_option maxRecDepth 10000
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (`ModalForm).isPrefixOf name then
      let deps ← Lean.collectAxioms name
      for d in deps do
        unless allowed.contains d do throwError "Unexpected axiom {d} in {name}"
      count := count + 1
  logInfo m!"Audited {count} ModalForm declarations: \
    only propext, Classical.choice, Quot.sound."

#print axioms ModalForm.LongRay.main
#print axioms ModalForm.PointlessEndModel.main
#print axioms ModalForm.shapeContinuity_iff
#print axioms ModalForm.shapeComparison_discrete
#print axioms ModalForm.epi_flatCounit_shapeUnit
