import RealContinuity
import Lean.Util.CollectAxioms

/-!
# Axiom audit of the real-continuity countermodel

Every declaration of every project namespace in the environment of `RealContinuity`
(`RealContinuity` itself and the imported baseline namespaces) depends only on
`propext`, `Classical.choice` and `Quot.sound`. `sorryAx` and any added axiom would
fail this check. The main results are also guarded individually.
-/

open Lean Elab Command

set_option maxRecDepth 10000
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let prefixes : List Name :=
    [`RealContinuity, `Cohesion, `ToposPort, `ElementaryToposes, `Positive, `Counterexample, `Precohesion]
  let mut count : Nat := 0
  let mut countRC : Nat := 0
  for (name, _) in env.constants.toList do
    if prefixes.any (·.isPrefixOf name) then
      let deps ← Lean.collectAxioms name
      for d in deps do
        unless allowed.contains d do throwError "Unexpected axiom {d} in {name}"
      count := count + 1
      if (`RealContinuity).isPrefixOf name then countRC := countRC + 1
  logInfo m!"Audited {count} project declarations ({countRC} in RealContinuity): only propext, Classical.choice, Quot.sound."

/-- info: 'RealContinuity.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RealContinuity.main

/--
info: 'RealContinuity.realObject_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RealContinuity.realObject_iso

/--
info: 'RealContinuity.realNull_iff_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RealContinuity.realNull_iff_constant

/--
info: 'RealContinuity.Stage.triv_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RealContinuity.Stage.triv_all

/--
info: 'RealContinuity.eltB_ne_eltT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RealContinuity.eltB_ne_eltT

/--
info: 'RealContinuity.yreal_not_rdNull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RealContinuity.yreal_not_rdNull
