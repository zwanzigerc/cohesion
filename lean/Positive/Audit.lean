import Positive.Main
import Positive.Decomposition

/-! Guard the exact axiom dependencies of the positive and decomposition theorems. -/

/-- info: 'Positive.CohesiveMorphism.locallyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Positive.CohesiveMorphism.locallyConnected

/-- info: 'Positive.PrecohesiveMorphism.locallyConnected_of_continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Positive.PrecohesiveMorphism.locallyConnected_of_continuity

/--
info: 'Positive.PrecohesiveMorphism.isComplemented_of_terminal_codiscrete_classifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Positive.PrecohesiveMorphism.isComplemented_of_terminal_codiscrete_classifier

/-- info: 'Positive.CohesiveMorphism.open_closed_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Positive.CohesiveMorphism.open_closed_decomposition

/--
info: 'Positive.OpenClosedDecomposition.openRestriction_isQualityType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Positive.OpenClosedDecomposition.openRestriction_isQualityType

/-- info: 'Positive.OpenClosedDecomposition.closedRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Positive.OpenClosedDecomposition.closedRestriction
