import Cohesion.Cohesive
import Positive.Main
import Positive.Decomposition
import Counterexample.Main
import Mathlib.CategoryTheory.Topos.Sheaf

/-!
# The main results using the shared cohesion definitions

This module exposes the positive theorem and decomposition in the common namespace and states
the explicit counterexample's Continuity failure using the same predicates.
The original theorem names remain available.
-/

noncomputable section

open CategoryTheory

namespace Cohesion

export Positive (OpenClosedDecomposition)

namespace PrecohesiveMorphism
export Positive.PrecohesiveMorphism (locallyConnected_of_continuity decomposition)
end PrecohesiveMorphism

namespace CohesiveMorphism
export Positive.CohesiveMorphism (locallyConnected decomposition open_closed_decomposition)
end CohesiveMorphism

/-- The explicit counterexample fails monic Continuity for the shared canonical map. -/
theorem counterexample_not_monicContinuity :
    ¬ PrecohesiveMorphism.MonicContinuity Counterexample.counterexample := by
  intro h
  exact Counterexample.canonical_continuity_not_mono
    (h (yoneda.obj Counterexample.GroupWord.s3) (yoneda.obj Counterexample.AbelianWord.c3))

/-- The explicit pre-cohesive counterexample does not satisfy full Continuity. -/
theorem counterexample_not_continuous :
    ¬ PrecohesiveMorphism.Continuity Counterexample.counterexample := by
  intro h
  exact counterexample_not_monicContinuity h.monic

/-- Applying the positive theorem to the actual presheaf toposes independently
recovers failure of Continuity from the counterexample's failure of local
connectedness. The ambient topos structures are supplied by mathlib. -/
theorem counterexample_not_continuous_via_positive_theorem :
    ¬ PrecohesiveMorphism.Continuity Counterexample.counterexample := by
  intro h
  exact Counterexample.counterexample_not_locallyConnected
    (PrecohesiveMorphism.locallyConnected_of_continuity Counterexample.counterexample h)

end Cohesion
