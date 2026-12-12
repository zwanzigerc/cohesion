import Cohesion.Cohesive
import Positive.LocalSections
import Positive.Codiscrete

/-! # Positive consequences of the shared cohesion axioms

The common structure lives in `Cohesion.Cohesive`. The old names remain
available here for compatibility, alongside the local-sections and
principal-filter consequences used by the positive theorem.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace Positive

export Cohesion (CohesiveMorphism)
namespace PrecohesiveMorphism
export Cohesion.PrecohesiveMorphism (Continuity)
namespace Continuity
export Cohesion.PrecohesiveMorphism.Continuity (epic monic)
end Continuity
end PrecohesiveMorphism

universe v u₁ u₂
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]

namespace CohesiveMorphism

export Cohesion.CohesiveMorphism (mk toPrecohesiveMorphism continuity)

variable (p : CohesiveMorphism E S)

/-- The local-sections consequence of the full cohesion axioms. -/
theorem localSections [HasPullbacks S]
    [(MorphismProperty.epimorphisms S).IsStableUnderBaseChange] (X : E) :
    HasInternallyLocalSection ((PrecohesiveMorphism.theta p.toPrecohesiveMorphism).app X) :=
  local_sections p.toPrecohesiveMorphism p.continuity.epic X

/-- The comparison data needed by the principal-filter theorem is derived from
cohesion, rather than included as an additional axiom. -/
def monicPowers [HasFiniteLimits S] [HasSubobjectClassifier S] :
    PrincipalFilter.MonicPowers (PrecohesiveMorphism.T p.toPrecohesiveMorphism)
      (PrecohesiveMorphism.eta p.toPrecohesiveMorphism) :=
  PrecohesiveMorphism.monicPowers p.toPrecohesiveMorphism p.continuity.monic

end CohesiveMorphism
end Positive
