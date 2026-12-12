import Positive.Cohesive
import ToposPort.Elementary

/-! # Local sections in elementary toposes

The only ambient base assumptions are finite limits, cartesian closure, and a
subobject classifier. Pullback stability of epimorphisms is derived from the
ported fundamental theorem of elementary toposes; it is not an extra axiom.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Positive

universe v u₁ u₂
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasFiniteLimits S] [HasSubobjectClassifier S]

attribute [local instance] Over.cartesianMonoidalCategory

/-- Epic Continuity gives internally local sections of the canonical
points-to-pieces map over any elementary-topos base. -/
theorem local_sections_of_elementaryTopos
    (p : Cohesion.PrecohesiveMorphism E S)
    (h : PrecohesiveMorphism.EpicContinuity p) (X : E) :
    HasInternallyLocalSection ((PrecohesiveMorphism.theta p).app X) := by
  let := ToposPort.elementaryTopos_epis_stable_under_base_change (C := S)
  exact local_sections p h X

/-- Every cohesive quadruple over an elementary-topos base has the local
sections used in the paper's pushout argument. -/
theorem CohesiveMorphism.localSections_of_elementaryTopos
    (p : CohesiveMorphism E S) (X : E) :
    HasInternallyLocalSection ((PrecohesiveMorphism.theta p.toPrecohesiveMorphism).app X) :=
  local_sections_of_elementaryTopos p.toPrecohesiveMorphism p.continuity.epic X

end Positive
