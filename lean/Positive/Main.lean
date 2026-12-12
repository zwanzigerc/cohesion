import Positive.IntervalCohesion
import Positive.BooleanTopos
import Positive.ClosedShapeTransfer
import Positive.ClosedGluing

/-!
# Every cohesive morphism of elementary toposes is locally connected

The interval argument makes the principal closed base Boolean. Its restricted
pre-cohesive morphism is therefore locally connected. The open part and the
closed part then detect the required pullbacks in the original base.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.HasSubobjectClassifier
open ToposPort.ClosedSubtopos

universe v u₁ u₂
namespace Positive
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]

namespace PrecohesiveMorphism

/-- Terminal shape of the codiscrete classifier and epic Continuity imply
local connectedness by the interval obstruction and the Boolean-base theorem. -/
theorem locallyConnected_of_terminal_codiscrete_classifier
    (p : Cohesion.PrecohesiveMorphism E S) (h : EpicContinuity p)
    (hΩ : IsTerminal (p.pieces.obj (p.codiscrete.obj (Ω S)))) :
    p.LocallyConnected := by
  let := ToposPort.elementaryTopos_finitaryExtensive (C := S)
  let := ToposPort.elementaryTopos_regular (C := S)
  apply locallyConnected_of_boolean_elementaryTopos p
  intro A B m hm
  exact ToposPort.isComplementedInclusion_of_isComplemented_mk m
    (isComplemented_of_terminal_codiscrete_classifier p h hΩ m)

/-- The positive theorem: Continuity makes a pre-cohesive geometric morphism
between elementary toposes locally connected. -/
theorem locallyConnected_of_continuity
    (p : Cohesion.PrecohesiveMorphism E S) (h : Continuity p) :
    p.LocallyConnected := by
  let P := openSupportObject p
  have hP : IsSubterminal P := PrincipalFilter.openSupport_isSubterminal (eta p)
  have hΔP := ClosedRestriction.discrete_subterminal p P hP
  letI := elementaryClosedCartesianMonoidalCategory P hP
  letI := elementaryClosedCartesianMonoidalCategory _ hΔP
  letI := elementaryClosedMonoidalClosed P hP
  letI := elementaryClosedMonoidalClosed _ hΔP
  letI := closed_hasFiniteLimits P hP
  letI := closed_hasFiniteLimits _ hΔP
  letI := elementaryClosedClassifier P hP
  letI := elementaryClosedClassifier _ hΔP
  let pc := ClosedRestriction.cohesive p P hP h
  apply locallyConnected_of_closed_restriction p h.monic
  exact locallyConnected_of_terminal_codiscrete_classifier
    pc.toPrecohesiveMorphism pc.continuity.epic
    (ClosedRestriction.principal_closedShape_isTerminal p h.monic)

end PrecohesiveMorphism

/-- Every cohesive geometric morphism between elementary toposes is locally connected. -/
theorem CohesiveMorphism.locallyConnected (p : CohesiveMorphism E S) :
    p.toPrecohesiveMorphism.LocallyConnected :=
  PrecohesiveMorphism.locallyConnected_of_continuity p.toPrecohesiveMorphism p.continuity

end Positive
