import Positive.BooleanBase
import Positive.ClosedShapeTransfer
import Positive.IntervalCohesion
import Positive.OpenPart

/-!
# Booleanity of the principal closed base

The closed complement selected by the principal-filter construction inherits
the actual cohesive quadruple. Its codiscrete classifier has terminal pieces,
so the interval argument complements every subobject of this closed base.
All closed-category structures used here are derived from the ambient toposes.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits
open ToposPort.ClosedSubtopos

universe v u₁ u₂
namespace Positive.ClosedRestriction

variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S)

/-- The actual pre-cohesive restriction to the canonical closed complements. -/
abbrev principalPrecohesive : Cohesion.PrecohesiveMorphism
    (ClosedObjects (p.discrete.obj (PrecohesiveMorphism.openSupportObject p)))
    (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  precohesive p (PrecohesiveMorphism.openSupportObject p)
    (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p))

local instance principalBaseCartesian :
    CartesianMonoidalCategory (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  elementaryClosedCartesianMonoidalCategory _
    (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p))

local instance principalTotalCartesian : CartesianMonoidalCategory
    (ClosedObjects (p.discrete.obj (PrecohesiveMorphism.openSupportObject p))) :=
  elementaryClosedCartesianMonoidalCategory _
    (discrete_subterminal p _
      (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p)))

local instance principalBaseClosed :
    MonoidalClosed (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  elementaryClosedMonoidalClosed _
    (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p))

local instance principalTotalClosed : MonoidalClosed
    (ClosedObjects (p.discrete.obj (PrecohesiveMorphism.openSupportObject p))) :=
  elementaryClosedMonoidalClosed _
    (discrete_subterminal p _
      (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p)))

/-- Full Continuity supplies a cohesive morphism on the canonical closed parts. -/
def principalCohesive (h : PrecohesiveMorphism.Continuity p) : Cohesion.CohesiveMorphism
    (ClosedObjects (p.discrete.obj (PrecohesiveMorphism.openSupportObject p)))
    (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  cohesive p (PrecohesiveMorphism.openSupportObject p)
    (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p)) h

@[simp]
theorem principalCohesive_toPrecohesiveMorphism (h : PrecohesiveMorphism.Continuity p) :
    (principalCohesive p h).toPrecohesiveMorphism = principalPrecohesive p := rfl

local instance principalBaseFiniteLimits :
    HasFiniteLimits (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  closed_hasFiniteLimits _
    (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p))

local instance principalTotalFiniteLimits : HasFiniteLimits
    (ClosedObjects (p.discrete.obj (PrecohesiveMorphism.openSupportObject p))) :=
  closed_hasFiniteLimits _
    (discrete_subterminal p _
      (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p)))

local instance principalBaseClassifier :
    HasSubobjectClassifier (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  elementaryClosedClassifier _
    (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p))

local instance principalTotalClassifier : HasSubobjectClassifier
    (ClosedObjects (p.discrete.obj (PrecohesiveMorphism.openSupportObject p))) :=
  elementaryClosedClassifier _
    (discrete_subterminal p _
      (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p)))

local instance principalBaseFiniteColimits :
    HasFiniteColimits (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  ToposPort.elementaryTopos_hasFiniteColimits

local instance principalBaseRegular :
    Regular (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  ToposPort.elementaryTopos_regular

local instance principalBaseExtensive :
    FinitaryExtensive (ClosedObjects (PrecohesiveMorphism.openSupportObject p)) :=
  ToposPort.elementaryTopos_finitaryExtensive

/-- Every subobject of the principal closed base has a complement. -/
theorem principal_isComplemented (h : PrecohesiveMorphism.Continuity p)
    {Q B : ClosedObjects (PrecohesiveMorphism.openSupportObject p)} (m : Q ⟶ B) [Mono m] :
    IsComplemented (Subobject.mk m) :=
  PrecohesiveMorphism.isComplemented_of_terminal_codiscrete_classifier
    (principalCohesive p h).toPrecohesiveMorphism (principalCohesive p h).continuity.epic
    (principal_closedShape_isTerminal p h.monic) m

/-- Booleanity of the principal closed base, stated as actual coproduct summands.
No categorical structure on the closed category is assumed by this theorem. -/
theorem principal_isComplementedInclusion (h : PrecohesiveMorphism.Continuity p)
    {Q B : ClosedObjects (PrecohesiveMorphism.openSupportObject p)} (m : Q ⟶ B) [Mono m] :
    IsComplementedInclusion m :=
  ToposPort.isComplementedInclusion_of_isComplemented_mk m
    (principal_isComplemented p h m)

end Positive.ClosedRestriction
