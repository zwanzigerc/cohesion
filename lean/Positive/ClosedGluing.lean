import Positive.ClosedRestriction
import Positive.Gluing
import ToposPort.VanKampenCube

/-!
# Gluing the actual closed restriction

The comparisons here are constructed from the pushout descriptions of closed
reflection. Local connectedness of the actual restricted quadruple therefore
supplies precisely the closed-component hypothesis in the gluing theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open ToposPort.ClosedSubtopos

universe v u₁ u₂

namespace Positive.ClosedRestriction

variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S) (P : S) (hP : IsSubterminal P)

local instance : HasFiniteColimits E := ToposPort.elementaryTopos_hasFiniteColimits
local instance : HasFiniteColimits S := ToposPort.elementaryTopos_hasFiniteColimits
local instance : Adhesive E := ToposPort.elementaryTopos_adhesive

/-- Pieces commute with reflection, as an isomorphism valued in the actual closed category. -/
def pieces_reflectorIso :
    reflector (p.discrete.obj P) (discrete_subterminal p P hP) ⋙ pieces p P ≅
      p.pieces ⋙ reflector P hP := by
  apply Functor.fullyFaithfulCancelRight (inclusion P)
  exact PrecohesiveMorphism.pieces_closedFunctorIso p P

/-- The discrete embedding commutes with reflection into the actual closed category. -/
def discrete_reflectorIso :
    p.discrete ⋙ reflector (p.discrete.obj P) (discrete_subterminal p P hP) ≅
      reflector P hP ⋙ discrete p P := by
  apply Functor.fullyFaithfulCancelRight (inclusion (p.discrete.obj P))
  exact (PrecohesiveMorphism.discrete_closedFunctorIso p P).symm

/-- Local connectedness of the restricted quadruple implies the required closed-component preservation. -/
theorem closed_component_of_locallyConnected
    (h : (precohesive p P hP).LocallyConnected) :
    Cohesion.PreservesPullbacksAlong (p.pieces ⋙ functor P) p.discrete := by
  have := reflector_leftExact (p.discrete.obj P) (discrete_subterminal p P hP)
  have : (inclusion P).IsRightAdjoint := (adjunction P hP).isRightAdjoint
  have hr : Cohesion.PreservesPullbacksAlong
      (p.pieces ⋙ reflector P hP) p.discrete :=
    fun {A B} => Gluing.preservesPullbacksAlong_restriction
    p.pieces p.discrete
    (reflector (p.discrete.obj P) (discrete_subterminal p P hP)) (reflector P hP)
    (pieces p P) (discrete p P) (pieces_reflectorIso p P hP) (discrete_reflectorIso p P hP) h
  intro A B
  exact Gluing.preservesPullbacksAlong_postcompose
    (p.pieces ⋙ reflector P hP) p.discrete (inclusion P) hr

end Positive.ClosedRestriction

namespace Positive.PrecohesiveMorphism

variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S)

/-- Monic Continuity and local connectedness of the actual closed restriction imply local connectedness. -/
theorem locallyConnected_of_closed_restriction (h : MonicContinuity p)
    (hClosed : (ClosedRestriction.precohesive p (openSupportObject p)
      (PrincipalFilter.openSupport_isSubterminal (eta p))).LocallyConnected) :
    p.LocallyConnected := by
  let := ToposPort.elementaryTopos_hasFiniteColimits (C := S)
  let : Adhesive S := ToposPort.elementaryTopos_adhesive
  intro A B
  exact locallyConnected_of_closed_component p h
    (ClosedRestriction.closed_component_of_locallyConnected p (openSupportObject p)
      (PrincipalFilter.openSupport_isSubterminal (eta p)) hClosed)

end Positive.PrecohesiveMorphism
