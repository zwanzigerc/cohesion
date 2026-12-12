import Positive.ClosedClassifierShape
import Positive.ClosedRestriction

/-!
# Terminal shape of the chosen classifier in the closed restriction

The explicit closed classifier and an arbitrary chosen classifier are uniquely
isomorphic. Transporting through the actual restricted functors turns the
ambient terminal-shape result into the hypothesis of the Boolean interval theorem.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.HasSubobjectClassifier
open ToposPort.ClosedSubtopos ToposPort.ClassifierLogic

universe v u₁ u₂

namespace Positive.ClosedRestriction

variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S)

/-- Terminality transfers from the explicit ambient closed classifier to any
chosen classifier of the actual closed restriction. -/
def shape_chosenClassifier_isTerminal (P : S) (hP : IsSubterminal P)
    [HasSubobjectClassifier (ClosedObjects P)]
    (hΩ : IsTerminal ((PrecohesiveMorphism.T p).obj (closedOmega P))) :
    IsTerminal ((precohesive p P hP).pieces.obj
      ((precohesive p P hP).codiscrete.obj (Ω (ClosedObjects P)))) := by
  let := ToposPort.elementaryTopos_hasFiniteColimits (C := S)
  let F := (precohesive p P hP).codiscrete ⋙ (precohesive p P hP).pieces
  let e : Ω (ClosedObjects P) ≅ omega P :=
    (classifier (ClosedObjects P)).uniqueUpToIso (closedClassifier P hP)
  have ht : IsTerminal (F.obj (omega P)) := by
    apply IsTerminal.isTerminalOfObj (inclusion P) (F.obj (omega P))
    exact hΩ
  exact ht.ofIso (F.mapIso e).symm

/-- For the principal open support, monic Continuity gives terminal shape of
whichever classifier is chosen in the closed category. -/
def principal_closedShape_isTerminal
    [HasSubobjectClassifier
      (ClosedObjects (PrincipalFilter.openSupport (PrecohesiveMorphism.eta p) : S))]
    (h : PrecohesiveMorphism.MonicContinuity p) :
    IsTerminal
      ((precohesive p (PrincipalFilter.openSupport (PrecohesiveMorphism.eta p) : S)
        (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p))).pieces.obj
      ((precohesive p (PrincipalFilter.openSupport (PrecohesiveMorphism.eta p) : S)
        (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p))).codiscrete.obj
      (Ω (ClosedObjects (PrincipalFilter.openSupport (PrecohesiveMorphism.eta p) : S))))) :=
  shape_chosenClassifier_isTerminal p _
    (PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p))
    (PrecohesiveMorphism.closedClassifierShape_isTerminal p h)

end Positive.ClosedRestriction
