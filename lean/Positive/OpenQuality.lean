import Positive.OpenRestriction
import Positive.OpenPart
import Cohesion.Quality

/-! # The canonical open part is of quality type

Monic Continuity determines the principal open support `P`. On the genuine
slices `E / ΔP` and `S / P`, the restricted points-to-pieces transformation is
invertible. The restricted pieces functor consequently preserves finite
limits. Both slices carry elementary-topos structures inherited from their
ambient categories.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace Positive.OpenQuality

universe v u₁ u₂

variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S)

open PrecohesiveMorphism

omit [HasFiniteLimits E] [CartesianMonoidalCategory E] [MonoidalClosed E]
  [HasSubobjectClassifier E] in
/-- The canonical open support is subterminal. -/
theorem support_isSubterminal : IsSubterminal (openSupportObject p) :=
  PrincipalFilter.openSupport_isSubterminal (eta p)

/-- Its discrete image is the open support in the domain. -/
theorem discreteSupport_isSubterminal :
    IsSubterminal (p.discrete.obj (openSupportObject p)) :=
  OpenRestriction.discrete_subterminal p _ (support_isSubterminal p)

/-- The actual pre-cohesive morphism between the principal open slices. -/
def principalPrecohesive (h : MonicContinuity p) :
    Cohesion.PrecohesiveMorphism (Over (p.discrete.obj (openSupportObject p)))
      (Over (openSupportObject p)) :=
  OpenRestriction.precohesive p _ (support_isSubterminal p)
    (fun X => theta_isIso_over_openSupport p h X.hom)

/-- The canonical open restriction is of quality type. -/
theorem principal_isQualityType (h : MonicContinuity p) :
    Cohesion.PrecohesiveMorphism.IsQualityType (principalPrecohesive p h) := by
  exact OpenRestriction.precohesive_theta_isIso p _ (support_isSubterminal p)
    (fun X => theta_isIso_over_openSupport p h X.hom)

/-- On the principal open part, pieces preserves finite limits because it is
canonically isomorphic to the right adjoint points functor. -/
theorem principal_pieces_preservesFiniteLimits (h : MonicContinuity p) :
    PreservesFiniteLimits (principalPrecohesive p h).pieces := by
  let q := principalPrecohesive p h
  let : q.points.IsRightAdjoint := q.adjunctions.adj₂.isRightAdjoint
  have : IsIso (theta q) := principal_isQualityType p h
  let : q.pieces.IsRightAdjoint := Functor.isRightAdjoint_of_iso (asIso (theta q))
  infer_instance

omit [HasFiniteLimits E] [CartesianMonoidalCategory E] [MonoidalClosed E]
  [HasSubobjectClassifier E] in
/-- Finite limits in the open base slice. -/
theorem base_hasFiniteLimits : HasFiniteLimits (Over (openSupportObject p)) := inferInstance

omit [CartesianMonoidalCategory E] [MonoidalClosed E] [HasSubobjectClassifier E] in
/-- Finite limits in the open source slice. -/
theorem source_hasFiniteLimits :
    HasFiniteLimits (Over (p.discrete.obj (openSupportObject p))) := inferInstance

/-- The canonical cartesian monoidal structure on the open base. -/
abbrev baseCartesianMonoidalCategory :
    CartesianMonoidalCategory (Over (openSupportObject p)) :=
  Over.cartesianMonoidalCategory _

/-- The canonical cartesian monoidal structure on the open source. -/
abbrev sourceCartesianMonoidalCategory :
    CartesianMonoidalCategory (Over (p.discrete.obj (openSupportObject p))) :=
  Over.cartesianMonoidalCategory _

/-- Cartesian closure of the open base, with its canonical products. -/
@[instance_reducible]
def baseMonoidalClosed :
    letI := baseCartesianMonoidalCategory p
    MonoidalClosed (Over (openSupportObject p)) := by
  letI := baseCartesianMonoidalCategory p
  exact ToposPort.subterminalSliceClosed _ (support_isSubterminal p)

/-- Cartesian closure of the open source, with its canonical products. -/
@[instance_reducible]
def sourceMonoidalClosed :
    letI := sourceCartesianMonoidalCategory p
    MonoidalClosed (Over (p.discrete.obj (openSupportObject p))) := by
  letI := sourceCartesianMonoidalCategory p
  exact ToposPort.subterminalSliceClosed _ (discreteSupport_isSubterminal p)

omit [HasFiniteLimits E] [CartesianMonoidalCategory E] [MonoidalClosed E]
  [HasSubobjectClassifier E] in
/-- The inherited subobject classifier of the open base. -/
theorem baseClassifier : HasSubobjectClassifier (Over (openSupportObject p)) :=
  ToposPort.hasSubobjectClassifier_over _

omit [CartesianMonoidalCategory E] [MonoidalClosed E] in
/-- The inherited subobject classifier of the open source. -/
theorem sourceClassifier :
    HasSubobjectClassifier (Over (p.discrete.obj (openSupportObject p))) :=
  ToposPort.hasSubobjectClassifier_over _

end Positive.OpenQuality
