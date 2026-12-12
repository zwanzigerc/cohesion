import Cohesion.Quality
import Positive.OpenQuality
import Positive.ClosedBoolean

/-!
# The open and closed decomposition

Theorem 1.4 of the paper: a cohesive morphism has an open restriction of
quality type and a cohesive closed restriction with Boolean base.

The witness below records the support and properties of the actual restricted
functors. Its two morphisms are constructed from those functors; they are not
independently chosen morphisms between the same categories. The open categories
are slices over subterminals and the closed categories are their complementary
closed subtoposes. Their elementary-topos structures are derived from the
ambient ones.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits
open ToposPort.ClosedSubtopos

universe v u₁ u₂
namespace Positive

variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]

/-- A support witnessing the decomposition, with properties of the canonical
restrictions. Booleanity means every mono in the closed base is a coproduct
summand. No complement of the support in the original base is asserted. -/
structure OpenClosedDecomposition (p : Cohesion.PrecohesiveMorphism E S) where
  support : S
  support_subterminal : IsSubterminal support
  open_theta_isIso : ∀ X : Over (p.discrete.obj support),
    IsIso ((PrecohesiveMorphism.theta p).app X.left)
  closed_continuity :
    letI := elementaryClosedCartesianMonoidalCategory support support_subterminal
    letI := elementaryClosedCartesianMonoidalCategory (p.discrete.obj support)
      (ClosedRestriction.discrete_subterminal p support support_subterminal)
    letI := elementaryClosedMonoidalClosed support support_subterminal
    letI := elementaryClosedMonoidalClosed (p.discrete.obj support)
      (ClosedRestriction.discrete_subterminal p support support_subterminal)
    PrecohesiveMorphism.Continuity
      (ClosedRestriction.precohesive p support support_subterminal)
  closed_boolean : ∀ {Q B : ClosedObjects support} (m : Q ⟶ B) [Mono m],
    IsComplementedInclusion m

namespace OpenClosedDecomposition

variable {p : Cohesion.PrecohesiveMorphism E S} (d : OpenClosedDecomposition p)

/-- The actual four-adjoint restriction to the open slices. -/
def openRestriction : Cohesion.PrecohesiveMorphism
    (Over (p.discrete.obj d.support)) (Over d.support) :=
  Positive.OpenRestriction.precohesive p d.support d.support_subterminal d.open_theta_isIso

/-- The open restriction is a quality type, for its canonical comparison. -/
theorem openRestriction_isQualityType :
    Cohesion.PrecohesiveMorphism.IsQualityType d.openRestriction :=
  Positive.OpenRestriction.precohesive_theta_isIso
    p d.support d.support_subterminal d.open_theta_isIso

/-- The actual four-adjoint restriction to the complementary closed subtoposes,
with the inherited canonical Continuity axiom. -/
def closedRestriction :
    letI := elementaryClosedCartesianMonoidalCategory d.support d.support_subterminal
    letI := elementaryClosedCartesianMonoidalCategory (p.discrete.obj d.support)
      (ClosedRestriction.discrete_subterminal p d.support d.support_subterminal)
    letI := elementaryClosedMonoidalClosed d.support d.support_subterminal
    letI := elementaryClosedMonoidalClosed (p.discrete.obj d.support)
      (ClosedRestriction.discrete_subterminal p d.support d.support_subterminal)
    Cohesion.CohesiveMorphism (ClosedObjects (p.discrete.obj d.support))
      (ClosedObjects d.support) := by
  letI := elementaryClosedCartesianMonoidalCategory d.support d.support_subterminal
  letI := elementaryClosedCartesianMonoidalCategory (p.discrete.obj d.support)
    (ClosedRestriction.discrete_subterminal p d.support d.support_subterminal)
  letI := elementaryClosedMonoidalClosed d.support d.support_subterminal
  letI := elementaryClosedMonoidalClosed (p.discrete.obj d.support)
    (ClosedRestriction.discrete_subterminal p d.support d.support_subterminal)
  exact { ClosedRestriction.precohesive p d.support d.support_subterminal with
    continuity := d.closed_continuity }

end OpenClosedDecomposition

/-- Construct the principal support and prove every assertion of Theorem 1.4. -/
def PrecohesiveMorphism.decomposition (p : Cohesion.PrecohesiveMorphism E S)
    (h : PrecohesiveMorphism.Continuity p) : OpenClosedDecomposition p where
  support := PrecohesiveMorphism.openSupportObject p
  support_subterminal := PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p)
  open_theta_isIso X := PrecohesiveMorphism.theta_isIso_over_openSupport p h.monic X.hom
  closed_continuity := by
    let P := PrecohesiveMorphism.openSupportObject p
    have hP := PrincipalFilter.openSupport_isSubterminal (PrecohesiveMorphism.eta p)
    have hΔP := ClosedRestriction.discrete_subterminal p P hP
    let := elementaryClosedCartesianMonoidalCategory P hP
    let := elementaryClosedCartesianMonoidalCategory _ hΔP
    let := elementaryClosedMonoidalClosed P hP
    let := elementaryClosedMonoidalClosed _ hΔP
    exact (ClosedRestriction.principalCohesive p h).continuity
  closed_boolean := ClosedRestriction.principal_isComplementedInclusion p h

/-- The canonical decomposition of a cohesive morphism between elementary toposes. -/
def CohesiveMorphism.decomposition (p : Cohesion.CohesiveMorphism E S) :
    OpenClosedDecomposition p.toPrecohesiveMorphism :=
  PrecohesiveMorphism.decomposition p.toPrecohesiveMorphism p.continuity

/-- Theorem 1.4: every cohesive morphism admits the open/closed decomposition. -/
theorem CohesiveMorphism.open_closed_decomposition (p : Cohesion.CohesiveMorphism E S) :
    Nonempty (OpenClosedDecomposition p.toPrecohesiveMorphism) :=
  ⟨CohesiveMorphism.decomposition p⟩

end Positive
