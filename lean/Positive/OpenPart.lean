import Positive.OpenSupport
import Positive.Subterminals

/-! # Pullbacks on the open part selected by monic Continuity

The support is constructed from the actual `η : Id → Π ∇`. On objects over
its discrete image, `Γ → Π` is invertible. Consequently `Π` preserves every
pullback whose base lies over that image.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v u₁ u₂
namespace Positive.PrecohesiveMorphism
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasFiniteLimits S] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S)

local instance : p.discrete.Full := p.discreteFullyFaithful.full
local instance : p.discrete.Faithful := p.discreteFullyFaithful.faithful
local instance : p.points.IsRightAdjoint := p.adjunctions.adj₂.isRightAdjoint

/-- The subterminal selected by the principal-filter argument. -/
abbrev openSupportObject : S := (PrincipalFilter.openSupport (eta p) : S)

/-- Points and pieces agree on any object over the discrete open support. -/
theorem theta_isIso_over_openSupport (h : MonicContinuity p) {X : E}
    (f : X ⟶ p.discrete.obj (openSupportObject p)) : IsIso ((theta p).app X) := by
  let g : p.points.obj X ⟶ openSupportObject p :=
    p.points.map f ≫ inv (p.adjunctions.adj₂.unit.app (openSupportObject p))
  have : IsIso ((eta p).app (p.points.obj X)) :=
    PrincipalFilter.eta_isIso_of_map_openSupport (eta p) (monicPowers p h) _ g
  exact theta_isIso_of_eta_points p X

/-- Monic Continuity already gives preservation of pullbacks on the open part. -/
theorem map_pullback_over_openSupport (h : MonicContinuity p)
    {W X Y Z : E} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (z : Z ⟶ p.discrete.obj (openSupportObject p)) (sq : IsPullback a b f g) :
    IsPullback (p.pieces.map a) (p.pieces.map b) (p.pieces.map f) (p.pieces.map g) := by
  have : IsIso ((theta p).app Z) := theta_isIso_over_openSupport p h z
  have : IsIso ((theta p).app X) := theta_isIso_over_openSupport p h (f ≫ z)
  have : IsIso ((theta p).app Y) := theta_isIso_over_openSupport p h (g ≫ z)
  have : IsIso ((theta p).app W) := theta_isIso_over_openSupport p h (a ≫ f ≫ z)
  exact (sq.map p.points).of_iso (asIso ((theta p).app W))
    (asIso ((theta p).app X)) (asIso ((theta p).app Y)) (asIso ((theta p).app Z))
    ((theta p).naturality a) ((theta p).naturality b)
    ((theta p).naturality f) ((theta p).naturality g)

end Positive.PrecohesiveMorphism
