import Positive.Cohesive
import Positive.Subterminals
import ToposPort.SubterminalSlice

/-! # Restricting the adjoint quadruple to an open part

For a subterminal `P`, the four ambient adjoints restrict to the actual slice
categories `E / ΔP` and `S / P`. Their canonical points-to-pieces map is the
ambient one on underlying objects. If this map is invertible on the open
part, the restricted quadruple is pre-cohesive as well.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace Positive.OpenRestriction

universe v u₁ u₂

variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S) (P : S) (hP : IsSubterminal P)

local instance : p.discrete.Full := p.discreteFullyFaithful.full
local instance : p.discrete.Faithful := p.discreteFullyFaithful.faithful
local instance : p.codiscrete.Full := p.codiscreteFullyFaithful.full
local instance : p.codiscrete.Faithful := p.codiscreteFullyFaithful.faithful

include hP in
/-- A discrete subterminal is again subterminal. -/
theorem discrete_subterminal : IsSubterminal (p.discrete.obj P) := by
  intro X f g
  apply (p.adjunctions.adj₁.homEquiv X P).symm.injective
  exact hP _ _

/-- Pieces of an object over the discrete open part. -/
def pieces : Over (p.discrete.obj P) ⥤ Over P :=
  ToposPort.mapOver p.pieces (asIso (p.adjunctions.adj₁.counit.app P))

/-- The discrete functor between the open slices. -/
def discrete : Over P ⥤ Over (p.discrete.obj P) :=
  ToposPort.mapOver p.discrete (Iso.refl _)

/-- Points of an object over the discrete open part. -/
def points : Over (p.discrete.obj P) ⥤ Over P :=
  ToposPort.mapOver p.points (asIso (p.adjunctions.adj₂.unit.app P)).symm

/-- The codiscrete functor between the open slices. -/
def codiscrete : Over P ⥤ Over (p.discrete.obj P) := by
  let := PrecohesiveMorphism.discreteToCodiscrete_subterminal_isIso p hP
  exact ToposPort.mapOver p.codiscrete
    (asIso ((PrecohesiveMorphism.discreteToCodiscrete p).app P)).symm

/-- The ambient quadruple restricted to the genuine slice categories. -/
def adjunctions : Adjunction.Quadruple (pieces p P) (discrete p P) (points p P)
    (codiscrete p P hP) := by
  let := PrecohesiveMorphism.discreteToCodiscrete_subterminal_isIso p hP
  exact {
    adj₁ := ToposPort.restrictAdjunction p.adjunctions.adj₁
      (discrete_subterminal p P hP) hP
      (asIso (p.adjunctions.adj₁.counit.app P)) (Iso.refl _)
    adj₂ := ToposPort.restrictAdjunction p.adjunctions.adj₂
      hP (discrete_subterminal p P hP) (Iso.refl _)
      (asIso (p.adjunctions.adj₂.unit.app P)).symm
    adj₃ := ToposPort.restrictAdjunction p.adjunctions.adj₃
      (discrete_subterminal p P hP) hP
      (asIso (p.adjunctions.adj₂.unit.app P)).symm
      (asIso ((PrecohesiveMorphism.discreteToCodiscrete p).app P)).symm
  }

instance discrete_full : (discrete p P).Full := by
  dsimp [discrete]
  infer_instance

instance discrete_faithful : (discrete p P).Faithful := by
  dsimp [discrete]
  infer_instance

instance codiscrete_full : (codiscrete p P hP).Full := by
  dsimp [codiscrete]
  infer_instance

instance codiscrete_faithful : (codiscrete p P hP).Faithful := by
  dsimp [codiscrete]
  infer_instance

/-- The discrete slice functor is fully faithful. -/
def discreteFullyFaithful : (discrete p P).FullyFaithful := .ofFullyFaithful _

/-- The codiscrete slice functor is fully faithful. -/
def codiscreteFullyFaithful : (codiscrete p P hP).FullyFaithful := .ofFullyFaithful _

include hP in
/-- The discrete slice functor is left exact, by its first adjunction. -/
theorem discrete_preservesFiniteLimits : PreservesFiniteLimits (discrete p P) := by
  let : (discrete p P).IsRightAdjoint := (adjunctions p P hP).adj₁.isRightAdjoint
  infer_instance

/-- The canonical transformation of the restricted adjoint triple. -/
def theta : points p P ⟶ pieces p P := (adjunctions p P hP).leftTriple.rightToLeft

/-- The canonical transformation has the ambient map as its underlying arrow. -/
theorem theta_left (X : Over (p.discrete.obj P)) :
    ((theta p P hP).app X).left = (PrecohesiveMorphism.theta p).app X.left := by
  apply p.discrete.map_injective
  have hh := congrArg (fun f => f.left)
    ((adjunctions p P hP).leftTriple.map_rightToLeft_app X)
  change p.discrete.map (((theta p P hP).app X).left) =
    (((adjunctions p P hP).adj₂.counit.app X).left ≫
      ((adjunctions p P hP).adj₁.unit.app X).left) at hh
  rw [hh]
  simp only [adjunctions, ToposPort.restrictAdjunction_counit_left,
    ToposPort.restrictAdjunction_unit_left, PrecohesiveMorphism.theta,
    Adjunction.Triple.map_rightToLeft_app, Adjunction.Quadruple.leftTriple]

/-- The ambient Nullstellensatz restricts to the slices. -/
theorem theta_epi (X : Over (p.discrete.obj P)) : Epi ((theta p P hP).app X) := by
  apply (Over.forget P).epi_of_epi_map
  change Epi (((theta p P hP).app X).left)
  rw [theta_left]
  infer_instance

variable (hθ : ∀ X : Over (p.discrete.obj P),
  IsIso ((PrecohesiveMorphism.theta p).app X.left))

include hθ in
/-- Invertibility on ambient objects over `ΔP` gives quality on the open slice. -/
theorem theta_isIso : IsIso (theta p P hP) := by
  let (X : Over (p.discrete.obj P)) : IsIso ((theta p P hP).app X) := by
    have : IsIso ((Over.forget P).map ((theta p P hP).app X)) := by
      change IsIso (((theta p P hP).app X).left)
      rw [theta_left]
      exact hθ X
    exact isIso_of_reflects_iso _ (Over.forget P)
  exact NatIso.isIso_of_isIso_app _

include hP hθ in
/-- On an open part where points and pieces agree, pieces preserves finite products. -/
theorem pieces_preservesFiniteProducts : PreservesFiniteProducts (pieces p P) := by
  let : (points p P).IsRightAdjoint := (adjunctions p P hP).adj₂.isRightAdjoint
  let := theta_isIso p P hP hθ
  let : (pieces p P).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso (asIso (theta p P hP))
  infer_instance

/-- An open slice on which the canonical points-to-pieces map is invertible
inherits the actual pre-cohesive quadruple. -/
def precohesive : Cohesion.PrecohesiveMorphism (Over (p.discrete.obj P)) (Over P) where
  pieces := pieces p P
  discrete := discrete p P
  points := points p P
  codiscrete := codiscrete p P hP
  adjunctions := adjunctions p P hP
  discreteFullyFaithful := discreteFullyFaithful p P
  codiscreteFullyFaithful := codiscreteFullyFaithful p P hP
  discretePreservesFiniteLimits := discrete_preservesFiniteLimits p P hP
  piecesPreservesFiniteProducts := pieces_preservesFiniteProducts p P hP hθ
  nullstellensatz := theta_epi p P hP

/-- Bundling the open restriction does not change its canonical transformation. -/
@[simp]
theorem precohesive_theta :
    PrecohesiveMorphism.theta (precohesive p P hP hθ) = theta p P hP := rfl

/-- The bundled restriction is of quality type. -/
theorem precohesive_theta_isIso :
    IsIso (PrecohesiveMorphism.theta (precohesive p P hP hθ)) :=
  theta_isIso p P hP hθ

end Positive.OpenRestriction
