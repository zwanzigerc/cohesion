import Positive.Codiscrete
import Mathlib.CategoryTheory.Subterminal
import Mathlib.CategoryTheory.Balanced

/-! # Subterminals and agreement of discrete and codiscrete objects -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace Positive.PrecohesiveMorphism

universe v u₁ u₂
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]

variable (p : Cohesion.PrecohesiveMorphism E S)
local instance : p.discrete.Full := p.discreteFullyFaithful.full
local instance : p.discrete.Faithful := p.discreteFullyFaithful.faithful
local instance : p.codiscrete.Full := p.codiscreteFullyFaithful.full
local instance : p.codiscrete.Faithful := p.codiscreteFullyFaithful.faithful

/-- Every subterminal is fixed by the canonical epimorphism to `Π∇`. -/
theorem eta_isIso_of_subterminal [Balanced S] {Q : S} (hQ : IsSubterminal Q) :
    IsIso ((eta p).app Q) := by
  have : Mono ((eta p).app Q) := ⟨fun _ _ _ => hQ _ _⟩
  exact isIso_of_mono_of_epi ((eta p).app Q)

/-- The canonical comparison from discrete to codiscrete objects. -/
def discreteToCodiscrete : p.discrete ⟶ p.codiscrete :=
  p.adjunctions.rightTriple.leftToRight

/-- Counit formula for the discrete-to-codiscrete map. -/
theorem discreteToCodiscrete_app (A : S) :
    (discreteToCodiscrete p).app A =
      p.discrete.map (inv (p.adjunctions.adj₃.counit.app A)) ≫
        p.adjunctions.adj₂.counit.app (p.codiscrete.obj A) := by
  simp [discreteToCodiscrete, Adjunction.Triple.leftToRight_eq_counits,
    -Functor.map_inv]

/-- On pieces, discrete-to-codiscrete is precisely `η`, under `ΠΔ ≅ id`. -/
theorem pieces_discreteToCodiscrete (A : S) :
    p.pieces.map ((discreteToCodiscrete p).app A) =
      p.adjunctions.adj₁.counit.app A ≫ (eta p).app A := by
  rw [discreteToCodiscrete_app, Functor.map_comp]
  have hc := p.adjunctions.leftTriple.adj₁_counit_app_rightToLeft_app
    (p.codiscrete.obj A)
  dsimp only [Adjunction.Quadruple.leftTriple] at hc
  rw [← hc]
  simp only [eta, NatTrans.comp_app, NatIso.isIso_inv_app, Functor.whiskerLeft_app,
    theta, Adjunction.Quadruple.leftTriple]
  exact p.adjunctions.adj₁.counit_naturality_assoc
    (inv (p.adjunctions.adj₃.counit.app A))
    (p.adjunctions.leftTriple.rightToLeft.app (p.codiscrete.obj A))

/-- The points functor sends discrete-to-codiscrete to an isomorphism. -/
instance points_discreteToCodiscrete_isIso (A : S) :
    IsIso (p.points.map ((discreteToCodiscrete p).app A)) := by
  rw [discreteToCodiscrete_app, Functor.map_comp]
  infer_instance

/-- If `η_A` is invertible, then discrete and codiscrete agree at `A`. -/
theorem discreteToCodiscrete_isIso (A : S) [IsIso ((eta p).app A)] :
    IsIso ((discreteToCodiscrete p).app A) := by
  let d := (discreteToCodiscrete p).app A
  have hd : IsIso (p.pieces.map d) := by
    dsimp [d]
    rw [pieces_discreteToCodiscrete]
    infer_instance
  let r : p.codiscrete.obj A ⟶ p.discrete.obj A :=
    p.adjunctions.adj₁.unit.app (p.codiscrete.obj A) ≫
      p.discrete.map (inv (p.pieces.map d) ≫ p.adjunctions.adj₁.counit.app A)
  have h₁ : d ≫ r = 𝟙 _ := by
    dsimp [r]
    rw [← Category.assoc, ← p.adjunctions.adj₁.unit_naturality]
    simp only [Category.assoc, ← Functor.map_comp,
      IsIso.hom_inv_id_assoc]
    exact p.adjunctions.adj₁.right_triangle_components A
  have hΓ : p.points.map (r ≫ d) = p.points.map (𝟙 (p.codiscrete.obj A)) := by
    have hdΓ : IsIso (p.points.map d) := points_discreteToCodiscrete_isIso p A
    apply (cancel_epi (p.points.map d)).mp
    simp only [Functor.map_comp, ← Category.assoc]
    rw [← Functor.map_comp, h₁]
    simp
  have h₂ : r ≫ d = 𝟙 _ := by
    apply (p.adjunctions.adj₃.homEquiv _ A).symm.injective
    simpa only [Adjunction.homEquiv_symm_apply] using
      congrArg (fun f => f ≫ p.adjunctions.adj₃.counit.app A) hΓ
  exact ⟨⟨r, h₁, h₂⟩⟩

/-- Discrete and codiscrete agree on every subterminal. -/
theorem discreteToCodiscrete_subterminal_isIso [Balanced S] {Q : S}
    (hQ : IsSubterminal Q) : IsIso ((discreteToCodiscrete p).app Q) := by
  have := eta_isIso_of_subterminal p hQ
  exact discreteToCodiscrete_isIso p Q

/-- Naturality identifies the composite of `θ_X` with the image of the
codiscrete unit as `η_(Γ X)`. This is the quality-type identity on the open part. -/
theorem quality_open (X : E) :
    (theta p).app X ≫ p.pieces.map (p.adjunctions.adj₃.unit.app X) =
      (eta p).app (p.points.obj X) := by
  rw [← (theta p).naturality]
  have h : p.points.map (p.adjunctions.adj₃.unit.app X) =
      inv (p.adjunctions.adj₃.counit.app (p.points.obj X)) :=
    IsIso.eq_inv_of_inv_hom_id (p.adjunctions.adj₃.left_triangle_components X)
  simp only [eta, NatTrans.comp_app, NatIso.isIso_inv_app, Functor.whiskerLeft_app]
  rw [h]
  rfl

/-- If `η` is invertible at the points of `X`, then points and pieces agree
at `X`. -/
theorem theta_isIso_of_eta_points [Balanced S] (X : E)
    [IsIso ((eta p).app (p.points.obj X))] : IsIso ((theta p).app X) := by
  have : Mono ((theta p).app X ≫ p.pieces.map (p.adjunctions.adj₃.unit.app X)) := by
    rw [quality_open]
    infer_instance
  have : Mono ((theta p).app X) := mono_of_mono _ (p.pieces.map (p.adjunctions.adj₃.unit.app X))
  exact isIso_of_mono_of_epi _

end Positive.PrecohesiveMorphism
