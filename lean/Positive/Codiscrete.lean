import Positive.Continuity
import Positive.PrincipalFilter

/-! # The points-to-pieces endofunctor on codiscrete objects

The functor `T = Π ∇` and its epic unit are constructed from the given
quadruple. Its comparison with powers comes from actual monic Continuity.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalClosed

namespace Positive.PrecohesiveMorphism

universe v u₁ u₂
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]

variable (p : Cohesion.PrecohesiveMorphism E S)
local instance : p.discrete.Full := p.discreteFullyFaithful.full
local instance : p.discrete.Faithful := p.discreteFullyFaithful.faithful
local instance : p.codiscrete.Full := p.codiscreteFullyFaithful.full
local instance : p.codiscrete.Faithful := p.codiscreteFullyFaithful.faithful
local instance : PreservesFiniteProducts p.pieces := p.piecesPreservesFiniteProducts
local instance : p.points.IsRightAdjoint := p.adjunctions.adj₂.isRightAdjoint
local instance : p.codiscrete.IsRightAdjoint := p.adjunctions.adj₃.isRightAdjoint

/-- The endofunctor `Π ∇` of the base. -/
def T : S ⥤ S := p.codiscrete ⋙ p.pieces

instance T_preservesFiniteProducts : PreservesFiniteProducts (T p) := by
  unfold T
  infer_instance

/-- The natural epimorphism `id → Π ∇`. -/
def eta : 𝟭 S ⟶ T p :=
  inv p.adjunctions.adj₃.counit ≫ Functor.whiskerLeft p.codiscrete (theta p)

instance eta_epi (A : S) : Epi ((eta p).app A) := by
  simp only [eta, NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.isIso_inv_app]
  infer_instance

/-- The product isomorphism `Γ(Δ B × X) ≅ B × Γ X`. -/
def pointsDiscreteProductIso (B : S) :
    tensorLeft (p.discrete.obj B) ⋙ p.points ≅ p.points ⋙ tensorLeft B :=
  prodComparisonNatIso p.points (p.discrete.obj B) ≪≫
    Functor.isoWhiskerLeft p.points
      ((curriedTensor S).mapIso (asIso (p.adjunctions.adj₂.unit.app B)).symm)

/-- The canonical codiscrete exponential isomorphism, obtained by transposing
`Γ(Δ B × X) ≅ B × Γ X` across the two exponential adjunctions. -/
def codiscreteExponentialIso (A B : S) :
    p.codiscrete.obj ((ihom B).obj A) ≅
      (ihom (p.discrete.obj B)).obj (p.codiscrete.obj A) :=
  (conjugateIsoEquiv (p.adjunctions.adj₃.comp (ihom.adjunction B))
    ((ihom.adjunction (p.discrete.obj B)).comp p.adjunctions.adj₃)
    (pointsDiscreteProductIso p B)).app A

/-- The comparison `T(A^B) → (T A)^B` supplied by Continuity. -/
def sigma (A B : S) : (T p).obj ((ihom B).obj A) ⟶ (ihom B).obj ((T p).obj A) :=
  p.pieces.map (codiscreteExponentialIso p A B).hom ≫
    continuityComparison p (p.codiscrete.obj A) B

theorem sigma_mono (h : MonicContinuity p) (A B : S) : Mono (sigma p A B) := by
  have : Mono (continuityComparison p (p.codiscrete.obj A) B) :=
    h (p.codiscrete.obj A) B
  dsimp [sigma]
  infer_instance

/-- Evaluation characterizes the codiscrete exponential comparison. -/
theorem codiscreteExponentialIso_evaluation (A B : S) :
    p.points.map (uncurry (codiscreteExponentialIso p A B).hom) ≫
      p.adjunctions.adj₃.counit.app A =
    CartesianMonoidalCategory.prodComparison p.points (p.discrete.obj B)
        (p.codiscrete.obj ((ihom B).obj A)) ≫
      (inv (p.adjunctions.adj₂.unit.app B) ⊗ₘ
        p.adjunctions.adj₃.counit.app ((ihom B).obj A)) ≫ (ihom.ev B).app A := by
  simp [codiscreteExponentialIso, pointsDiscreteProductIso, uncurry_eq,
    Adjunction.comp_counit_app, Functor.map_comp,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- Transposing a map through the points exponential comparison. -/
theorem uncurry_pointsExponentialComparison {Y X : E} (B : S)
    (f : Y ⟶ (ihom (p.discrete.obj B)).obj X) :
    uncurry (p.points.map f ≫ pointsExponentialComparison p X B) =
      (p.adjunctions.adj₂.unit.app B ▷ p.points.obj Y) ≫
      inv (CartesianMonoidalCategory.prodComparison p.points (p.discrete.obj B) Y) ≫
      p.points.map (uncurry f) := by
  unfold pointsExponentialComparison
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, uncurry_expComparison]
  rw [← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc]
  rw [← Functor.map_comp]
  rfl

/-- Compatibility of the codiscrete exponential isomorphism with counits. -/
theorem points_codiscreteExponentialIso (A B : S) :
    p.points.map (codiscreteExponentialIso p A B).hom ≫
      pointsExponentialComparison p (p.codiscrete.obj A) B ≫
      (ihom B).map (p.adjunctions.adj₃.counit.app A) =
    p.adjunctions.adj₃.counit.app ((ihom B).obj A) := by
  apply MonoidalClosed.uncurry_injective
  rw [← Category.assoc, uncurry_natural_right, uncurry_pointsExponentialComparison]
  rw [Category.assoc, Category.assoc, codiscreteExponentialIso_evaluation]
  simp only [IsIso.inv_hom_id_assoc]
  rw [MonoidalCategory.tensorHom_def]
  simp only [← Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight]
  simp [Functor.id_obj, uncurry_eq]

/-- The exact compatibility with the unit required in the principal-filter
argument of the paper. -/
theorem eta_sigma (A B : S) :
    (eta p).app ((ihom B).obj A) ≫ sigma p A B =
      (ihom B).map ((eta p).app A) := by
  simp only [eta, sigma, NatTrans.comp_app, Functor.whiskerLeft_app,
    NatIso.isIso_inv_app, Category.assoc]
  rw [← (theta p).naturality_assoc, continuity_theta]
  rw [Functor.map_comp]
  suffices h : inv (p.adjunctions.adj₃.counit.app ((ihom B).obj A)) ≫
      p.points.map (codiscreteExponentialIso p A B).hom ≫
      pointsExponentialComparison p (p.codiscrete.obj A) B =
      (ihom B).map (inv (p.adjunctions.adj₃.counit.app A)) by
    simpa only [Category.assoc] using congrArg
      (fun f => f ≫ (ihom B).map ((theta p).app (p.codiscrete.obj A))) h
  apply (cancel_mono ((ihom B).map (p.adjunctions.adj₃.counit.app A))).mp
  simp only [Category.assoc]
  rw [points_codiscreteExponentialIso, IsIso.inv_hom_id, ← Functor.map_comp]
  simp

/-- Monic Continuity supplies all the hypotheses of the principal-filter
construction, with `T` and `η` coming from the original geometric morphism. -/
def monicPowers [HasFiniteLimits S] [HasSubobjectClassifier S]
    (h : MonicContinuity p) : PrincipalFilter.MonicPowers (T p) (eta p) where
  comparison := sigma p
  mono := sigma_mono p h
  compatibility := eta_sigma p

end Positive.PrecohesiveMorphism
