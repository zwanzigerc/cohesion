import Positive.Cohesive
import Positive.ExponentialComparison
import Positive.Subterminals
import ToposPort.ClosedTopos
import Mathlib.CategoryTheory.Adjunction.Restrict

/-! # Restricting a cohesive quadruple to the closed complements -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits
open ToposPort.ClosedSubtopos

namespace Positive.ClosedRestriction

universe v u₁ u₂

section General
variable {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D]
  [HasBinaryProducts C] [HasBinaryProducts D]

/-- A product-preserving functor sends objects trivial over `P` to objects
trivial over its image of `P`, with any chosen identification of that image. -/
theorem map_isClosed (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {P : C} {Q : D} (e : F.obj P ≅ Q) {A : C} (hA : IsClosed P A) :
    IsClosed Q (F.obj A) := by
  let : IsIso (prod.fst : P ⨯ A ⟶ P) := hA
  have : IsIso (prod.fst : F.obj P ⨯ F.obj A ⟶ F.obj P) :=
    IsIso.of_isIso_fac_left (prodComparison_fst F P A)
  have h : IsIso (prod.map e.inv (𝟙 (F.obj A)) ≫ prod.fst ≫ e.hom) := inferInstance
  simpa [ToposPort.ClosedSubtopos.IsClosed] using h

/-- Restriction of a product-preserving functor to the two closed parts. -/
def restrict (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {P : C} {Q : D} (e : F.obj P ≅ Q) : ClosedObjects P ⥤ ClosedObjects Q :=
  ObjectProperty.lift (IsClosed Q) (inclusion P ⋙ F) (fun A => map_isClosed F e A.property)

instance restrict_full (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    [F.Full] {P : C} {Q : D} (e : F.obj P ≅ Q) : (restrict F e).Full := by
  unfold restrict
  infer_instance

instance restrict_faithful (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    [F.Faithful] {P : C} {Q : D} (e : F.obj P ≅ Q) : (restrict F e).Faithful := by
  unfold restrict
  infer_instance

/-- Restrict an adjunction whose two functors preserve products and take the
chosen subterminals to one another. -/
def restrictAdjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    [PreservesLimitsOfShape (Discrete WalkingPair) G]
    {P : C} {Q : D} (eF : F.obj P ≅ Q) (eG : G.obj Q ≅ P) :
    restrict F eF ⊣ restrict G eG :=
  adj.restrictFullyFaithful (ObjectProperty.fullyFaithfulι (IsClosed P)) (ObjectProperty.fullyFaithfulι (IsClosed Q))
    (Iso.refl _) (Iso.refl _)

@[simp]
theorem restrictAdjunction_unit_hom {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    [PreservesLimitsOfShape (Discrete WalkingPair) G]
    {P : C} {Q : D} (eF : F.obj P ≅ Q) (eG : G.obj Q ≅ P) (X : ClosedObjects P) :
    ((restrictAdjunction adj eF eG).unit.app X).hom = adj.unit.app X.obj := by
  have hh := adj.map_restrictFullyFaithful_unit_app
    (L := restrict F eF) (R := restrict G eG)
    (ObjectProperty.fullyFaithfulι (IsClosed P))
    (ObjectProperty.fullyFaithfulι (IsClosed Q)) (Iso.refl _) (Iso.refl _) X
  change ((restrictAdjunction adj eF eG).unit.app X).hom =
    adj.unit.app X.obj ≫ G.map (𝟙 (F.obj X.obj)) ≫ 𝟙 _ at hh
  simp only [G.map_id, Category.comp_id] at hh
  exact hh.trans (Category.comp_id _)

@[simp]
theorem restrictAdjunction_counit_hom {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [PreservesLimitsOfShape (Discrete WalkingPair) F]
    [PreservesLimitsOfShape (Discrete WalkingPair) G]
    {P : C} {Q : D} (eF : F.obj P ≅ Q) (eG : G.obj Q ≅ P) (X : ClosedObjects Q) :
    ((restrictAdjunction adj eF eG).counit.app X).hom = adj.counit.app X.obj := by
  have hh := adj.map_restrictFullyFaithful_counit_app
    (L := restrict F eF) (R := restrict G eG)
    (ObjectProperty.fullyFaithfulι (IsClosed P))
    (ObjectProperty.fullyFaithfulι (IsClosed Q)) (Iso.refl _) (Iso.refl _) X
  change ((restrictAdjunction adj eF eG).counit.app X).hom =
    𝟙 _ ≫ F.map (𝟙 (G.obj X.obj)) ≫ adj.counit.app X.obj at hh
  simpa only [F.map_id, Category.id_comp] using hh

end General

section Quadruple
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
local instance : PreservesFiniteProducts p.pieces := p.piecesPreservesFiniteProducts
local instance : p.discrete.IsRightAdjoint := p.adjunctions.adj₁.isRightAdjoint
local instance : p.points.IsRightAdjoint := p.adjunctions.adj₂.isRightAdjoint
local instance : p.codiscrete.IsRightAdjoint := p.adjunctions.adj₃.isRightAdjoint

/-- Pieces on the closed parts. -/
def pieces : ClosedObjects (p.discrete.obj P) ⥤ ClosedObjects P :=
  restrict p.pieces (asIso (p.adjunctions.adj₁.counit.app P))

/-- Discrete objects on the closed parts. -/
def discrete : ClosedObjects P ⥤ ClosedObjects (p.discrete.obj P) :=
  restrict p.discrete (Iso.refl _)

/-- Points on the closed parts. -/
def points : ClosedObjects (p.discrete.obj P) ⥤ ClosedObjects P :=
  restrict p.points (asIso (p.adjunctions.adj₂.unit.app P)).symm

/-- Codiscrete objects on the closed parts. -/
def codiscrete : ClosedObjects P ⥤ ClosedObjects (p.discrete.obj P) := by
  let := PrecohesiveMorphism.discreteToCodiscrete_subterminal_isIso p hP
  exact restrict p.codiscrete (asIso ((PrecohesiveMorphism.discreteToCodiscrete p).app P)).symm

/-- The actual four restricted adjoints. -/
def adjunctions : Adjunction.Quadruple (pieces p P) (discrete p P) (points p P)
    (codiscrete p P hP) := by
  let := PrecohesiveMorphism.discreteToCodiscrete_subterminal_isIso p hP
  exact {
    adj₁ := restrictAdjunction p.adjunctions.adj₁
      (asIso (p.adjunctions.adj₁.counit.app P)) (Iso.refl _)
    adj₂ := restrictAdjunction p.adjunctions.adj₂ (Iso.refl _)
      (asIso (p.adjunctions.adj₂.unit.app P)).symm
    adj₃ := restrictAdjunction p.adjunctions.adj₃
      (asIso (p.adjunctions.adj₂.unit.app P)).symm
      (asIso ((PrecohesiveMorphism.discreteToCodiscrete p).app P)).symm
  }

include hP in
/-- The discrete image of the chosen subterminal is subterminal. -/
theorem discrete_subterminal : IsSubterminal (p.discrete.obj P) := by
  intro X f g
  apply (p.adjunctions.adj₁.homEquiv X P).symm.injective
  exact hP _ _

local instance : (discrete p P).Full := by dsimp [discrete]; infer_instance
local instance : (discrete p P).Faithful := by dsimp [discrete]; infer_instance
local instance : (codiscrete p P hP).Full := by dsimp [codiscrete]; infer_instance
local instance : (codiscrete p P hP).Faithful := by dsimp [codiscrete]; infer_instance

/-- The canonical transformation for the restricted quadruple. -/
def theta : points p P ⟶ pieces p P := (adjunctions p P hP).leftTriple.rightToLeft

/-- Its underlying map is the original canonical points-to-pieces map. -/
theorem theta_hom (X : ClosedObjects (p.discrete.obj P)) :
    ((theta p P hP).app X).hom = (PrecohesiveMorphism.theta p).app X.obj := by
  apply p.discrete.map_injective
  have hh := congrArg (fun f => f.hom)
    ((adjunctions p P hP).leftTriple.map_rightToLeft_app X)
  change p.discrete.map (((theta p P hP).app X).hom) =
    (((adjunctions p P hP).adj₂.counit.app X).hom ≫
      ((adjunctions p P hP).adj₁.unit.app X).hom) at hh
  rw [hh]
  simp only [adjunctions, restrictAdjunction_counit_hom, restrictAdjunction_unit_hom,
    PrecohesiveMorphism.theta, Adjunction.Triple.map_rightToLeft_app,
    Adjunction.Quadruple.leftTriple]

/-- The restricted canonical map is epic by the ambient Nullstellensatz. -/
theorem theta_epi (X : ClosedObjects (p.discrete.obj P)) : Epi ((theta p P hP).app X) := by
  apply (inclusion P).epi_of_epi_map
  change Epi (((theta p P hP).app X).hom)
  rw [theta_hom]
  infer_instance

include hP in
/-- The restricted pieces functor preserves finite products. -/
theorem pieces_preservesFiniteProducts : PreservesFiniteProducts (pieces p P) := by
  let := ToposPort.elementaryTopos_hasFiniteColimits (C := E)
  let : (inclusion (p.discrete.obj P)).IsRightAdjoint :=
    (adjunction (p.discrete.obj P) (discrete_subterminal p P hP)).isRightAdjoint
  refine ⟨fun n => ?_⟩
  have : PreservesLimitsOfShape (Discrete (Fin n)) (pieces p P ⋙ inclusion P) := by
    change PreservesLimitsOfShape (Discrete (Fin n))
      (inclusion (p.discrete.obj P) ⋙ p.pieces)
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves (pieces p P) (inclusion P)

/-- The restriction is genuinely pre-cohesive: all three adjunctions, both
fully faithful inclusions, preservation axioms, and the canonical Nullstellensatz. -/
def precohesive : Cohesion.PrecohesiveMorphism
    (ClosedObjects (p.discrete.obj P)) (ClosedObjects P) where
  pieces := pieces p P
  discrete := discrete p P
  points := points p P
  codiscrete := codiscrete p P hP
  adjunctions := adjunctions p P hP
  discreteFullyFaithful := .ofFullyFaithful _
  codiscreteFullyFaithful := .ofFullyFaithful _
  discretePreservesFiniteLimits := by
    let : (discrete p P).IsRightAdjoint := (adjunctions p P hP).adj₁.isRightAdjoint
    infer_instance
  piecesPreservesFiniteProducts := pieces_preservesFiniteProducts p P hP
  nullstellensatz := theta_epi p P hP

section Continuity
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

variable [CartesianMonoidalCategory (ClosedObjects P)]
  [CartesianMonoidalCategory (ClosedObjects (p.discrete.obj P))]
  [MonoidalClosed (ClosedObjects P)]
  [MonoidalClosed (ClosedObjects (p.discrete.obj P))]
  [PreservesFiniteProducts (pieces p P)]
  [PreservesFiniteProducts (inclusion P)]
  [PreservesFiniteProducts (inclusion (p.discrete.obj P))]

/-- The restricted counit has precisely the ambient counit as underlying map. -/
theorem counit_hom (A : ClosedObjects P) :
    (((precohesive p P hP).adjunctions.adj₁.counit).app A).hom =
      p.adjunctions.adj₁.counit.app A.obj := by
  exact restrictAdjunction_counit_hom p.adjunctions.adj₁ _ _ A

/-- The closed Continuity comparison is the ambient comparison, transported
through the canonical exponential isomorphisms of the closed inclusions. -/
theorem continuityComparison_hom (X : ClosedObjects (p.discrete.obj P))
    (A : ClosedObjects P) :
    (inclusion P).map (PrecohesiveMorphism.continuityComparison (precohesive p P hP) X A) ≫
      (expComparison (inclusion P) A).natTrans.app ((pieces p P).obj X) =
    p.pieces.map ((expComparison (inclusion (p.discrete.obj P))
      ((discrete p P).obj A)).natTrans.app X) ≫
      PrecohesiveMorphism.continuityComparison p X.obj A.obj := by
  change (inclusion P).map
    ((expComparison (pieces p P) ((discrete p P).obj A)).natTrans.app X ≫
      (MonoidalClosed.pre (inv ((adjunctions p P hP).adj₁.counit.app A))).app _) ≫ _ = _
  rw [Functor.map_comp, Category.assoc]
  have hp := Positive.expComparison_pre (inclusion P)
    (inv ((adjunctions p P hP).adj₁.counit.app A)) ((pieces p P).obj X)
  dsimp only [Functor.id_obj, Functor.comp_obj] at hp
  rw [hp]
  rw [← Category.assoc, ← Positive.expComparison_comp]
  change (expComparison (inclusion (p.discrete.obj P) ⋙ p.pieces)
    ((discrete p P).obj A)).natTrans.app X ≫
      (MonoidalClosed.pre ((inclusion P).map
        (inv ((adjunctions p P hP).adj₁.counit.app A)))).app _ = _
  rw [Positive.expComparison_comp]
  simp only [Category.assoc, PrecohesiveMorphism.continuityComparison]
  congr 2
  simp only [Functor.map_inv]
  congr 2
  simp only [show (inclusion P).map ((adjunctions p P hP).adj₁.counit.app A) =
    p.adjunctions.adj₁.counit.app A.obj from counit_hom p P hP A]

variable [MonoidalClosedFunctor (inclusion P)]
  [MonoidalClosedFunctor (inclusion (p.discrete.obj P))]

/-- Full Continuity is inherited by the actual restricted quadruple. -/
theorem continuity (h : PrecohesiveMorphism.Continuity p) :
    PrecohesiveMorphism.Continuity (precohesive p P hP) := by
  intro X A
  have := h X.obj A.obj
  have hi : IsIso ((inclusion P).map
      (PrecohesiveMorphism.continuityComparison (precohesive p P hP) X A) ≫
      (expComparison (inclusion P) A).natTrans.app ((pieces p P).obj X)) := by
    rw [continuityComparison_hom]
    infer_instance
  have : IsIso ((inclusion P).map
      (PrecohesiveMorphism.continuityComparison (precohesive p P hP) X A)) :=
    IsIso.of_isIso_comp_right _ ((expComparison (inclusion P) A).natTrans.app ((pieces p P).obj X))
  exact isIso_of_reflects_iso _ (inclusion P)

end Continuity

/-- The closed restriction of a cohesive quadruple is cohesive. All category
structures and preservation hypotheses are derived from the ambient toposes. -/
def cohesive (h : PrecohesiveMorphism.Continuity p) :
    letI := elementaryClosedCartesianMonoidalCategory P hP
    letI := elementaryClosedCartesianMonoidalCategory _ (discrete_subterminal p P hP)
    letI := elementaryClosedMonoidalClosed P hP
    letI := elementaryClosedMonoidalClosed _ (discrete_subterminal p P hP)
    CohesiveMorphism (ClosedObjects (p.discrete.obj P)) (ClosedObjects P) := by
  letI := elementaryClosedCartesianMonoidalCategory P hP
  letI := elementaryClosedCartesianMonoidalCategory _ (discrete_subterminal p P hP)
  letI := elementaryClosedMonoidalClosed P hP
  letI := elementaryClosedMonoidalClosed _ (discrete_subterminal p P hP)
  let := ToposPort.elementaryTopos_hasFiniteColimits (C := E)
  let := ToposPort.elementaryTopos_hasFiniteColimits (C := S)
  let : (inclusion P).IsRightAdjoint := (adjunction P hP).isRightAdjoint
  let : (inclusion (p.discrete.obj P)).IsRightAdjoint :=
    (adjunction _ (discrete_subterminal p P hP)).isRightAdjoint
  let := pieces_preservesFiniteProducts p P hP
  let : MonoidalClosedFunctor (inclusion P) := by
    let := reflector_preservesFiniteProducts P hP
    exact cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts (inclusion P) (adjunction P hP)
  let : MonoidalClosedFunctor (inclusion (p.discrete.obj P)) := by
    let := reflector_preservesFiniteProducts _ (discrete_subterminal p P hP)
    exact cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts
      (inclusion (p.discrete.obj P)) (adjunction _ (discrete_subterminal p P hP))
  exact { toPrecohesiveMorphism := precohesive p P hP
          continuity := continuity p P hP h }

end Quadruple
end Positive.ClosedRestriction
