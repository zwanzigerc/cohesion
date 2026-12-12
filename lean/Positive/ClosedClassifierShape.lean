import Positive.OpenSupport
import Positive.Codiscrete
import ToposPort.ClosedClassifier
import ToposPort.SubobjectQuantification

/-! # The shape of the closed classifier is terminal

The closed classifier embeds as a retract of Ω by adjoining the open truth
value. Principality then makes its image under Π∇ terminal. The inclusion is
proved split; no preservation of arbitrary monomorphisms by Π∇ is assumed.
-/

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.HasSubobjectClassifier
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open ToposPort.ClassifierLogic ToposPort.ClosedSubtopos

universe v u
namespace Positive.PrincipalFilter
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [HasSubobjectClassifier C] [CartesianMonoidalCategory C] [MonoidalClosed C]

local instance : HasFiniteColimits C := ToposPort.elementaryTopos_hasFiniteColimits
local instance : Regular C := ToposPort.elementaryTopos_regular
local instance {X Y : C} (f : X ⟶ Y) : (Over.pullback f).IsLeftAdjoint :=
  ToposPort.elementaryTopos_pullback_isLeftAdjoint f

/-- Internal disjunction, classified by the actual union of subobjects. -/
def joinPred {X : C} (p q : X ⟶ Ω C) : X ⟶ Ω C :=
  classify (denote p ⊔ denote q)

/-- Internal disjunction commutes with change of context. -/
lemma comp_joinPred {X Y : C} (f : X ⟶ Y) (p q : Y ⟶ Ω C) :
    f ≫ joinPred p q = joinPred (f ≫ p) (f ≫ q) := by
  simp only [joinPred, ← classify_pullback, ToposPort.subobject_pullback_sup, denote_comp]

variable {T : C ⥤ C} (η : 𝟭 C ⟶ T)

/-- The support in any context maps to the open subterminal. -/
def generatorSupportToOpen (X : C) :
    (generatorSupport η X : C) ⟶ (openSupport η : C) := by
  let f := (Subobject.isPullback_aux ((classifier C).χ₀ X) (openSupport η)).choose
  have heq : (Subobject.pullback ((classifier C).χ₀ X)).obj (openSupport η) =
      generatorSupport η X := by
    simp only [openSupport, generatorSupport, ← denote_comp]
  exact eqToHom (congrArg (fun S : Subobject X => (S : C)) heq.symm) ≫ f

/-- Every closed truth value lies above the principal generator. -/
lemma closedOmega_above_generator :
    generatorSupport η (closedOmega (openSupport η : C)) ≤
      denote (closedOmegaInclusion (openSupport η : C)) := by
  rw [le_denote_iff]
  exact closedOmega_over (openSupport η : C)
    (generatorSupportToOpen η _) (generatorSupport η _).arrow

/-- Adjoin the open truth value to an arbitrary truth value. -/
def joinGenerator : Ω C ⟶ Ω C :=
  joinPred ((classifier C).χ₀ (Ω C) ≫ generator η) (𝟙 (Ω C))

/-- Adjoining the open truth value makes a predicate true over the open support. -/
lemma joinGenerator_closed :
    CartesianMonoidalCategory.snd (openSupport η : C) (Ω C) ≫ joinGenerator η =
      trueArrow ((openSupport η : C) ⊗ Ω C) := by
  rw [joinGenerator, comp_joinPred]
  have hs := supported_of_map_openSupport η
    (CartesianMonoidalCategory.fst (openSupport η : C) (Ω C))
  have ht : CartesianMonoidalCategory.snd (openSupport η : C) (Ω C) ≫
      (classifier C).χ₀ (Ω C) = (classifier C).χ₀ ((openSupport η : C) ⊗ Ω C) :=
    (classifier C).isTerminalΩ₀.hom_ext _ _
  rw [← Category.assoc, ht]
  change joinPred ((classifier C).χ₀ _ ≫ generator η) _ = _
  rw [show (classifier C).χ₀ _ ≫ generator η = trueArrow _ from hs]
  simp [joinPred]

/-- Retraction of the closed classifier's inclusion into Ω. -/
def closedOmegaRetraction : Ω C ⟶ closedOmega (openSupport η : C) :=
  closedOmegaLift (openSupport η : C) (joinGenerator η) (joinGenerator_closed η)

/-- The closed classifier embeds as a genuine split monomorphism. -/
lemma closedOmega_retract :
    closedOmegaInclusion (openSupport η : C) ≫ closedOmegaRetraction η = 𝟙 _ := by
  apply (cancel_mono (closedOmegaInclusion (openSupport η : C))).1
  simp only [Category.assoc, closedOmegaRetraction, closedOmegaLift_inclusion,
    Category.id_comp, joinGenerator, comp_joinPred, Category.comp_id]
  have ht : closedOmegaInclusion (openSupport η : C) ≫ (classifier C).χ₀ (Ω C) =
      (classifier C).χ₀ (closedOmega (openSupport η : C)) :=
    (classifier C).isTerminalΩ₀.hom_ext _ _
  rw [← Category.assoc, ht, joinPred]
  change classify (generatorSupport η _ ⊔ denote (closedOmegaInclusion _)) = _
  rw [sup_eq_right.mpr (closedOmega_above_generator η), classify_denote]

instance closedOmegaInclusion_isSplitMono :
    IsSplitMono (closedOmegaInclusion (openSupport η : C)) :=
  IsSplitMono.mk' ⟨closedOmegaRetraction η, closedOmega_retract η⟩

variable (hσ : MonicPowers T η) [PreservesFiniteProducts T]

include hσ in
/-- The natural epimorphism is constant on the closed classifier. -/
lemma eta_closedOmega_constant :
    η.app (closedOmega (openSupport η : C)) =
      (classifier C).χ₀ _ ≫ truthLeft (openSupport η : C) ≫
        η.app (closedOmega (openSupport η : C)) := by
  apply (cancel_mono (T.map (closedOmegaInclusion (openSupport η : C)))).1
  have he := (principal η hσ (closedOmegaInclusion (openSupport η : C))).mpr
    (closedOmega_above_generator η)
  rw [← η.naturality]
  rw [Category.assoc, Category.assoc, ← η.naturality]
  simpa only [Functor.id_map, Functor.id_obj, Category.assoc, truthLeft_inclusion_assoc,
    trueArrow] using he

/-- Under epicness, constancy says the shape of the closed classifier is terminal. -/
def closedOmegaShapeIso [Epi (η.app (closedOmega (openSupport η : C)))] :
    T.obj (closedOmega (openSupport η : C)) ≅ Ω₀ C where
  hom := (classifier C).χ₀ _
  inv := truthLeft (openSupport η : C) ≫ η.app _
  hom_inv_id := by
    apply (cancel_epi (η.app (closedOmega (openSupport η : C)))).1
    simp only [Category.comp_id]
    have ht : η.app (closedOmega (openSupport η : C)) ≫
        (classifier C).χ₀ (T.obj (closedOmega (openSupport η : C))) =
        (classifier C).χ₀ (closedOmega (openSupport η : C)) :=
      (classifier C).isTerminalΩ₀.hom_ext _ _
    rw [← Category.assoc, ht]
    exact (eta_closedOmega_constant η hσ).symm
  inv_hom_id := (classifier C).isTerminalΩ₀.hom_ext _ _

/-- The closed classifier has terminal shape. -/
def closedOmegaShape_isTerminal [Epi (η.app (closedOmega (openSupport η : C)))] :
    IsTerminal (T.obj (closedOmega (openSupport η : C))) :=
  (classifier C).isTerminalΩ₀.ofIso (closedOmegaShapeIso η hσ).symm

end Positive.PrincipalFilter

namespace Positive.PrecohesiveMorphism
universe u₁ u₂
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasFiniteLimits S] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S)

/-- For the actual pre-cohesive quadruple, monic Continuity makes the shape of
its closed classifier terminal. -/
def closedClassifierShapeIso (h : MonicContinuity p) :
    (T p).obj (closedOmega (PrincipalFilter.openSupport (eta p) : S)) ≅ Ω₀ S :=
  PrincipalFilter.closedOmegaShapeIso (eta p) (monicPowers p h)

/-- The terminality statement for use in the closed-part reduction. -/
def closedClassifierShape_isTerminal (h : MonicContinuity p) :
    IsTerminal ((T p).obj (closedOmega (PrincipalFilter.openSupport (eta p) : S))) :=
  (classifier S).isTerminalΩ₀.ofIso (closedClassifierShapeIso p h).symm

end Positive.PrecohesiveMorphism
