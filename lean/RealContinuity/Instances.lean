import Cohesion
import Positive
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Instances used by the ordinary real-continuity countermodel

* The sheaf exponentials of mathlib are stated for the monoidal structure of
  the full monoidal subcategory of presheaves. The cohesion API asks for
  exponentials with respect to the monoidal structure underlying the chosen
  finite products. The two structures are definitionally equal, but not at
  instance transparency, so the instance is restated here.
* `Type u` has the subobject classifier `ULift Prop`.
* Every monomorphism of types is a complemented coproduct inclusion, so the
  Boolean-base theorem of the baseline applies to every pre-cohesive morphism
  over `Type u`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace RealContinuity

universe u v

section Sheaves

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- Sheaf exponentials, for the monoidal structure of the chosen finite products. -/
instance sheafMonoidalClosed :
    @MonoidalClosed (Sheaf J (Type u)) _ SemiCartesianMonoidalCategory.toMonoidalCategory :=
  instMonoidalClosedSheafOfHasSheafifyOfFunctorOpposite J (Type u)

end Sheaves

section TypesClassifier

/-- The characteristic map of a monomorphism of types. -/
def typesChi {U X : Type u} (m : U ⟶ X) : X ⟶ ULift.{u} Prop :=
  ↾fun x => ⟨∃ a, m a = x⟩

/-- The truth map of the subobject classifier of types. -/
def typesTruth : PUnit.{u + 1} ⟶ ULift.{u} Prop := ↾fun _ => ⟨True⟩

theorem typesChi_isPullback {U X : Type u} (m : U ⟶ X) [Mono m] :
    IsPullback m (Types.isTerminalPUnit.from U) (typesChi m) typesTruth := by
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext a
    simp only [typesChi, typesTruth]
    exact ⟨fun _ => trivial, fun _ => ⟨a, rfl⟩⟩
  · rintro a b ⟨h, -⟩
    exact (mono_iff_injective m).mp inferInstance h
  · intro x _ hx
    have : (typesChi m x).down := by
      rw [hx]; exact trivial
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha, Subsingleton.elim _ _⟩

theorem typesChi_uniq {U X : Type u} (m : U ⟶ X) [Mono m] (χ' : X ⟶ ULift.{u} Prop)
    (hχ' : IsPullback m (Types.isTerminalPUnit.from U) χ' typesTruth) :
    χ' = typesChi m := by
  ext x
  constructor
  · intro hx
    have hx' : χ' x = typesTruth PUnit.unit := ULift.ext _ _ (propext ⟨fun _ => trivial, fun _ => hx⟩)
    obtain ⟨a, ha, -⟩ := Types.exists_of_isPullback hχ' x PUnit.unit hx'
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    have h := ConcreteCategory.congr_hom hχ'.w a
    simp only [types_comp_apply] at h
    change (χ' (m a)).down
    rw [h]
    exact trivial

/-- `ULift Prop` classifies subobjects of types. -/
def typesClassifier : Subobject.Classifier (Type u) :=
  Subobject.Classifier.mkOfTerminalΩ₀ PUnit Types.isTerminalPUnit (ULift.{u} Prop)
    typesTruth (fun m _ => typesChi m) (fun m _ => typesChi_isPullback m)
    (fun m _ χ' h => typesChi_uniq m χ' h)

instance : HasSubobjectClassifier (Type u) := ⟨⟨typesClassifier⟩⟩

end TypesClassifier

/-- Every monomorphism of types is one leg of a binary coproduct (classically). -/
theorem types_mono_complemented {A B : Type u} (m : A ⟶ B) [Mono m] :
    Positive.IsComplementedInclusion m :=
  ⟨_, _, ⟨Types.isCoprodOfMono m⟩⟩

/-- Every pre-cohesive morphism from an elementary topos to `Type u` is locally
connected: the baseline's Boolean-base theorem applies, since every mono in
`Type u` is complemented. Full Continuity is not assumed. -/
theorem locallyConnected_over_types {E : Type v} [Category.{u} E] [HasFiniteLimits E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [HasSubobjectClassifier E]
    (p : Cohesion.PrecohesiveMorphism E (Type u)) : p.LocallyConnected :=
  Positive.locallyConnected_of_boolean_elementaryTopos p
    (fun m _ => types_mono_complemented m)

end RealContinuity
