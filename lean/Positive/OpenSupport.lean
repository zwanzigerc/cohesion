import Positive.PrincipalFilter
import Mathlib.CategoryTheory.Subterminal

/-! # The open support of the principal truth-value filter

On objects supported by the generating truth value, the natural epimorphism
`η : Id → T` is an isomorphism. This is the open-part consequence of the
principal-filter calculation, for arbitrary elementary toposes.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.HasSubobjectClassifier
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open ToposPort.ClassifierLogic

universe v u
namespace Positive.PrincipalFilter
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [HasSubobjectClassifier C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  {T : C ⥤ C} (η : 𝟭 C ⟶ T) (hσ : MonicPowers T η)
  [PreservesFiniteProducts T]

/-- The subterminal which supports the open part. -/
def openSupport : Subobject (Ω₀ C) := denote (generator η)

omit [PreservesFiniteProducts T] in
/-- The support is an actual subterminal object. -/
theorem openSupport_isSubterminal : IsSubterminal (openSupport η : C) := by
  intro X f g
  apply (cancel_mono (openSupport η).arrow).mp
  exact (classifier C).isTerminalΩ₀.hom_ext _ _

/-- Support by the generating truth value, expressed without global elements. -/
def Supported (A : C) : Prop :=
  (classifier C).χ₀ A ≫ generator η = trueArrow A

omit [PreservesFiniteProducts T] in
lemma supported_of_map {A B : C} (f : A ⟶ B) (hB : Supported η B) :
    Supported η A := by
  have hterm : f ≫ (classifier C).χ₀ B = (classifier C).χ₀ A :=
    (classifier C).isTerminalΩ₀.hom_ext _ _
  dsimp only [Supported] at *
  rw [← hterm, Category.assoc, hB, comp_trueArrow]

omit [PreservesFiniteProducts T] in
/-- Every object admitting a map to the open subterminal is supported. -/
lemma supported_of_map_openSupport {A : C} (f : A ⟶ (openSupport η : C)) :
    Supported η A := by
  apply supported_of_map η f
  have hterm : (classifier C).χ₀ (openSupport η : C) = (openSupport η).arrow :=
    (classifier C).isTerminalΩ₀.hom_ext _ _
  dsimp only [Supported]
  rw [hterm]
  exact (le_denote_iff (openSupport η) (generator η)).mp le_rfl

include hσ in
/-- Equality on the support makes `η` monic on every supported object. -/
theorem eta_mono_of_supported (A : C) (hA : Supported η A) : Mono (η.app A) where
  right_cancellation {X} a b hab := by
    have hX := supported_of_map η a hA
    have htop : generatorSupport η X = ⊤ := by
      dsimp only [generatorSupport]
      rw [show (classifier C).χ₀ X ≫ generator η = trueArrow X from hX,
        denote_trueArrow]
    have : IsIso (generatorSupport η X).arrow :=
      (Subobject.isIso_arrow_iff_eq_top _).mpr htop
    exact (cancel_epi (generatorSupport η X).arrow).mp
      (equal_on_generator η hσ a b hab)

include hσ in
/-- An epic `η` is invertible on the open part. -/
theorem eta_isIso_of_supported [Balanced C] (A : C) [Epi (η.app A)]
    (hA : Supported η A) : IsIso (η.app A) := by
  have : Mono (η.app A) := eta_mono_of_supported η hσ A hA
  exact isIso_of_mono_of_epi _

include hσ in
/-- In particular this applies to every object of the slice over the open support. -/
theorem eta_isIso_of_map_openSupport [Balanced C] (A : C) [Epi (η.app A)]
    (f : A ⟶ (openSupport η : C)) : IsIso (η.app A) :=
  eta_isIso_of_supported η hσ A (supported_of_map_openSupport η f)

end Positive.PrincipalFilter
