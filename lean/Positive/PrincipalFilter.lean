import ToposPort.ClassifierLogic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# The principal truth-value filter: the monic Continuity argument

These results formalize the first main step of the positive cohesion theorem.
All predicates are morphisms to an actual subobject classifier, in arbitrary contexts.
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

/-- Monic comparison with powers, with its required compatibility with `η`. -/
structure MonicPowers (T : C ⥤ C) (η : 𝟭 C ⟶ T) where
  comparison (A B : C) : T.obj ((ihom B).obj A) ⟶ (ihom B).obj (T.obj A)
  mono (A B : C) : Mono (comparison A B)
  compatibility (A B : C) : η.app ((ihom B).obj A) ≫ comparison A B =
    (ihom B).map (η.app A)

attribute [instance] MonicPowers.mono

variable {T : C ⥤ C} (η : 𝟭 C ⟶ T) (hσ : MonicPowers T η)

/-- Naming a predicate using the classifier's terminal object. -/
def predicateName {A : C} (f : A ⟶ Ω C) : Ω₀ C ⟶ (ihom A).obj (Ω C) :=
  curry (CartesianMonoidalCategory.fst A (Ω₀ C) ≫ f)

/-- The infimum of an internally indexed family of truth values. -/
def allTruth {A : C} (f : A ⟶ Ω C) : Ω₀ C ⟶ Ω C :=
  predicateName f ≫ forallArrow A

@[simp] theorem allTruth_true (A : C) : allTruth (trueArrow A) = trueArrow (Ω₀ C) := by
  apply (forall_eq_true_iff A (predicateName (trueArrow A))).mpr
  simp [predicateName]

omit [HasFiniteLimits C] in
include hσ in
/-- Monic Continuity makes equality after `η` survive universal quantification. -/
theorem allTruth_congr {A : C} (f g : A ⟶ Ω C)
    (h : f ≫ η.app (Ω C) = g ≫ η.app (Ω C)) :
    allTruth f ≫ η.app (Ω C) = allTruth g ≫ η.app (Ω C) := by
  have hn : predicateName f ≫ η.app ((ihom A).obj (Ω C)) =
      predicateName g ≫ η.app ((ihom A).obj (Ω C)) := by
    apply (cancel_mono (hσ.comparison (Ω C) A)).mp
    simp only [Category.assoc, hσ.compatibility, predicateName,
      ← curry_natural_right]
    rw [h]
  have hnatur : forallArrow A ≫ η.app (Ω C) =
      η.app ((ihom A).obj (Ω C)) ≫ T.map (forallArrow A) := η.naturality _
  dsimp only [allTruth]
  rw [Category.assoc, Category.assoc, hnatur,
    ← Category.assoc, ← Category.assoc, hn]

/-- The top class of `η` is an actual subobject of Ω. -/
def topClass : C := equalizer (η.app (Ω C)) (trueArrow (Ω C) ≫ η.app (Ω C))

def topClassInclusion : topClass η ⟶ Ω C := equalizer.ι _ _

instance topClassInclusion_mono : Mono (topClassInclusion η) := by
  change Mono (equalizer.ι (η.app (Ω C)) (trueArrow (Ω C) ≫ η.app (Ω C)))
  infer_instance

/-- The truth value defining the principal filter. -/
def generator : Ω₀ C ⟶ Ω C := allTruth (topClassInclusion η)

include hσ in
/-- The key argument in the paper: the meet of the top class belongs to that class. -/
theorem generator_in_topClass :
    generator η ≫ η.app (Ω C) = trueArrow (Ω₀ C) ≫ η.app (Ω C) := by
  have h : topClassInclusion η ≫ η.app (Ω C) =
      trueArrow (topClass η) ≫ η.app (Ω C) := by
    have heq := equalizer.condition (η.app (Ω C)) (trueArrow (Ω C) ≫ η.app (Ω C))
    change topClassInclusion η ≫ η.app (Ω C) =
      topClassInclusion η ≫ (trueArrow (Ω C) ≫ η.app (Ω C)) at heq
    rw [← Category.assoc, comp_trueArrow] at heq
    exact heq
  simpa only [generator, allTruth_true] using allTruth_congr η hσ
    (topClassInclusion η) (trueArrow (topClass η)) h

/-- Universal quantification is a lower bound for the indexed family. -/
theorem allTruth_le {A : C} (f : A ⟶ Ω C) :
    denote ((classifier C).χ₀ A ≫ allTruth f) ≤ denote f := by
  let s : A ⟶ A ⊗ Ω₀ C := CartesianMonoidalCategory.lift (𝟙 A) ((classifier C).χ₀ A)
  have h := (Subobject.pullback s).monotone (forall_elim A (predicateName f))
  simpa only [← denote_comp, predicateName, uncurry_curry, ← Category.assoc,
    s, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
    Category.id_comp, allTruth] using h

omit [HasFiniteLimits C] [HasSubobjectClassifier C] [MonoidalClosed C] in
/-- Equality after a natural transformation between product-preserving functors
is compatible with pairing. -/
theorem pair_congr [PreservesFiniteProducts T] {X A B : C}
    (f f' : X ⟶ A) (g g' : X ⟶ B)
    (hf : f ≫ η.app A = f' ≫ η.app A)
    (hg : g ≫ η.app B = g' ≫ η.app B) :
    prod.lift f g ≫ η.app (A ⨯ B) = prod.lift f' g' ≫ η.app (A ⨯ B) := by
  apply (cancel_mono (prodComparison T A B)).mp
  apply prod.hom_ext
  · simp only [Category.assoc, prodComparison_fst]
    have hnat : η.app (A ⨯ B) ≫ T.map (prod.fst : A ⨯ B ⟶ A) =
        prod.fst ≫ η.app A := (η.naturality _).symm
    rw [hnat]
    simpa only [← Category.assoc, prod.lift_fst] using hf
  · simp only [Category.assoc, prodComparison_snd]
    have hnat : η.app (A ⨯ B) ≫ T.map (prod.snd : A ⨯ B ⟶ B) =
        prod.snd ≫ η.app B := (η.naturality _).symm
    rw [hnat]
    simpa only [← Category.assoc, prod.lift_snd] using hg

omit [MonoidalClosed C] in
/-- Equality after `η` is a congruence for internal conjunction. -/
theorem meetPred_congr [PreservesFiniteProducts T] {X : C}
    (p p' q q' : X ⟶ Ω C)
    (hp : p ≫ η.app (Ω C) = p' ≫ η.app (Ω C))
    (hq : q ≫ η.app (Ω C) = q' ≫ η.app (Ω C)) :
    meetPred p q ≫ η.app (Ω C) = meetPred p' q' ≫ η.app (Ω C) := by
  have hnat : andArrow ≫ η.app (Ω C) =
      η.app (Ω C ⨯ Ω C) ≫ T.map andArrow := η.naturality _
  rw [← andArrow_lift p q, ← andArrow_lift p' q', Category.assoc,
    Category.assoc, hnat, ← Category.assoc, ← Category.assoc,
    pair_congr η p p' q q' hp hq]

/-- The top class of `η` is upward closed, proved directly from conjunction. -/
theorem topClass_upward [PreservesFiniteProducts T] {X : C}
    (p q : X ⟶ Ω C) (hpq : denote p ≤ denote q)
    (hp : p ≫ η.app (Ω C) = trueArrow X ≫ η.app (Ω C)) :
    q ≫ η.app (Ω C) = trueArrow X ≫ η.app (Ω C) := by
  have h := meetPred_congr η p (trueArrow X) q q hp rfl
  have hmeet : meetPred p q = p := by
    rw [meetPred, inf_eq_left.mpr hpq, classify_denote]
  have htop : meetPred (trueArrow X) q = q := by
    simp only [meetPred, denote_trueArrow, top_inf_eq, classify_denote]
  rw [hmeet, htop, hp] at h
  exact h.symm

include hσ in
/-- Principality holds internally, in every context `X`:
a truth value belongs to the top class exactly when the generator implies it. -/
theorem principal [PreservesFiniteProducts T] {X : C} (q : X ⟶ Ω C) :
    q ≫ η.app (Ω C) = trueArrow X ≫ η.app (Ω C) ↔
      denote ((classifier C).χ₀ X ≫ generator η) ≤ denote q := by
  constructor
  · intro hq
    have heq : q ≫ η.app (Ω C) =
        q ≫ (trueArrow (Ω C) ≫ η.app (Ω C)) := by
      rw [← Category.assoc, comp_trueArrow, hq]
    let g : X ⟶ topClass η := equalizer.lift q heq
    have hg : g ≫ topClassInclusion η = q := equalizer.lift_ι _ _
    have h := (Subobject.pullback g).monotone (allTruth_le (topClassInclusion η))
    have hterm : g ≫ (classifier C).χ₀ (topClass η) = (classifier C).χ₀ X :=
      (classifier C).isTerminalΩ₀.hom_ext _ _
    simpa only [← denote_comp, ← Category.assoc, hterm, hg, generator] using h
  · intro hq
    apply topClass_upward η ((classifier C).χ₀ X ≫ generator η) q hq
    rw [Category.assoc, generator_in_topClass η hσ,
      ← Category.assoc, comp_trueArrow]

/-- The subobject of a context on which the generator is true. -/
def generatorSupport (X : C) : Subobject X :=
  denote ((classifier C).χ₀ X ≫ generator η)

include hσ in
/-- Equality after `η` implies equality on the open support of the generator.
This holds for generalized elements of every object, not just truth values. -/
theorem equal_on_generator [PreservesFiniteProducts T] {X A : C} (a b : X ⟶ A)
    (hab : a ≫ η.app A = b ≫ η.app A) :
    (generatorSupport η X).arrow ≫ a = (generatorSupport η X).arrow ≫ b := by
  let d : A ⟶ A ⨯ A := prod.lift (𝟙 A) (𝟙 A)
  let δ : A ⨯ A ⟶ Ω C := χ d
  have hd : prod.lift a a ≫ δ = trueArrow X := by
    apply (comp_chi_eq_true_iff d (prod.lift a a)).mpr
    exact ⟨a, by simp [d]⟩
  have hnatur : δ ≫ η.app (Ω C) = η.app (A ⨯ A) ≫ T.map δ := η.naturality δ
  have hδ : (prod.lift a b ≫ δ) ≫ η.app (Ω C) =
      trueArrow X ≫ η.app (Ω C) := by
    rw [Category.assoc, hnatur, ← Category.assoc,
      pair_congr η a a b a rfl hab.symm, Category.assoc, ← hnatur,
      ← Category.assoc, hd]
  have hp := (principal η hσ (prod.lift a b ≫ δ)).mp hδ
  change generatorSupport η X ≤ denote (prod.lift a b ≫ δ) at hp
  have heq := (le_denote_iff _ _).mp hp
  rw [← Category.assoc] at heq
  obtain ⟨g, hg⟩ := (comp_chi_eq_true_iff d
    ((generatorSupport η X).arrow ≫ prod.lift a b)).mp heq
  have ha := congrArg (fun k => k ≫ (prod.fst : A ⨯ A ⟶ A)) hg
  have hb := congrArg (fun k => k ≫ (prod.snd : A ⨯ A ⟶ A)) hg
  simp only [d, Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] at ha hb
  exact ha.symm.trans hb

include hσ in
/-- The complete truth-value congruence: the images of two truth values agree
exactly when they agree on the support of the generator. This is the categorical
form of `ηΩ(a)=ηΩ(b) ↔ P ⇒ (a ↔ b)`. -/
theorem truth_congruence [PreservesFiniteProducts T] {X : C} (a b : X ⟶ Ω C) :
    a ≫ η.app (Ω C) = b ≫ η.app (Ω C) ↔
      (generatorSupport η X).arrow ≫ a = (generatorSupport η X).arrow ≫ b := by
  constructor
  · exact equal_on_generator η hσ a b
  · intro hab
    let p : X ⟶ Ω C := (classifier C).χ₀ X ≫ generator η
    have hp : p ≫ η.app (Ω C) = trueArrow X ≫ η.app (Ω C) := by
      dsimp only [p]
      rw [Category.assoc, generator_in_topClass η hσ, ← Category.assoc, comp_trueArrow]
    have hinf : denote p ⊓ denote a = denote p ⊓ denote b := by
      rw [Subobject.inf_eq_map_pullback, Subobject.inf_eq_map_pullback]
      apply congrArg (Subobject.map (denote p).arrow).obj
      rw [← denote_comp, ← denote_comp]
      exact congrArg denote hab
    have hmeet : meetPred p a = meetPred p b := congrArg classify hinf
    have ha := meetPred_congr η p (trueArrow X) a a hp rfl
    have hb := meetPred_congr η p (trueArrow X) b b hp rfl
    simp only [meetPred, denote_trueArrow, top_inf_eq, classify_denote] at ha hb
    exact ha.symm.trans ((congrArg (fun f => f ≫ η.app (Ω C)) hmeet).trans hb)

end Positive.PrincipalFilter
