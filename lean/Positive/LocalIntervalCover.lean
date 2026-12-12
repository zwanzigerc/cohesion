import Positive.IntervalCover
import Positive.LocalSections
import ToposPort.ComplementDescent
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-! # The interval obstruction after an internally local section

Apply the global interval argument after taking the product with the covering
object. Complementedness then descends along the epimorphic projection.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

universe u v
namespace Positive.IntervalCover

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [CartesianMonoidalCategory C] [MonoidalClosed C] [HasSubobjectClassifier C]

omit [HasFiniteLimits C] [MonoidalClosed C] [HasSubobjectClassifier C] in
/-- Product with a fixed object preserves pullbacks. -/
theorem tensorRight_preservesPullbacks (V : C) :
    PreservesLimitsOfShape WalkingCospan (tensorRight V) := by
  let : BraidedCategory C := .ofCartesianMonoidalCategory
  let e : Over.star V ⋙ Over.forget V ≅ prod.functor.obj V :=
    NatIso.ofComponents (fun X => Iso.refl _) (by intros; simp)
  let := preservesLimitsOfShape_of_natIso (J := WalkingCospan) e
  let := preservesLimitsOfShape_of_natIso (J := WalkingCospan) (tensorLeftIsoProd V).symm
  exact preservesLimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)

omit [HasFiniteLimits C] [MonoidalClosed C] [HasSubobjectClassifier C] in
/-- The square formed by the first projections and a map is a pullback. -/
theorem isPullback_fst_whiskerRight {A B : C} (f : A ⟶ B) (V : C) :
    IsPullback (fst A V) (f ▷ V) f (fst B V) := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ (by simp)) ?_
  refine PullbackCone.IsLimit.mk _
    (fun s => lift s.fst (s.snd ≫ snd B V)) ?_ ?_ ?_
  · intro s
    simp
  · intro s
    apply hom_ext
    · simpa using s.condition
    · simp
  · intro s m hm₁ hm₂
    apply hom_ext
    · simpa using hm₁
    · have hh := congrArg (fun k => k ≫ snd B V) hm₂
      simpa using hh

section Functor
variable {D : Type*} [Category* D] [HasBinaryCoproducts C] [HasBinaryCoproducts D]

omit [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasSubobjectClassifier C] in
/-- A functor preserving epimorphisms and binary coproducts preserves a jointly epic pair. -/
theorem epi_coprod_desc_map (F : C ⥤ D) [F.PreservesEpimorphisms]
    [PreservesColimitsOfShape (Discrete WalkingPair) F]
    {A B Z : C} (a : A ⟶ Z) (b : B ⟶ Z) [Epi (coprod.desc a b)] :
    Epi (coprod.desc (F.map a) (F.map b)) := by
  have hh : coprodComparison F A B ≫ F.map (coprod.desc a b) =
      coprod.desc (F.map a) (F.map b) := by
    apply coprod.hom_ext <;> simp [← F.map_comp]
  rw [← hh]
  infer_instance

end Functor

attribute [local instance] ToposPort.elementaryTopos_regular
attribute [local instance] ToposPort.elementaryTopos_finitaryExtensive

/-- An internally locally split interval collapse forces its gluing subobject
to be complemented. The only structural assumptions are the elementary-topos axioms. -/
theorem isComplemented_of_local_section {Q B I H K : C} (m : Q ⟶ B) [Mono m]
    (v₀ v₁ : B ⟶ H) (w : I ⟶ H) (h : H ⟶ B) (r : I ⟶ Q)
    (c : H ⟶ K) (k₀ k₁ : B ⟶ K) (t : K ⟶ B)
    [HasBinaryCoproducts C] [HasInitial C]
    [Epi (coprod.desc (coprod.desc v₀ v₁) w)]
    (hv₀ : v₀ ≫ h = 𝟙 B) (hv₁ : v₁ ≫ h = 𝟙 B)
    (hw : w ≫ h = r ≫ m)
    (hc₀ : v₀ ≫ c = k₀) (hc₁ : v₁ ≫ c = k₁)
    (hct : c ≫ t = h) (hk₀ : k₀ ≫ t = 𝟙 B) (hk₁ : k₁ ≫ t = 𝟙 B)
    (hs : HasInternallyLocalSection c)
    (heq : IsPullback m m k₀ k₁)
    (disjoint : IsPullback (initial.to B) (initial.to B) v₀ v₁) :
    IsComplemented (Subobject.mk m) := by
  let := ToposPort.elementaryTopos_epis_stable_under_base_change (C := C)
  let : BraidedCategory C := .ofCartesianMonoidalCategory
  obtain ⟨V, v, hv, s, hs⟩ := hs
  let : Epi v := hv
  let F := tensorRight V
  let : PreservesLimitsOfShape WalkingCospan F := tensorRight_preservesPullbacks V
  have hep₀ : Epi (coprod.desc (F.map (coprod.desc v₀ v₁)) (F.map w)) :=
    epi_coprod_desc_map F _ _
  have hep : Epi (coprod.desc (coprod.desc (F.map v₀) (F.map v₁)) (F.map w)) := by
    have hh : coprod.map (coprodComparison F B B) (𝟙 (F.obj I)) ≫
        coprod.desc (F.map (coprod.desc v₀ v₁)) (F.map w) =
        coprod.desc (coprod.desc (F.map v₀) (F.map v₁)) (F.map w) := by
      apply coprod.hom_ext
      · apply coprod.hom_ext <;> simp [← F.map_comp]
      · simp
    rw [← hh]
    infer_instance
  have hd : IsPullback (initial.to (F.obj B)) (initial.to (F.obj B))
      (F.map v₀) (F.map v₁) := by
    let hi := isColimitOfHasInitialOfPreservesColimit F
    exact (disjoint.map F).of_iso (hi.uniqueUpToIso initialIsInitial)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (hi.hom_ext _ _) (hi.hom_ext _ _) (by simp) (by simp)
  have hcomp : IsComplemented (Subobject.mk (F.map m)) :=
    isComplemented_of_section (F.map m) (F.map v₀) (F.map v₁) (F.map w)
      (F.map h) (F.map r) (F.map c) (F.map k₀) (F.map k₁) (F.map t)
      (lift s (snd K V))
      (by simpa only [F.map_comp, F.map_id] using congrArg F.map hv₀)
      (by simpa only [F.map_comp, F.map_id] using congrArg F.map hv₁)
      (by simpa only [F.map_comp, F.map_id] using congrArg F.map hw)
      (by simpa only [F.map_comp, F.map_id] using congrArg F.map hc₀)
      (by simpa only [F.map_comp, F.map_id] using congrArg F.map hc₁)
      (by simpa only [F.map_comp, F.map_id] using congrArg F.map hct)
      (by simpa only [F.map_comp, F.map_id] using congrArg F.map hk₀)
      (by simpa only [F.map_comp, F.map_id] using congrArg F.map hk₁)
      (by apply hom_ext <;> simp [F, hs])
      (heq.map F) hd
  have hp : IsPullback (fst B V) (snd B V) (toUnit B) v := by
    have hh := IsPullback.of_is_product' (tensorProductIsBinaryProduct B V)
      isTerminalTensorUnit
    have he : v = isTerminalTensorUnit.from V := isTerminalTensorUnit.hom_ext _ _
    simpa only [toUnit, he] using hh
  have : Epi (fst B V) := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := MorphismProperty.epimorphisms C) hp.flip hv
  have : Mono (m ▷ V) := Functor.map_mono (tensorRight V) m
  apply ToposPort.isComplemented_of_pullback_epi (fst B V) (Subobject.mk m)
  rw [Subobject.pullback_obj_mk (isPullback_fst_whiskerRight m V)]
  exact hcomp

end Positive.IntervalCover
