import Positive.IntervalConstruction
import ToposPort.Adhesive
import ToposPort.PowerColimits

/-!
# Images of the interval attachment

A colimit-preserving functor sends the interval attachment's three pieces to
a jointly epimorphic family. If it sends the two interval endpoints jointly
to a monomorphism, the two resulting vertices are disjoint.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

namespace Positive.IntervalConstruction

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] [HasPushouts C]
  {D : Type u'} [Category.{v'} D]
  {Q B I : C} (m : Q ⟶ B) (e₀ e₁ : Q ⟶ I)
  (F : C ⥤ D) [PreservesColimitsOfSize.{0, 0} F]

/-- The images of the two vertices and the interval jointly cover the image attachment. -/
theorem map_cover_epi [HasBinaryCoproducts D] :
    Epi (coprod.desc (coprod.desc (F.map (vertex₀ m e₀ e₁))
      (F.map (vertex₁ m e₀ e₁))) (F.map (middle m e₀ e₁))) where
  left_cancellation {Z} a b hab := by
    have h₀ : F.map (vertex₀ m e₀ e₁) ≫ a = F.map (vertex₀ m e₀ e₁) ≫ b := by
      have h := congrArg (fun k =>
        (coprod.inl : F.obj B ⟶ F.obj B ⨿ F.obj B) ≫ coprod.inl ≫ k) hab
      simpa using h
    have h₁ : F.map (vertex₁ m e₀ e₁) ≫ a = F.map (vertex₁ m e₀ e₁) ≫ b := by
      have h := congrArg (fun k =>
        (coprod.inr : F.obj B ⟶ F.obj B ⨿ F.obj B) ≫ coprod.inl ≫ k) hab
      simpa using h
    have hI : F.map (middle m e₀ e₁) ≫ a = F.map (middle m e₀ e₁) ≫ b := by
      have h := congrArg (fun k =>
        (coprod.inr : F.obj I ⟶ (F.obj B ⨿ F.obj B) ⨿ F.obj I) ≫ k) hab
      simpa using h
    apply ((IsPushout.of_hasPushout (coprod.map m m) (coprod.desc e₀ e₁)).map F).hom_ext
    · apply BinaryCofan.IsColimit.hom_ext
        (isColimitOfHasBinaryCoproductOfPreservesColimit F B B)
      · simpa only [BinaryCofan.mk_inl, Category.assoc, vertex₀, F.map_comp] using h₀
      · simpa only [BinaryCofan.mk_inr, Category.assoc, vertex₁, F.map_comp] using h₁
    · exact hI

variable [HasFiniteLimits D] [CartesianMonoidalCategory D] [MonoidalClosed D]
  [HasSubobjectClassifier D]

local instance : HasFiniteColimits D := ToposPort.elementaryTopos_hasFiniteColimits

/-- Monic endpoint inclusion makes the entire vertex coproduct embed after applying `F`. -/
theorem map_vertex_inclusion_mono [Mono (F.map (coprod.desc e₀ e₁))] :
    Mono (F.map (pushout.inl (coprod.map m m) (coprod.desc e₀ e₁))) :=
  ToposPort.elementaryTopos_mono_pushout
    (((IsPushout.of_hasPushout (coprod.map m m) (coprod.desc e₀ e₁)).map F).flip)

/-- The images of the two vertices are disjoint whenever the endpoint pair remains monic. -/
theorem map_vertices_disjoint [Mono (F.map (coprod.desc e₀ e₁))] :
    IsPullback (initial.to (F.obj B)) (initial.to (F.obj B))
      (F.map (vertex₀ m e₀ e₁)) (F.map (vertex₁ m e₀ e₁)) := by
  have := map_vertex_inclusion_mono m e₀ e₁ F
  have h : IsPullback (initial.to (F.obj B)) (initial.to (F.obj B))
      (F.map (coprod.inl : B ⟶ B ⨿ B)) (F.map coprod.inr) := by
    exact (ToposPort.isPullback_coprod_initial (F.obj B) (F.obj B)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (PreservesColimitPair.iso F B B)
      (by simp) (by simp) (by simp) (by simp)
  refine IsPullback.mk' (Subsingleton.elim _ _) (fun _ _ _ hf hg => h.hom_ext hf hg) ?_
  intro T a b w
  apply h.exists_lift a b
  apply (cancel_mono (F.map (pushout.inl (coprod.map m m) (coprod.desc e₀ e₁)))).1
  simpa only [vertex₀, vertex₁, F.map_comp, Category.assoc] using w

end Positive.IntervalConstruction
