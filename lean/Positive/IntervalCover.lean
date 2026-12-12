import Positive.IntervalObstruction
import ToposPort.UniversalCoproducts
import ToposPort.Elementary

/-!
# The covering argument for the interval obstruction

This file derives the two covering equations required by `IntervalObstruction`
from an actual jointly epic family of two vertices and interval points. No
covering equation is included as an assumption of the final result.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

universe v u

namespace Positive.IntervalCover

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- Factoring both legs of a binary coproduct factors their induced map. -/
theorem factors_of_coprod_cases [FinitaryExtensive C] {A B X Y : C}
    (a : X ⟶ A ⨿ B) (b : X ⟶ Y) (U : Subobject Y)
    (left : ∀ {Z : C} (f : Z ⟶ A) (g : Z ⟶ X),
      f ≫ coprod.inl = g ≫ a → U.Factors (g ≫ b))
    (right : ∀ {Z : C} (f : Z ⟶ B) (g : Z ⟶ X),
      f ≫ coprod.inr = g ≫ a → U.Factors (g ≫ b)) : U.Factors b := by
  let p := pullback.snd (coprod.inl : A ⟶ A ⨿ B) a
  let q := pullback.snd (coprod.inr : B ⟶ A ⨿ B) a
  let c : BinaryCofan (pullback coprod.inl a) (pullback coprod.inr a) := BinaryCofan.mk p q
  have hc : IsColimit c :=
    (((BinaryCofan.isVanKampen_iff _).mp
      (FinitaryExtensive.vanKampen _ (coprodIsCoprod A B))) c
        (pullback.fst _ _) (pullback.fst _ _) a
        (pullback.condition) (pullback.condition)).mpr
      ⟨(IsPullback.of_hasPullback _ _).flip,
        (IsPullback.of_hasPullback _ _).flip⟩ |>.some
  have hp : U.Factors (p ≫ b) := left (pullback.fst _ _) p pullback.condition
  have hq : U.Factors (q ≫ b) := right (pullback.fst _ _) q pullback.condition
  let d := BinaryCofan.mk (U.factorThru _ hp) (U.factorThru _ hq)
  rw [Subobject.factors_iff]
  refine ⟨hc.desc d, ?_⟩
  apply BinaryCofan.IsColimit.hom_ext hc
  · change c.ι.app ⟨WalkingPair.left⟩ ≫ (hc.desc d ≫ U.arrow) = p ≫ b
    rw [← Category.assoc, hc.fac]
    exact U.factorThru_arrow _ hp
  · change c.ι.app ⟨WalkingPair.right⟩ ≫ (hc.desc d ≫ U.arrow) = q ≫ b
    rw [← Category.assoc, hc.fac]
    exact U.factorThru_arrow _ hq

/-- A jointly epic binary family permits exhaustive local case distinction. -/
theorem subobject_top_of_epi_cases [FinitaryExtensive C] [Balanced C]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange]
    {A B X Y : C} (f : A ⟶ Y) (g : B ⟶ Y) [Epi (coprod.desc f g)]
    (l : X ⟶ Y) (U : Subobject X)
    (left : ∀ {Z : C} (a : Z ⟶ A) (b : Z ⟶ X), a ≫ f = b ≫ l → U.Factors b)
    (right : ∀ {Z : C} (a : Z ⟶ B) (b : Z ⟶ X), a ≫ g = b ≫ l → U.Factors b) :
    U = ⊤ := by
  let e := coprod.desc f g
  let p := pullback.fst e l
  let q := pullback.snd e l
  have : Epi q := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := MorphismProperty.epimorphisms C) (IsPullback.of_hasPullback e l)
      (by dsimp [e]; infer_instance)
  have hq : U.Factors q := factors_of_coprod_cases p q U
    (fun a b h => left a (b ≫ q) (by
      calc
        a ≫ f = (a ≫ coprod.inl) ≫ e := by simp [e]
        _ = (b ≫ p) ≫ e := by rw [h]
        _ = (b ≫ q) ≫ l := by simp only [p, q, Category.assoc, pullback.condition]))
    (fun a b h => right a (b ≫ q) (by
      calc
        a ≫ g = (a ≫ coprod.inr) ≫ e := by simp [e]
        _ = (b ≫ p) ≫ e := by rw [h]
        _ = (b ≫ q) ≫ l := by simp only [p, q, Category.assoc, pullback.condition]))
  have : Epi U.arrow := epi_of_epi_fac (U.factorThru_arrow q hq)
  exact (Subobject.isIso_arrow_iff_eq_top U).mp (isIso_of_mono_of_epi U.arrow)

/-- Three exhaustive cases: two vertices and an interval point. -/
theorem subobject_top_of_three_epi_cases [FinitaryExtensive C] [Balanced C]
    [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange]
    {B I X H : C} (v₀ v₁ : B ⟶ H) (w : I ⟶ H)
    [Epi (coprod.desc (coprod.desc v₀ v₁) w)]
    (l : X ⟶ H) (U : Subobject X)
    (left : ∀ {Z : C} (a : Z ⟶ B) (b : Z ⟶ X), a ≫ v₀ = b ≫ l → U.Factors b)
    (right : ∀ {Z : C} (a : Z ⟶ B) (b : Z ⟶ X), a ≫ v₁ = b ≫ l → U.Factors b)
    (interval : ∀ {Z : C} (a : Z ⟶ I) (b : Z ⟶ X), a ≫ w = b ≫ l → U.Factors b) :
    U = ⊤ := by
  apply subobject_top_of_epi_cases (coprod.desc v₀ v₁) w l U _ interval
  intro Z a b h
  apply factors_of_coprod_cases a b U
  · intro Z' a' b' hh
    apply left a' (b' ≫ b)
    calc
      a' ≫ v₀ = (a' ≫ coprod.inl) ≫ coprod.desc v₀ v₁ := by simp
      _ = (b' ≫ a) ≫ coprod.desc v₀ v₁ := by rw [hh]
      _ = (b' ≫ b) ≫ l := by simpa only [Category.assoc] using congrArg (b' ≫ ·) h
  · intro Z' a' b' hh
    apply right a' (b' ≫ b)
    calc
      a' ≫ v₁ = (a' ≫ coprod.inr) ≫ coprod.desc v₀ v₁ := by simp
      _ = (b' ≫ a) ≫ coprod.desc v₀ v₁ := by rw [hh]
      _ = (b' ≫ b) ≫ l := by simpa only [Category.assoc] using congrArg (b' ≫ ·) h

section Interval

variable [FinitaryExtensive C] [HasSubobjectClassifier C] [HasImages C]
  [(MorphismProperty.epimorphisms C).IsStableUnderBaseChange]

/-- A lift of the first quotient vertex is locally either that vertex or an
interval point over the gluing subobject. The covering equation is proved. -/
theorem lift_cover {Q B I H K : C} (m : Q ⟶ B) [Mono m]
    (v₀ v₁ : B ⟶ H) (w : I ⟶ H) (h : H ⟶ B) (r : I ⟶ Q)
    (c : H ⟶ K) (k₀ k₁ : B ⟶ K) (l : B ⟶ H)
    [Epi (coprod.desc (coprod.desc v₀ v₁) w)]
    (hv₀ : v₀ ≫ h = 𝟙 B) (hv₁ : v₁ ≫ h = 𝟙 B)
    (hw : w ≫ h = r ≫ m)
    (hc₀ : v₀ ≫ c = k₀) (hc₁ : v₁ ≫ c = k₁)
    (hl : l ≫ c = k₀) (hlbase : l ≫ h = 𝟙 B)
    (heq : IsPullback m m k₀ k₁) :
    Subobject.mk m ⊔ equalizerSubobject l v₀ = ⊤ := by
  apply subobject_top_of_three_epi_cases v₀ v₁ w l
  · intro Z a b hab
    have he : a = b := by
      have hb := congrArg (fun f => f ≫ h) hab
      simpa only [Category.assoc, hv₀, hlbase, Category.comp_id] using hb
    subst a
    exact Subobject.factors_of_le b le_sup_right
      (equalizerSubobject_factors l v₀ b hab.symm)
  · intro Z a b hab
    have he : a = b := by
      have hb := congrArg (fun f => f ≫ h) hab
      simpa only [Category.assoc, hv₁, hlbase, Category.comp_id] using hb
    subst a
    have hb : b ≫ k₀ = b ≫ k₁ := by
      have hb := congrArg (fun f => f ≫ c) hab
      simpa only [Category.assoc, hc₁, hl] using hb.symm
    apply Subobject.factors_of_le b le_sup_left
    exact ⟨heq.lift b b hb, heq.lift_fst _ _ _⟩
  · intro Z a b hab
    have hb : (a ≫ r) ≫ m = b := by
      have hb := congrArg (fun f => f ≫ h) hab
      simpa only [Category.assoc, hw, hlbase, Category.comp_id] using hb
    exact Subobject.factors_of_le b le_sup_left ⟨a ≫ r, hb⟩

/-- Reordering the two vertex cases preserves joint epimorphy. -/
theorem epi_swap_vertices {B I H : C} (v₀ v₁ : B ⟶ H) (w : I ⟶ H)
    [Epi (coprod.desc (coprod.desc v₀ v₁) w)] :
    Epi (coprod.desc (coprod.desc v₁ v₀) w) := by
  have h : coprod.map (coprod.braiding B B).hom (𝟙 I) ≫
      coprod.desc (coprod.desc v₀ v₁) w = coprod.desc (coprod.desc v₁ v₀) w := by
    apply coprod.hom_ext <;> simp
  rw [← h]
  infer_instance

/-- A globally split interval-collapse map forces its gluing subobject to be
complemented. All cover equations are derived from joint epimorphy. -/
theorem isComplemented_of_section {Q B I H K : C} (m : Q ⟶ B) [Mono m]
    (v₀ v₁ : B ⟶ H) (w : I ⟶ H) (h : H ⟶ B) (r : I ⟶ Q)
    (c : H ⟶ K) (k₀ k₁ : B ⟶ K) (t : K ⟶ B) (s : K ⟶ H)
    [Epi (coprod.desc (coprod.desc v₀ v₁) w)]
    (hv₀ : v₀ ≫ h = 𝟙 B) (hv₁ : v₁ ≫ h = 𝟙 B)
    (hw : w ≫ h = r ≫ m)
    (hc₀ : v₀ ≫ c = k₀) (hc₁ : v₁ ≫ c = k₁)
    (hct : c ≫ t = h) (hk₀ : k₀ ≫ t = 𝟙 B) (hk₁ : k₁ ≫ t = 𝟙 B)
    (hs : s ≫ c = 𝟙 K)
    (heq : IsPullback m m k₀ k₁)
    (disjoint : IsPullback (initial.to B) (initial.to B) v₀ v₁) :
    IsComplemented (Subobject.mk m) := by
  have hl₀ : (k₀ ≫ s) ≫ c = k₀ := by rw [Category.assoc, hs, Category.comp_id]
  have hl₁ : (k₁ ≫ s) ≫ c = k₁ := by rw [Category.assoc, hs, Category.comp_id]
  have hb₀ : (k₀ ≫ s) ≫ h = 𝟙 B := by rw [← hct, ← Category.assoc, hl₀, hk₀]
  have hb₁ : (k₁ ≫ s) ≫ h = 𝟙 B := by rw [← hct, ← Category.assoc, hl₁, hk₁]
  have cover₀ := lift_cover m v₀ v₁ w h r c k₀ k₁ (k₀ ≫ s)
    hv₀ hv₁ hw hc₀ hc₁ hl₀ hb₀ heq
  have : Epi (coprod.desc (coprod.desc v₁ v₀) w) := epi_swap_vertices v₀ v₁ w
  have cover₁ := lift_cover m v₁ v₀ w h r c k₁ k₀ (k₁ ≫ s)
    hv₁ hv₀ hw hc₁ hc₀ hl₁ hb₁ heq.flip
  apply IntervalObstruction.isComplemented_of_lift_cover (Subobject.mk m)
    k₀ k₁ v₀ v₁ s _ disjoint cover₀ cover₁
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, Category.assoc, heq.w]

end Interval
end Positive.IntervalCover
