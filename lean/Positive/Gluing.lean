import Positive.OpenPart
import ToposPort.ClosedEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Gluing pullback preservation from the open and closed parts

The open restriction and its complementary closed reflector jointly detect
pullbacks. Product- and pushout-preserving functors commute with the explicit
closed reflector. These are the categorical gluing steps in the positive
cohesion argument.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace Positive.Gluing

variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]

/-- Two limit-preserving functors that jointly detect isomorphisms detect pullbacks. -/
theorem isPullback_of_jointly_conservative [HasPullbacks C]
    (F : C ⥤ D) (G : C ⥤ E)
    (detect : ∀ {X Y : C} (f : X ⟶ Y), IsIso (F.map f) → IsIso (G.map f) → IsIso f)
    {W X Y Z : C} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [PreservesLimit (cospan f g) F] [PreservesLimit (cospan f g) G]
    (w : p ≫ f = q ≫ g)
    (hF : IsPullback (F.map p) (F.map q) (F.map f) (F.map g))
    (hG : IsPullback (G.map p) (G.map q) (G.map f) (G.map g)) :
    IsPullback p q f g := by
  let k := pullback.lift p q w
  have isoF : IsIso (F.map k) := by
    have h := (IsPullback.of_hasPullback f g).map F
    have hk : F.map k = (hF.isoIsPullback _ _ h).hom := by
      apply h.hom_ext <;> simp [k, ← F.map_comp]
    rw [hk]
    infer_instance
  have isoG : IsIso (G.map k) := by
    have h := (IsPullback.of_hasPullback f g).map G
    have hk : G.map k = (hG.isoIsPullback _ _ h).hom := by
      apply h.hom_ext <;> simp [k, ← G.map_comp]
    rw [hk]
    infer_instance
  have := detect k isoF isoG
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso k) (by simp [k]) (by simp [k])

section Products
variable [HasBinaryProducts C]

/-- Multiplication by a fixed object preserves every pullback. -/
theorem product_isPullback (P : C)
    {W X Y Z : C} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback p q f g) :
    IsPullback (prod.map (𝟙 P) p) (prod.map (𝟙 P) q)
      (prod.map (𝟙 P) f) (prod.map (𝟙 P) g) := by
  refine IsPullback.mk' (by ext <;> simp [h.w]) ?_ ?_
  · intro T a b ha hb
    apply prod.hom_ext
    · simpa using congrArg (fun k => k ≫ prod.fst) ha
    · apply h.hom_ext
      · simpa [Category.assoc] using congrArg (fun k => k ≫ prod.snd) ha
      · simpa [Category.assoc] using congrArg (fun k => k ≫ prod.snd) hb
  · intro T a b w
    have ws : (a ≫ prod.snd) ≫ f = (b ≫ prod.snd) ≫ g := by
      simpa [Category.assoc] using congrArg (fun k => k ≫ prod.snd) w
    have wf : a ≫ prod.fst = b ≫ prod.fst := by
      simpa using congrArg (fun k => k ≫ prod.fst) w
    refine ⟨prod.lift (a ≫ prod.fst) (h.lift (a ≫ prod.snd) (b ≫ prod.snd) ws), ?_, ?_⟩
    · ext <;> simp
    · ext <;> simp [wf]

/-- The precise preservation instance needed by the detection theorem. -/
theorem product_preservesPullback (P : C) {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [HasPullback f g] : PreservesLimit (cospan f g) (prod.functor.obj P) := by
  apply preservesLimit_of_preserves_limit_cone (IsPullback.of_hasPullback f g).isLimit
  exact (isLimitMapConePullbackConeEquiv (prod.functor.obj P) (pullback.condition (f := f) (g := g))).symm
    (product_isPullback P (IsPullback.of_hasPullback f g)).isLimit

variable [HasBinaryProducts D]

/-- The natural product comparison for a product-preserving functor. -/
def productFunctorIso (F : C ⥤ D) [PreservesFiniteProducts F] (P : C) :
    prod.functor.obj P ⋙ F ≅ F ⋙ prod.functor.obj (F.obj P) :=
  NatIso.ofComponents (fun A => PreservesLimitPair.iso F P A) (by
    intro A B f
    change F.map (prod.map (𝟙 P) f) ≫ prodComparison F P B =
      prodComparison F P A ≫ prod.map (𝟙 (F.obj P)) (F.map f)
    simpa using prodComparison_natural F (𝟙 P) f)

/-- Product restriction is independent of an isomorphic choice of its support. -/
def productChangeIso {P Q : C} (e : P ≅ Q) :
    prod.functor.obj P ≅ prod.functor.obj Q :=
  NatIso.ofComponents (fun A => asIso (prod.map e.hom (𝟙 A))) (by
    intro A B f
    apply prod.hom_ext <;> simp)

/-- Product commutation with a specified isomorphism of support objects. -/
def productFunctorIsoAlong (F : C ⥤ D) [PreservesFiniteProducts F]
    (P : C) (Q : D) (e : F.obj P ≅ Q) :
    prod.functor.obj P ⋙ F ≅ F ⋙ prod.functor.obj Q :=
  productFunctorIso F P ≪≫ Functor.isoWhiskerLeft F (productChangeIso e)

end Products

section Detection
variable [HasFiniteLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasPushouts C] [Adhesive C]

/-- Open and closed restriction jointly detect pullback squares. -/
theorem isPullback_of_open_closed (P : C) (hP : IsSubterminal P)
    {W X Y Z : C} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g)
    (hOpen : IsPullback (prod.map (𝟙 P) p) (prod.map (𝟙 P) q)
      (prod.map (𝟙 P) f) (prod.map (𝟙 P) g))
    (hClosed : IsPullback ((ToposPort.ClosedSubtopos.functor P).map p)
      ((ToposPort.ClosedSubtopos.functor P).map q)
      ((ToposPort.ClosedSubtopos.functor P).map f)
      ((ToposPort.ClosedSubtopos.functor P).map g)) : IsPullback p q f g := by
  have := product_preservesPullback P f g
  have := ToposPort.ClosedSubtopos.functor_preservesFiniteLimits P hP
  apply isPullback_of_jointly_conservative (prod.functor.obj P)
    (ToposPort.ClosedSubtopos.functor P) ?_ w hOpen hClosed
  intro A B k hk hl
  have := hk
  have := hl
  exact ToposPort.ClosedSubtopos.jointly_conservative P hP k

end Detection

section ClosedCommutation
variable [HasBinaryProducts C] [HasBinaryProducts D] [HasPushouts C] [HasPushouts D]
variable (F : C ⥤ D) [PreservesFiniteProducts F]
  [PreservesColimitsOfShape WalkingSpan F] (P : C)

open ToposPort.ClosedSubtopos

omit [HasBinaryProducts D] [HasPushouts D] in
/-- The image of the defining closed-reflection square is again its defining pushout. -/
theorem mapped_closed_isPushout (A : C) :
    IsPushout (prod.snd : F.obj P ⨯ F.obj A ⟶ F.obj A) prod.fst
      (F.map (unit P A)) (F.map (base P A)) := by
  exact ((IsPushout.of_hasPushout (prod.snd : P ⨯ A ⟶ A) prod.fst).map F).of_iso
    (PreservesLimitPair.iso F P A) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- Product- and pushout-preserving functors commute with closed reflection. -/
def closedFunctorIso : functor P ⋙ F ≅ F ⋙ functor (F.obj P) :=
  NatIso.ofComponents (fun A => (mapped_closed_isPushout F P A).isoIsPushout _ _
    (IsPushout.of_hasPushout prod.snd prod.fst)) (by
      intro A B f
      apply (mapped_closed_isPushout F P A).hom_ext
      · simp only [Functor.comp_map, ← Category.assoc, ← F.map_comp]
        rw [unit_map]
        simp [Functor.map_comp, Category.assoc]
      · simp only [Functor.comp_map, ← Category.assoc, ← F.map_comp]
        rw [base_map]
        simp)

end ClosedCommutation

section ClosedChange
variable [HasBinaryProducts C] [HasPushouts C]
open ToposPort.ClosedSubtopos

/-- Closed reflection is independent of an isomorphic choice of support. -/
def closedChangeIso {P Q : C} (e : P ≅ Q) : functor P ≅ functor Q :=
  NatIso.ofComponents (fun A => asIso
    (pushout.map (prod.snd : P ⨯ A ⟶ A) prod.fst
      (prod.snd : Q ⨯ A ⟶ A) prod.fst
      (𝟙 A) e.hom (prod.map e.hom (𝟙 A)) (by simp) (by simp))) (by
        intro A B f
        apply pushout.hom_ext <;> simp [functor, pushout.map, Category.assoc])

variable [HasBinaryProducts D] [HasPushouts D]

/-- Closed-reflection commutation with a specified image of the support. -/
def closedFunctorIsoAlong (F : C ⥤ D) [PreservesFiniteProducts F]
    [PreservesColimitsOfShape WalkingSpan F]
    (P : C) (Q : D) (e : F.obj P ≅ Q) : functor P ⋙ F ≅ F ⋙ functor Q :=
  closedFunctorIso F P ≪≫ Functor.isoWhiskerLeft F (closedChangeIso e)

end ClosedChange

end Positive.Gluing

namespace Positive.Gluing

universe vC vD vC' vD' uC uD uC' uD'
variable {C : Type uC} {D : Type uD} {C' : Type uC'} {D' : Type uD'}
  [Category.{vC} C] [Category.{vD} D] [Category.{vC'} C'] [Category.{vD'} D']

/-- A pullback-preserving restriction transfers indexed pullback preservation to the restricted image. -/
theorem preservesPullbacksAlong_restriction
    (L : C ⥤ D) (R : D ⥤ C) (J : C ⥤ C') (K : D ⥤ D')
    (L' : C' ⥤ D') (R' : D' ⥤ C')
    [PreservesLimitsOfShape WalkingCospan J]
    (eL : J ⋙ L' ≅ L ⋙ K) (eR : R ⋙ J ≅ K ⋙ R')
    (h : Cohesion.PreservesPullbacksAlong L' R') :
    Cohesion.PreservesPullbacksAlong (L ⋙ K) R := by
  have h' : Cohesion.PreservesPullbacksAlong L' (R ⋙ J) :=
    Cohesion.PreservesPullbacksAlong.of_right_iso (h.precomp K) eR.symm
  intro A B f W X a b g sq
  exact Cohesion.isPullback_map_of_natIso eL
    (h' f (J.map a) (J.map b) (J.map g) (sq.map J))

/-- Postcomposition with a pullback-preserving functor preserves the indexed property. -/
theorem preservesPullbacksAlong_postcompose
    (L : C ⥤ D) (R : D' ⥤ C) (K : D ⥤ C')
    [PreservesLimitsOfShape WalkingCospan K]
    (h : Cohesion.PreservesPullbacksAlong L R) :
    Cohesion.PreservesPullbacksAlong (L ⋙ K) R := by
  intro A B f W X a b g sq
  exact (h f a b g sq).map K

end Positive.Gluing

namespace Positive.PrecohesiveMorphism

universe v uE uS
variable {E : Type uE} {S : Type uS} [Category.{v} E] [Category.{v} S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasFiniteLimits S] [HasSubobjectClassifier S]
  (p : Cohesion.PrecohesiveMorphism E S)

local instance : p.discrete.Full := p.discreteFullyFaithful.full
local instance : p.discrete.Faithful := p.discreteFullyFaithful.faithful
local instance : PreservesFiniteProducts p.pieces := p.piecesPreservesFiniteProducts

/-- Every image pullback is a pullback after open restriction to the canonical support. -/
theorem open_map_pullback (h : MonicContinuity p)
    {W X Y Z : E} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) :
    IsPullback (prod.map (𝟙 (openSupportObject p)) (p.pieces.map a))
      (prod.map (𝟙 (openSupportObject p)) (p.pieces.map b))
      (prod.map (𝟙 (openSupportObject p)) (p.pieces.map f))
      (prod.map (𝟙 (openSupportObject p)) (p.pieces.map g)) := by
  let P := openSupportObject p
  have hs := map_pullback_over_openSupport p h
    (prod.fst : p.discrete.obj P ⨯ Z ⟶ p.discrete.obj P)
    (Gluing.product_isPullback (p.discrete.obj P) sq)
  exact Cohesion.isPullback_map_of_natIso
    (Gluing.productFunctorIsoAlong p.pieces (p.discrete.obj P) P
      (asIso (p.adjunctions.adj₁.counit.app P))) hs

section ClosedCommutation
variable [HasPushouts E] [HasPushouts S]
local instance : p.pieces.IsLeftAdjoint := p.adjunctions.adj₁.isLeftAdjoint
local instance : p.discrete.IsLeftAdjoint := p.adjunctions.adj₂.isLeftAdjoint
local instance : PreservesFiniteLimits p.discrete := p.discretePreservesFiniteLimits

/-- Pieces commute with the complementary closed reflections on the two toposes. -/
def pieces_closedFunctorIso (P : S) :
    ToposPort.ClosedSubtopos.functor (p.discrete.obj P) ⋙ p.pieces ≅
      p.pieces ⋙ ToposPort.ClosedSubtopos.functor P :=
  Gluing.closedFunctorIsoAlong p.pieces (p.discrete.obj P) P
    (asIso (p.adjunctions.adj₁.counit.app P))

/-- The discrete embedding commutes with closed reflection. -/
def discrete_closedFunctorIso (P : S) :
    ToposPort.ClosedSubtopos.functor P ⋙ p.discrete ≅
      p.discrete ⋙ ToposPort.ClosedSubtopos.functor (p.discrete.obj P) :=
  Gluing.closedFunctorIso p.discrete P

end ClosedCommutation

variable [HasPushouts S] [Adhesive S]

/-- Local connectedness follows from the closed component; monic Continuity supplies the open one. -/
theorem locallyConnected_of_closed_component (h : MonicContinuity p)
    (hClosed : Cohesion.PreservesPullbacksAlong
      (p.pieces ⋙ ToposPort.ClosedSubtopos.functor (openSupportObject p)) p.discrete) :
    p.LocallyConnected := by
  intro A B f W X a b g sq
  apply Gluing.isPullback_of_open_closed (openSupportObject p) ?_
    (by simpa only [← Functor.map_comp] using congrArg p.pieces.map sq.w)
    (open_map_pullback p h sq) (hClosed f a b g sq)
  exact PrincipalFilter.openSupport_isSubterminal (eta p)

end Positive.PrecohesiveMorphism
