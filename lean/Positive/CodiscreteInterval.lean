import Positive.Codiscrete
import ToposPort.Extensive
import ToposPort.UniversalCoproducts
import ToposPort.ComplementDescent

/-! # The codiscrete classifier interval

The endpoints are obtained by transposing false and true through `Γ ⊣ ∇`.
Their points form disjoint, monic endpoints; connectedness of `Π∇Ω` makes
pieces collapse every interval fiber.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.HasSubobjectClassifier
open ToposPort.ClassifierLogic

universe v u₁ u₂

namespace Positive.CodiscreteInterval

section Graphs

variable {C : Type u₁} [Category.{v} C] [HasFiniteLimits C]
  [HasInitial C] [HasSubobjectClassifier C] [CartesianMonoidalCategory C] [MonoidalClosed C]

local instance : HasStrictInitialObjects C := ToposPort.strictInitialObjects

def falseGraph (A : C) : A ⟶ Ω C ⨯ A := prod.lift (χ (initial.to A)) (𝟙 A)
def trueGraph (A : C) : A ⟶ Ω C ⨯ A := prod.lift (trueArrow A) (𝟙 A)

instance falseGraph_mono (A : C) : Mono (falseGraph A) := by
  unfold falseGraph
  infer_instance

instance trueGraph_mono (A : C) : Mono (trueGraph A) := by
  unfold trueGraph
  infer_instance

/-- False and true are disjoint in every context. -/
theorem graphs_disjoint (A : C) :
    IsPullback (initial.to A) (initial.to A) (falseGraph A) (trueGraph A) := by
  have toZero {Z : C} (f g : Z ⟶ A) (h : f ≫ falseGraph A = g ≫ trueGraph A) :
      Nonempty (Z ⟶ ⊥_ C) := by
    have heq : f = g := by
      have hh := congrArg (fun k => k ≫ prod.snd) h
      simpa [falseGraph, trueGraph] using hh
    have hh := congrArg (fun k => k ≫ prod.fst) h
    have ht : f ≫ χ (initial.to A) = trueArrow Z := by
      simpa [falseGraph, trueGraph] using hh
    exact ⟨((comp_chi_eq_true_iff (initial.to A) f).mp ht).choose⟩
  refine ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (toZero s.fst s.snd s.condition).some) ?_ ?_ ?_⟩⟩
  · intro s
    have := initialIsInitial.isIso_to (toZero s.fst s.snd s.condition).some
    apply (cancel_epi (inv (toZero s.fst s.snd s.condition).some)).mp
    apply initialIsInitial.hom_ext
  · intro s
    have := initialIsInitial.isIso_to (toZero s.fst s.snd s.condition).some
    apply (cancel_epi (inv (toZero s.fst s.snd s.condition).some)).mp
    apply initialIsInitial.hom_ext
  · intro s m hm₁ hm₂
    exact initialIsInitial.strict_hom_ext _ _

end Graphs

variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasFiniteLimits E] [HasFiniteLimits S] [HasSubobjectClassifier S]
  [HasInitial S]

variable (p : Cohesion.PrecohesiveMorphism E S)

local instance : p.codiscrete.Full := p.codiscreteFullyFaithful.full
local instance : p.codiscrete.Faithful := p.codiscreteFullyFaithful.faithful
local instance : PreservesFiniteProducts p.pieces := p.piecesPreservesFiniteProducts
local instance : p.points.IsRightAdjoint := p.adjunctions.adj₂.isRightAdjoint
local instance : p.points.IsLeftAdjoint := p.adjunctions.adj₃.isLeftAdjoint
local instance : HasStrictInitialObjects S := ToposPort.strictInitialObjects

/-- The interval over the discrete object `Q`. -/
def object (Q : S) : E := p.codiscrete.obj (Ω S) ⨯ p.discrete.obj Q

def projection (Q : S) : object p Q ⟶ p.discrete.obj Q := prod.snd

/-- The false endpoint, transposed through the actual codiscrete adjunction. -/
def endpoint₀ (Q : S) : p.discrete.obj Q ⟶ object p Q :=
  prod.lift (p.adjunctions.adj₃.homEquiv _ _ (χ (initial.to (p.points.obj (p.discrete.obj Q)))))
    (𝟙 _)

/-- The true endpoint. -/
def endpoint₁ (Q : S) : p.discrete.obj Q ⟶ object p Q :=
  prod.lift (p.adjunctions.adj₃.homEquiv _ _ (trueArrow (p.points.obj (p.discrete.obj Q))))
    (𝟙 _)

@[reassoc (attr := simp)] theorem endpoint₀_projection (Q : S) :
    endpoint₀ p Q ≫ projection p Q = 𝟙 _ := prod.lift_snd _ _

@[reassoc (attr := simp)] theorem endpoint₁_projection (Q : S) :
    endpoint₁ p Q ≫ projection p Q = 𝟙 _ := prod.lift_snd _ _

/-- The canonical identification of points of the interval. -/
def pointsIso (Q : S) : p.points.obj (object p Q) ≅ Ω S ⨯ p.points.obj (p.discrete.obj Q) :=
  asIso (prodComparison p.points _ _) ≪≫
    prod.mapIso (asIso (p.adjunctions.adj₃.counit.app (Ω S))) (Iso.refl _)

@[reassoc (attr := simp)] theorem pointsIso_fst (Q : S) :
    (pointsIso p Q).hom ≫ prod.fst =
      p.points.map (prod.fst : object p Q ⟶ p.codiscrete.obj (Ω S)) ≫
        p.adjunctions.adj₃.counit.app (Ω S) := by
  simp [pointsIso]

@[reassoc (attr := simp)] theorem pointsIso_snd (Q : S) :
    (pointsIso p Q).hom ≫ prod.snd = p.points.map (projection p Q) := by
  simp [pointsIso, projection]

@[reassoc (attr := simp)] theorem points_transpose {X : E} (f : p.points.obj X ⟶ Ω S) :
    p.points.map (p.adjunctions.adj₃.homEquiv X (Ω S) f) ≫
      p.adjunctions.adj₃.counit.app (Ω S) = f :=
  (p.adjunctions.adj₃.homEquiv X (Ω S)).symm_apply_apply f

@[reassoc] theorem points_endpoint₀ (Q : S) :
    p.points.map (endpoint₀ p Q) ≫ (pointsIso p Q).hom =
      falseGraph (p.points.obj (p.discrete.obj Q)) := by
  apply prod.hom_ext
  · rw [Category.assoc, pointsIso_fst, ← Category.assoc, ← p.points.map_comp]
    simp [endpoint₀, falseGraph]
  · rw [Category.assoc, pointsIso_snd, ← p.points.map_comp]
    simp [falseGraph]

@[reassoc] theorem points_endpoint₁ (Q : S) :
    p.points.map (endpoint₁ p Q) ≫ (pointsIso p Q).hom =
      trueGraph (p.points.obj (p.discrete.obj Q)) := by
  apply prod.hom_ext
  · rw [Category.assoc, pointsIso_fst, ← Category.assoc, ← p.points.map_comp]
    simp [endpoint₁, trueGraph]
  · rw [Category.assoc, pointsIso_snd, ← p.points.map_comp]
    simp [trueGraph]

/-- The points of the two endpoints form a monomorphism, as required to keep
vertices disjoint after attaching intervals. -/
theorem points_endpoints_mono [HasBinaryCoproducts E] [FinitaryExtensive S] (Q : S) :
    Mono (p.points.map (coprod.desc (endpoint₀ p Q) (endpoint₁ p Q))) := by
  let R := p.points.obj (p.discrete.obj Q)
  have : Mono (coprod.desc (falseGraph R) (trueGraph R)) :=
    ToposPort.mono_coprod_desc_of_isPullback_initial _ _ (graphs_disjoint R)
  have hn : coprod.desc (p.points.map (endpoint₀ p Q)) (p.points.map (endpoint₁ p Q)) ≫
      (pointsIso p Q).hom = coprod.desc (falseGraph R) (trueGraph R) := by
    apply coprod.hom_ext
    · simp only [coprod.inl_desc_assoc, coprod.inl_desc, points_endpoint₀, R]
    · simp only [coprod.inr_desc_assoc, coprod.inr_desc, points_endpoint₁, R]
  have : Mono (coprod.desc (p.points.map (endpoint₀ p Q))
      (p.points.map (endpoint₁ p Q))) := mono_of_mono_fac hn
  have he : p.points.map (coprod.desc (endpoint₀ p Q) (endpoint₁ p Q)) =
      inv (coprodComparison p.points (p.discrete.obj Q) (p.discrete.obj Q)) ≫
        coprod.desc (p.points.map (endpoint₀ p Q)) (p.points.map (endpoint₁ p Q)) := by
    apply (cancel_epi (coprodComparison p.points (p.discrete.obj Q) (p.discrete.obj Q))).mp
    simp only [IsIso.hom_inv_id_assoc]
    apply coprod.hom_ext <;> simp [← p.points.map_comp]
  rw [he]
  infer_instance

/-- Connected codiscreteness of Ω makes pieces collapse every interval fiber. -/
theorem pieces_projection_isIso (Q : S)
    (hΩ : IsTerminal (p.pieces.obj (p.codiscrete.obj (Ω S)))) :
    IsIso (p.pieces.map (projection p Q)) := by
  have : IsIso (prod.snd : p.pieces.obj (p.codiscrete.obj (Ω S)) ⨯
      p.pieces.obj (p.discrete.obj Q) ⟶ p.pieces.obj (p.discrete.obj Q)) :=
    (BinaryFan.isLimit_iff_isIso_snd hΩ (BinaryFan.mk prod.fst prod.snd)).mp
      ⟨prodIsProd _ _⟩
  rw [show p.pieces.map (projection p Q) =
      prodComparison p.pieces (p.codiscrete.obj (Ω S)) (p.discrete.obj Q) ≫ prod.snd from
    (prodComparison_snd _ _ _).symm]
  infer_instance

end Positive.CodiscreteInterval
