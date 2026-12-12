import Positive.NaturalInterval
import Positive.IntervalImages
import Positive.CodiscreteInterval
import Positive.ElementaryLocalSections
import Positive.LocalIntervalCover
import ToposPort.ComplementDescent

/-! # The interval argument for actual pre-cohesive morphisms -/

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.HasSubobjectClassifier

universe v u₁ u₂
namespace Positive.PrecohesiveMorphism
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  (p : Cohesion.PrecohesiveMorphism E S)
local instance intervalCohesionInst1 : p.discrete.Full := p.discreteFullyFaithful.full
local instance intervalCohesionInst2 : p.discrete.Faithful := p.discreteFullyFaithful.faithful
local instance intervalCohesionInst3 : p.points.IsRightAdjoint := p.adjunctions.adj₂.isRightAdjoint
local instance intervalCohesionInst4 : p.points.IsLeftAdjoint := p.adjunctions.adj₃.isLeftAdjoint
local instance intervalCohesionInst5 : p.pieces.IsLeftAdjoint := p.adjunctions.adj₁.isLeftAdjoint
local instance intervalCohesionInst6 : PreservesFiniteLimits p.discrete := p.discretePreservesFiniteLimits

/-- Points and pieces agree canonically on every discrete object. -/
instance theta_discrete_isIso (A : S) : IsIso ((theta p).app (p.discrete.obj A)) := by
  have h : (theta p).app (p.discrete.obj A) =
      inv (p.adjunctions.adj₂.unit.app A) ≫ inv (p.adjunctions.adj₁.counit.app A) := by
    rw [← unit_theta p A, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

variable [HasFiniteLimits S] [HasSubobjectClassifier S]
local instance intervalCohesionInst7 : HasFiniteColimits S := ToposPort.elementaryTopos_hasFiniteColimits
local instance intervalCohesionInst8 : Regular S := ToposPort.elementaryTopos_regular
local instance intervalCohesionInst9 : FinitaryExtensive S := ToposPort.elementaryTopos_finitaryExtensive

/-- The canonical `A ≅ ΓΔA` identifications transport complemented subobjects
back to the base, using actual inverse image along an isomorphism. -/
theorem complemented_of_points_discrete {Q B : S} (m : Q ⟶ B) [Mono m]
    (h : IsComplemented (Subobject.mk (p.points.map (p.discrete.map m)))) :
    IsComplemented (Subobject.mk m) := by
  have hs : IsPullback (p.points.map (p.discrete.map m))
      (inv (p.adjunctions.adj₂.unit.app Q)) (inv (p.adjunctions.adj₂.unit.app B)) m := by
    apply IsPullback.of_vert_isIso
    constructor
    apply (cancel_epi (p.adjunctions.adj₂.unit.app Q)).mp
    rw [← Category.assoc]
    rw [show p.adjunctions.adj₂.unit.app Q ≫ p.points.map (p.discrete.map m) =
      m ≫ p.adjunctions.adj₂.unit.app B from
      (p.adjunctions.adj₂.unit.naturality m).symm]
    simp
  apply ToposPort.isComplemented_of_pullback_epi
    (inv (p.adjunctions.adj₂.unit.app B)) (Subobject.mk m)
  rw [Subobject.pullback_obj_mk hs.flip]
  exact h

variable [HasFiniteLimits E] [HasSubobjectClassifier E]
local instance intervalCohesionInst10 : HasFiniteColimits E := ToposPort.elementaryTopos_hasFiniteColimits

/-- If the codiscrete classifier has terminal pieces, epic Continuity forces
 every subobject of the base to be complemented. -/
theorem isComplemented_of_terminal_codiscrete_classifier
    (hc : EpicContinuity p)
    (hΩ : IsTerminal (p.pieces.obj (p.codiscrete.obj (Ω S))))
    {Q B : S} (m : Q ⟶ B) [Mono m] : IsComplemented (Subobject.mk m) := by
  let d := p.discrete.map m
  let e₀ := CodiscreteInterval.endpoint₀ p Q
  let e₁ := CodiscreteInterval.endpoint₁ p Q
  let r := CodiscreteInterval.projection p Q
  have h₀ : e₀ ≫ r = 𝟙 _ := CodiscreteInterval.endpoint₀_projection p Q
  have h₁ : e₁ ≫ r = 𝟙 _ := CodiscreteInterval.endpoint₁_projection p Q
  let F := p.pieces
  let G := p.points
  let α := theta p
  let : IsIso (F.map r) := CodiscreteInterval.pieces_projection_isIso p Q hΩ
  let : Mono (G.map (coprod.desc e₀ e₁)) := CodiscreteInterval.points_endpoints_mono p Q
  let : Epi (coprod.desc
      (coprod.desc (G.map (IntervalConstruction.vertex₀ d e₀ e₁))
        (G.map (IntervalConstruction.vertex₁ d e₀ e₁)))
      (G.map (IntervalConstruction.middle d e₀ e₁))) :=
    IntervalConstruction.map_cover_epi d e₀ e₁ G
  apply complemented_of_points_discrete p m
  exact IntervalCover.isComplemented_of_local_section
    (G.map d)
    (G.map (IntervalConstruction.vertex₀ d e₀ e₁))
    (G.map (IntervalConstruction.vertex₁ d e₀ e₁))
    (G.map (IntervalConstruction.middle d e₀ e₁))
    (G.map (IntervalConstruction.projection d e₀ e₁ r h₀ h₁)) (G.map r)
    (α.app (IntervalConstruction.obj d e₀ e₁))
    (NaturalInterval.k₀ d e₀ e₁ F G α) (NaturalInterval.k₁ d e₀ e₁ F G α)
    (NaturalInterval.baseMap d e₀ e₁ r h₀ h₁ F G α)
    (by simp only [← G.map_comp, IntervalConstruction.vertex₀_projection, G.map_id])
    (by simp only [← G.map_comp, IntervalConstruction.vertex₁_projection, G.map_id])
    (by simp only [← G.map_comp, IntervalConstruction.middle_projection])
    (NaturalInterval.vertex₀_comparison d e₀ e₁ F G α)
    (NaturalInterval.vertex₁_comparison d e₀ e₁ F G α)
    (NaturalInterval.comparison_baseMap d e₀ e₁ r h₀ h₁ F G α)
    (NaturalInterval.k₀_baseMap d e₀ e₁ r h₀ h₁ F G α)
    (NaturalInterval.k₁_baseMap d e₀ e₁ r h₀ h₁ F G α)
    (local_sections_of_elementaryTopos p hc _)
    (NaturalInterval.vertices_isPullback d e₀ e₁ r h₀ h₁ F G α)
    (IntervalConstruction.map_vertices_disjoint d e₀ e₁ G)

end Positive.PrecohesiveMorphism
