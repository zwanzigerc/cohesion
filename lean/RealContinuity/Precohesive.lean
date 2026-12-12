import RealContinuity.Adjoints

/-!
# The pre-cohesive morphism `E → Type`

The explicit quadruple `Π ⊣ Δ ⊣ Γ ⊣ ∇` on `E = Sh(Stage, topology; Type)`:

* `Δ` is fully faithful (evaluate at the point), hence so is `∇`
  (`Adjunction.Triple.fullyFaithfulEquiv`);
* `Δ` is a right adjoint, so it preserves all limits;
* `Π = colim ∘ (sheaves → presheaves)` preserves finite products, since
  `Stageᵒᵖ` is sifted (stages have binary products);
* the canonical `θ : Γ ⟶ Π` is the colimit coprojection at the point, and is
  surjective (restrict a representative along a point of its stage).

Local connectedness follows from the baseline's Boolean-base theorem, without any
Continuity assumption.
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite

namespace RealContinuity

namespace Stage

/-- `Δ` is fully faithful: maps of constant sheaves are determined at the point. -/
def discFullyFaithful : disc.FullyFaithful where
  preimage {K K'} α := α.hom.app (op point)
  map_preimage {K K'} α := by
    apply ObjectProperty.hom_ext
    ext U : 2
    change α.hom.app (op point) = α.hom.app U
    exact (α.hom.naturality (toPoint U.unop).op).symm
  preimage_map _ := rfl

/-- `∇` is fully faithful. -/
def codiscFullyFaithful : codisc.FullyFaithful :=
  quadruple.rightTriple.fullyFaithfulEquiv discFullyFaithful

instance : PreservesFiniteLimits disc := by
  have := adjPiecesDisc.rightAdjoint_preservesLimits
  infer_instance

instance : PreservesFiniteProducts pieces := by
  unfold pieces
  infer_instance

/-- The canonical `θ : Γ ⟶ Π` is the colimit coprojection at the point. -/
theorem theta_app (X : Sh) :
    letI : disc.Full := discFullyFaithful.full
    letI : disc.Faithful := discFullyFaithful.faithful
    quadruple.leftTriple.rightToLeft.app X = colimit.ι X.obj (op point) := by
  let _ : disc.Full := discFullyFaithful.full
  let _ : disc.Faithful := discFullyFaithful.faithful
  have h := quadruple.leftTriple.map_rightToLeft_app X
  have h' := congrArg (fun m => m.hom.app (op point)) h
  change quadruple.leftTriple.rightToLeft.app X =
    X.obj.map (toPoint point).op ≫ colimit.ι X.obj (op point) at h'
  rw [h', toPoint_point, op_id, X.obj.map_id, Category.id_comp]

/-- **Nullstellensatz**: `θ` is surjective. -/
theorem theta_surjective (X : Sh) :
    Function.Surjective (colimit.ι X.obj (op point)) := by
  intro c
  obtain ⟨U, s, rfl⟩ := Types.jointly_surjective' c
  obtain ⟨u⟩ := (inferInstance : Nonempty U.unop.X)
  refine ⟨X.obj.map (pointAt u).op s, ?_⟩
  exact ConcreteCategory.congr_hom (colimit.w X.obj (pointAt u).op) s

/-- **The pre-cohesive morphism** of the countermodel. -/
def precohesive : Cohesion.PrecohesiveMorphism Sh Type where
  pieces := pieces
  discrete := disc
  points := points
  codiscrete := codisc
  adjunctions := quadruple
  discreteFullyFaithful := discFullyFaithful
  codiscreteFullyFaithful := codiscFullyFaithful
  discretePreservesFiniteLimits := inferInstance
  piecesPreservesFiniteProducts := inferInstance
  nullstellensatz X := by
    let _ : disc.Full := discFullyFaithful.full
    let _ : disc.Faithful := discFullyFaithful.faithful
    rw [theta_app]
    exact (epi_iff_surjective _).mpr (theta_surjective X)

end Stage

end RealContinuity
