import RealContinuity.Tower
import RealContinuity.RNullChar

/-!
# The ordinary real-cohesion countermodel to countable-power Continuity

All ingredients are constructed, none assumed:

* the small site `(Stage, topology)` of controlled stages and point-surjective families
  of `H`-arrows (`Stage`, `Coverage`), and `E = Sh(Stage, topology; Type)`;
* the pre-cohesive morphism `precohesive : E → Type` with its explicit quadruple
  `Π ⊣ Δ ⊣ Γ ⊣ ∇` (`Adjoints`, `Precohesive`);
* the internal object of two-sided Dedekind cuts `R_D` over `Δℚ`, built with the
  `ToposPort` connectives, and `R_D ≅ yℝ` (`DedekindCuts`, `SheafLogic`, `ModelCuts`,
  `RealObject`);
* the classification of `R_D`-null sheaves (`RNull`, `StageTriv`, `StageInduction`,
  `RNullChar`);
* the tower of stages of unbounded depth, the separating map `∏ₙ yBₙ ⟶ Δ D_*`, and the
  wedge `A` (`Tower`, `SheafSeparator`, `ConnectedPower`).

`A` is connected (`Π A` is terminal), and the canonical comparison
`κ : Π(A^(Δℕ)) → (Π A)^ℕ` of the cohesion package identifies two explicit different
elements, so it is not monic. Monic Continuity and Continuity fail, while the morphism
is locally connected by the baseline's Boolean-base theorem.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace RealContinuity

open Stage

set_option synthInstance.maxHeartbeats 400000 in
/-- Sheaves have all small colimits (cached to keep instance search fast). -/
instance shHasColimits : HasColimits Sh := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
/-- Sheaves have all small limits (cached to keep instance search fast). -/
instance shHasLimits : HasLimits Sh := inferInstance

/-! ### The concrete objects -/

/-- The tower of stages. -/
abbrev towerB : ℕ → Stage := fun n => (tower n).S

/-- The pointed representables `(y Bₙ, bₙ)`. -/
abbrev towerPts : ∀ n, 𝟙_ Sh ⟶ ysh.obj (towerB n) := wedgePts towerB bPt

/-- **The connected object `A`**: the wedge of the pointed representables `(y Bₙ, bₙ)`. -/
abbrev A : Sh := wedge (fun n => ysh.obj (towerB n)) towerPts

/-- The countable power `A^(Δℕ)`. -/
abbrev Apow : Sh := (ihom (precohesive.discrete.obj ℕ)).obj A

/-- The element of `Π(A^(Δℕ))` given by the global tuple `b`. -/
def eltB : precohesive.pieces.obj Apow :=
  precohesive.pieces.map (productToPower (fun n => ysh.obj (towerB n)) towerPts precohesive)
    (piecesElt towerB bPt)

/-- The element of `Π(A^(Δℕ))` given by the global tuple `t`. -/
def eltT : precohesive.pieces.obj Apow :=
  precohesive.pieces.map (productToPower (fun n => ysh.obj (towerB n)) towerPts precohesive)
    (piecesElt towerB tPt)

/-! ### The connected object -/

/-- `Π A` is a singleton. -/
@[instance_reducible]
def piecesAUnique : Unique (precohesive.pieces.obj A) :=
  have := subsingleton_pieces_wedge (fun n => ysh.obj (towerB n)) towerPts precohesive
    (fun n => pieces_ysh_subsingleton (towerB n))
  have hne := nonempty_pieces_wedge (fun n => ysh.obj (towerB n)) towerPts precohesive
  { default := Classical.choice hne
    uniq := fun _ => Subsingleton.elim _ _ }

/-- **`Π A` is terminal.** -/
def piecesA_isTerminal : IsTerminal (precohesive.pieces.obj A) :=
  (Types.isTerminalEquivUnique _).symm piecesAUnique

/-- **The two explicit elements of `Π(A^(Δℕ))` are different.** -/
theorem eltB_ne_eltT : eltB ≠ eltT := by
  intro h
  apply piecesElt_ne towerB bPt tPt tower_unboundedDepth
  have hji : ∀ e, precohesive.pieces.map
      (powerToProduct (fun n => ysh.obj (towerB n)) towerPts precohesive)
      (precohesive.pieces.map
        (productToPower (fun n => ysh.obj (towerB n)) towerPts precohesive) e) = e := by
    intro e
    rw [← types_comp_apply (precohesive.pieces.map _) (precohesive.pieces.map _),
      ← Functor.map_comp, productToPower_powerToProduct, CategoryTheory.Functor.map_id]
    rfl
  rw [← hji (piecesElt towerB bPt), ← hji (piecesElt towerB tPt)]
  exact congrArg _ h

/-- **`κ : Π(A^(Δℕ)) → (Π A)^ℕ` is not monic.** -/
theorem kappa_not_mono : ¬ Mono (precohesive.continuityComparison A ℕ) :=
  not_mono_of_tower towerB bPt tPt tower_unboundedDepth

/-- Both elements have the same image under `κ`, as the target is a singleton. -/
theorem kappa_eltB_eq_eltT :
    precohesive.continuityComparison A ℕ eltB = precohesive.continuityComparison A ℕ eltT := by
  have := subsingleton_pieces_wedge (fun n => ysh.obj (towerB n)) towerPts precohesive
    (fun n => pieces_ysh_subsingleton (towerB n))
  have := subsingleton_ihom_types ℕ (precohesive.pieces.obj A)
  exact Subsingleton.elim _ _

theorem not_monicContinuity : ¬ precohesive.MonicContinuity :=
  fun h => kappa_not_mono (h _ _)

theorem not_continuity : ¬ precohesive.Continuity :=
  fun h => not_monicContinuity h.monic

/-- Local connectedness, from the baseline's Boolean-base theorem (no Continuity). -/
theorem precohesive_locallyConnected : precohesive.LocallyConnected :=
  locallyConnected_over_types precohesive

/-! ### The real object and real-null sheaves -/

/-- **The real object.** The internal object of two-sided Dedekind cuts over `Δℚ` is
isomorphic to the representable `yℝ`. -/
theorem realObject_iso :
    Nonempty (Subobject.underlying.obj (Cuts.cutObject (Q := Qs) ltQ) ≅ ysh.obj real) :=
  ⟨rdIso⟩

/-- **Real-null sheaves.** For every sheaf `F`, the constant-path map `F ⟶ F^(R_D)` is
invertible iff `F` is constant. -/
theorem realNull_iff_constant (F : Sh) :
    IsIso (constPath (Subobject.underlying.obj (Cuts.cutObject (Q := Qs) ltQ)) F) ↔
      ∃ K : Type, Nonempty (F ≅ disc.obj K) :=
  rdNull_iff_constant F

/-! ### Non-vacuity

The classification of `R_D`-null sheaves has both kinds of instances, and the topology is
not degenerate. -/

/-- `yℝ` is not isomorphic to a constant sheaf: the identity of `ℝ` would be constant. -/
theorem yreal_not_constant : ¬ ∃ K : Type, Nonempty (ysh.obj real ≅ disc.obj K) := by
  rintro ⟨K, ⟨e⟩⟩
  let k : K := e.hom.hom.app (Opposite.op real) (𝟙 real)
  have hnat := NatTrans.naturality_apply e.inv.hom (toPoint real).op k
  have hid : e.inv.hom.app (Opposite.op real) k = 𝟙 real := by
    change (e.hom ≫ e.inv).hom.app (Opposite.op real) (𝟙 real) = 𝟙 real
    rw [e.hom_inv_id]; rfl
  have hconst : (𝟙 real : real ⟶ real) =
      toPoint real ≫ secHom (e.inv.hom.app (Opposite.op point) k) := by
    rw [← hid]
    exact hnat
  have h0 := congrArg (fun m : real ⟶ real => realHomeo (m (realHomeo.symm 0))) hconst
  have h1 := congrArg (fun m : real ⟶ real => realHomeo (m (realHomeo.symm 1))) hconst
  simp only [Stage.id_apply, Stage.comp_apply, Homeomorph.apply_symm_apply] at h0 h1
  have hp : (toPoint real) (realHomeo.symm 0) = (toPoint real) (realHomeo.symm 1) :=
    Subsingleton.elim _ _
  rw [hp, ← h1] at h0
  exact zero_ne_one h0

/-- `yℝ` is not `R_D`-null. -/
theorem yreal_not_rdNull : ¬ IsIso (constPath RD (ysh.obj real)) :=
  fun h => yreal_not_constant ((rdNull_iff_constant _).mp h)

/-- `Δℕ` is `R_D`-null. -/
theorem discNat_rdNull : IsIso (constPath RD (disc.obj ℕ)) :=
  (rdNull_iff_constant _).mpr ⟨ℕ, ⟨Iso.refl _⟩⟩

/-- The empty sieve does not cover `ℝ`. -/
theorem bot_not_cover : (⊥ : Sieve real) ∉ topology real := by
  intro h
  obtain ⟨V, f, hf, -, -⟩ := (mem_topology.mp h) (realHomeo.symm 0)
  exact hf

/-! ### The main theorem -/

/-- **The ordinary (1,1) real-cohesion countermodel.** For the concrete site of stages,
`E = Sh(Stage, topology; Type)` and the concrete pre-cohesive morphism `E → Type`:

* `Π ⊣ Δ ⊣ Γ ⊣ ∇`, with `Δ` and `∇` fully faithful, `Δ` left exact, `Π` preserving finite
  products, and the canonical `θ : Γ ⟶ Π` epic;
* the internal Dedekind-real object `R_D` (the cut object over `Δℚ`) is isomorphic to `yℝ`;
* a sheaf is `R_D`-null (constant paths `F ⟶ F^(R_D)` invertible) iff it is constant;
* the wedge `A` has `Π A` terminal, `Π(A^(Δℕ))` has the two different elements
  `eltB ≠ eltT`, and the canonical comparison `κ : Π(A^(Δℕ)) → (Π A)^ℕ` is not monic;
* monic Continuity and Continuity fail, while the morphism is locally connected. -/
theorem main :
    Nonempty (Adjunction.Quadruple pieces disc points codisc) ∧
    Nonempty disc.FullyFaithful ∧ Nonempty codisc.FullyFaithful ∧
    PreservesFiniteLimits disc ∧ PreservesFiniteProducts pieces ∧
    (∀ X : Sh, Epi (precohesive.theta.app X)) ∧
    Nonempty (Subobject.underlying.obj (Cuts.cutObject (Q := Qs) ltQ) ≅ ysh.obj real) ∧
    (∀ F : Sh, IsIso (constPath (Subobject.underlying.obj (Cuts.cutObject (Q := Qs) ltQ)) F) ↔
      ∃ K : Type, Nonempty (F ≅ disc.obj K)) ∧
    Nonempty (IsTerminal (precohesive.pieces.obj A)) ∧
    eltB ≠ eltT ∧
    precohesive.continuityComparison A ℕ eltB = precohesive.continuityComparison A ℕ eltT ∧
    ¬ Mono (precohesive.continuityComparison A ℕ) ∧
    ¬ precohesive.MonicContinuity ∧ ¬ precohesive.Continuity ∧
    precohesive.LocallyConnected :=
  ⟨⟨quadruple⟩, ⟨discFullyFaithful⟩, ⟨codiscFullyFaithful⟩, inferInstance, inferInstance,
    fun X => precohesive.theta_epi X, realObject_iso, realNull_iff_constant,
    ⟨piecesA_isTerminal⟩, eltB_ne_eltT, kappa_eltB_eq_eltT, kappa_not_mono,
    not_monicContinuity, not_continuity, precohesive_locallyConnected⟩

end RealContinuity
