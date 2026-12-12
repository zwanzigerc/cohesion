import ModalForm.Generic
import ContinuityChoice

/-!
# The continuity countermodel, in modal form

The long-ray model `E = Sh(Stage, topology; Type)` of `RealContinuity`, with the modalities
`ʃ = ΔΠ`, `♭ = ΔΓ`, `♯ = ∇Γ` of its pre-cohesive morphism (`ModalForm.Generic`). The principles
of the model that involve `ʃ`, `♭` or `♯` are stated with the modalities, as in Shulman's type
theory: the conjecture's hypotheses R♭ and AC; crisp excluded middle and the Nullstellensatz,
which the model also satisfies; the hypotheses of the Agda obstruction `FiniteHeightContinuity`
that involve the zero-shape; and the failure of continuity. For R♭, crisp excluded middle, the
Nullstellensatz, crisp induction, the zero-shape hypotheses and continuity, the forms with the
adjoints, proved in `RealContinuity`, `InternalHeight` and `ContinuityChoice`, are stated
alongside. Sharp choice is stated with `♯` in `ContinuityChoice` itself.

* **Axiom R♭**: an object is discrete (`♭F ⟶ F` invertible) iff it is `R_D`-null (`rflat`). So
  the `ʃ`-modal objects are exactly the `R_D`-null ones, and `ʃ` is the reflection onto them,
  as in Shulman's Definition 9.6 of `ʃ` as `ℝ`-nullification (`isIso_shapeUnit_iff_rdNull`).
* **Crisp excluded middle**: every subobject of `♭X` is complemented (`crisp_em`).
* **The Nullstellensatz** (Shulman's Theorem 10.1): `♭X ⟶ X ⟶ ʃX` is epic.
* **Axiom AC**: `ContinuityChoice` states sharp choice with the monad `♯ = ∇Γ` and its unit;
  `♯` on propositions and the dependent `♯` are computed from the modality (`sharpObj_eq`,
  `sharpUnit_eq`, `sharpSub_eq`, `sharpOver_eq`). Crisp induction takes a lift through `♭`
  (`crispInd_flat`).
* **The zero-shape** `η₀ : X → ‖ʃX‖₀` of the Agda obstruction is read as the unit `η : X ⟶ ʃX`,
  since `ʃ = ΔΠ` is 0-truncated. On crisp points `x, y` (global points `𝟙 ⟶ X`),
  `η ∘ x = η ∘ y` iff `θ_X x = θ_X y` (`gptOf_shapeUnit_eq_iff`).
  So `Finite-Height` (`finiteHeight_shape`) and the equal zero-shapes of the tower
  (`tower_shape_eq`) hold in modal form. The other hypotheses of the obstruction, unbounded depth
  and set-level crisp countable choice, involve no modality; they are in `InternalHeight.main`.
* **Continuity fails**: for the wedge `A` and the discrete object `Δℕ`, the canonical map
  `ʃ(A^Δℕ) ⟶ (ʃA)^Δℕ` (the unique map with `η ≫ c = (η_A)^Δℕ`) is not a monomorphism
  (`not_mono_shapeComparison`), so continuity stated with `ʃ` fails (`not_shapeContinuity`).

Here `ʃ = ΔΠ` is the shape of the ordinary (1,1) topos `E`, the 0-truncated shape, so the
failure is that of the 0-truncated form of Shulman's continuity, which is Lawvere's. The higher
model, in which the full-shape comparison fails, is not formalized.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity RealContinuity.Stage
  InternalHeight

namespace ModalForm.LongRay

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-! ### Axiom R♭, crisp excluded middle, the Nullstellensatz -/

/-- **Axiom R♭, in modal form**: a sheaf is discrete iff it is `R_D`-null. -/
theorem rflat (F : Sh) : IsDiscrete precohesive F ↔ IsIso (constPath RD F) := by
  rw [isDiscrete_iff_exists_iso, rdNull_iff_constant]
  exact Iff.rfl

/-- **`ʃ` is the `R_D`-nullification**: the `ʃ`-modal sheaves are exactly the `R_D`-null ones. -/
theorem isIso_shapeUnit_iff_rdNull (F : Sh) :
    IsIso ((shapeUnit precohesive).app F) ↔ IsIso (constPath RD F) :=
  (isDiscrete_iff_isIso_shapeUnit F).symm.trans (rflat F)

/-- **Crisp excluded middle, in modal form**: subobjects of `♭X` are complemented. -/
theorem crisp_em (X : Sh) (S : Subobject ((flat precohesive).obj X)) : S ⊔ neg S = ⊤ :=
  ContinuityChoice.crisp_em (K := points.obj X) S

/-- **The Nullstellensatz, in modal form**: `♭X ⟶ X ⟶ ʃX` is epic. -/
theorem nullstellensatz (X : Sh) :
    Epi ((flatCounit precohesive).app X ≫ (shapeUnit precohesive).app X) :=
  epi_flatCounit_shapeUnit X

/-- Not every object is discrete: `yℝ` is not. -/
theorem not_isDiscrete_yreal : ¬ IsDiscrete precohesive (ysh.obj real) :=
  fun h => yreal_not_rdNull ((rflat _).mp h)

/-! ### The modality `♯` -/

/-- The `♯` of `ContinuityChoice` is the modality `♯ = ∇Γ`. -/
theorem sharpObj_eq (A : Sh) : ContinuityChoice.sharpObj A = (sharp precohesive).obj A := rfl

/-- The unit of `ContinuityChoice` is the unit of the modality `♯`. -/
theorem sharpUnit_eq (A : Sh) :
    ContinuityChoice.sharpUnit A = (ModalForm.sharpUnit precohesive).app A := rfl

/-- `♯` on a proposition `S ⊆ F` is the pullback of `♯S ⊆ ♯F` along the unit `F ⟶ ♯F`. -/
theorem sharpSub_eq {F : Sh} (S : Subobject F) :
    ContinuityChoice.sharpSub S =
      (Subobject.pullback ((ModalForm.sharpUnit precohesive).app F)).obj
        ((Subobject.exists ((sharp precohesive).map S.arrow)).obj ⊤) := rfl

/-- The dependent `♯` of `q : P ⟶ A` is `A ×_{♯A} ♯P`. -/
theorem sharpOver_eq {A P : Sh} (q : P ⟶ A) :
    ContinuityChoice.sharpOver q =
      pullback ((ModalForm.sharpUnit precohesive).app A) ((sharp precohesive).map q) := rfl

/-- **Crisp induction, in modal form**: a lift `σ : ♭A ⟶ C` of the counit `♭A ⟶ A` through
`c : C ⟶ A` gives a section of the dependent `♯_A C = A ×_{♯A} ♯C ⟶ A`. -/
theorem crispInd_flat {A C : Sh} (c : C ⟶ A) (σ : (flat precohesive).obj A ⟶ C)
    (hσ : σ ≫ c = (flatCounit precohesive).app A) :
    ∃ s : A ⟶ pullback ((ModalForm.sharpUnit precohesive).app A) ((sharp precohesive).map c),
      s ≫ pullback.fst _ _ = 𝟙 A :=
  ContinuityChoice.crispInd_section c _ (flat_lift_transpose c σ hσ)

/-! ### The zero-shape -/

/-- On global sections, the unit `X ⟶ ʃX` is `θ_X : ΓX ⟶ ΠX`. -/
theorem points_map_shapeUnit (X : Sh) :
    points.map ((shapeUnit precohesive).app X) = precohesive.theta.app X := by
  rw [precohesive_theta_app]
  rfl

/-- Every global point is the global point of a section at the point. -/
theorem exists_gptOf {X : Sh} (x : 𝟙_ Sh ⟶ X) : ∃ s : Sec X point, gptOf s = x :=
  ⟨secEquiv X point (terminalIso.inv ≫ x), by rw [gptOf, secMap_secEquiv, Iso.hom_inv_id_assoc]⟩

/-- **Equal zero-shapes, in both forms**: for crisp points `x, y` of `X`, `η ∘ x = η ∘ y` in `ʃX`
iff `θ_X x = θ_X y` in `ΠX`. -/
theorem gptOf_shapeUnit_eq_iff (X : Sh) (x y : Sec X point) :
    gptOf x ≫ (shapeUnit precohesive).app X = gptOf y ≫ (shapeUnit precohesive).app X ↔
      precohesive.theta.app X x = precohesive.theta.app X y := by
  rw [gptOf_comp, gptOf_comp, gptOf_injective.eq_iff, ← points_map_shapeUnit]
  rfl

/-- **`Finite-Height`, in modal form**: if crisp points `x, y` of a sheaf `X` have equal
zero-shapes, `η ∘ x = η ∘ y` in `ʃX`, then some iterate `η^m` of the real-path quotient
identifies them. -/
theorem finiteHeight_shape (X : Sh) (x y : 𝟙_ Sh ⟶ X)
    (h : x ≫ (shapeUnit precohesive).app X = y ≫ (shapeUnit precohesive).app X) :
    ∃ m : ℕ, x ≫ etaIt m X = y ≫ etaIt m X := by
  obtain ⟨s, rfl⟩ := exists_gptOf x
  obtain ⟨t, rfl⟩ := exists_gptOf y
  obtain ⟨m, hm⟩ := finiteHeight X s t ((gptOf_shapeUnit_eq_iff X s t).mp h)
  exact ⟨m, by rw [gptOf_comp, gptOf_comp, hm]⟩

/-- **The tower has equal zero-shapes, in modal form**: `η ∘ b_n = η ∘ t_n` in `ʃB_n`. -/
theorem tower_shape_eq (n : ℕ) :
    bGl n ≫ (shapeUnit precohesive).app (ysh.obj (towerB n)) =
      tGl n ≫ (shapeUnit precohesive).app (ysh.obj (towerB n)) := by
  rw [bGl, tGl, ← gptOf_pointAt, ← gptOf_pointAt, gptOf_shapeUnit_eq_iff]
  exact tower_theta_eq n

/-! ### Continuity -/

/-- `Δℕ` is discrete: it is the crisp discrete set `ℕ`. -/
theorem isDiscrete_nat : IsDiscrete precohesive (disc.obj ℕ) := isDiscrete_discrete ℕ

/-- **Continuity fails, stated with `ʃ`**: for the wedge `A` and `Δℕ`, the canonical map
`ʃ(A^Δℕ) ⟶ (ʃA)^Δℕ` is not a monomorphism. -/
theorem not_mono_shapeComparison :
    ¬ Mono (shapeComparison (p := precohesive) RealContinuity.A isDiscrete_nat) :=
  (mono_shapeComparison_discrete_iff RealContinuity.A ℕ).not.mpr kappa_not_mono

/-- **Continuity stated with `ʃ` fails.** -/
theorem not_shapeContinuity : ¬ ShapeContinuity precohesive := by
  rw [shapeContinuity_iff]
  exact not_continuity

/-! ### The main theorem -/

/-- **The continuity countermodel, in modal form and with the adjoints.** In
`E = Sh(Stage, topology; Type)`, with `ʃ = ΔΠ`, `♭ = ΔΓ`, `♯ = ∇Γ`:

* Axiom R♭: discrete objects (`♭F ≅ F`) are exactly the `R_D`-null ones, and also exactly the
  constant ones; the `ʃ`-modal objects are exactly the `R_D`-null ones; `yℝ` is not discrete;
* crisp excluded middle, for the subobjects of `♭X` and of `ΔK`;
* the Nullstellensatz: `♭X ⟶ X ⟶ ʃX` is epic, and so is `θ : Γ ⟶ Π`;
* the monad `♯`: the `♯` of `ContinuityChoice`, its unit, `♯` on propositions and the dependent
  `♯` are those of the modality; sharp choice in every context; crisp induction through `♭` and
  through `Γ`;
* the hypotheses of the Agda obstruction that involve the zero-shape, with the unit `X ⟶ ʃX`
  and with `θ`: `Finite-Height`, and the equal zero-shapes of the tower;
* continuity fails for the wedge `A` and the discrete `Δℕ`: the canonical map
  `ʃ(A^Δℕ) ⟶ (ʃA)^Δℕ` is not monic, and neither is Lawvere's comparison `Π(A^Δℕ) ⟶ (ΠA)^ℕ`.
  With `ʃ = ΔΠ`, these are the same failure, of the 0-truncated form of Shulman's continuity. -/
theorem main :
    -- Axiom R♭, in both forms; `ʃ` is the `R_D`-nullification; `yℝ` is not discrete
    (∀ F : Sh, IsDiscrete precohesive F ↔ IsIso (constPath RD F)) ∧
    (∀ F : Sh, IsIso (constPath RD F) ↔ ∃ K, Nonempty (F ≅ disc.obj K)) ∧
    (∀ F : Sh, IsIso ((shapeUnit precohesive).app F) ↔ IsIso (constPath RD F)) ∧
    ¬ IsDiscrete precohesive (ysh.obj real) ∧
    -- crisp excluded middle, in both forms
    (∀ (X : Sh) (S : Subobject ((flat precohesive).obj X)), S ⊔ neg S = ⊤) ∧
    (∀ (K : Type) (S : Subobject (disc.obj K)), S ⊔ neg S = ⊤) ∧
    -- the Nullstellensatz, in both forms
    (∀ X : Sh, Epi ((flatCounit precohesive).app X ≫ (shapeUnit precohesive).app X)) ∧
    (∀ X : Sh, Epi (precohesive.theta.app X)) ∧
    -- the monad `♯ = ∇Γ`: object, unit, `♯` on propositions, dependent `♯`
    (∀ A : Sh, ContinuityChoice.sharpObj A = (sharp precohesive).obj A) ∧
    (∀ A : Sh, ContinuityChoice.sharpUnit A = (ModalForm.sharpUnit precohesive).app A) ∧
    (∀ (F : Sh) (S : Subobject F), ContinuityChoice.sharpSub S =
      (Subobject.pullback ((ModalForm.sharpUnit precohesive).app F)).obj
        ((Subobject.exists ((sharp precohesive).map S.arrow)).obj ⊤)) ∧
    (∀ (A P : Sh) (q : P ⟶ A), ContinuityChoice.sharpOver q =
      pullback ((ModalForm.sharpUnit precohesive).app A) ((sharp precohesive).map q)) ∧
    -- sharp choice in every context
    (∀ (Γ A P : Sh) (p : A ⟶ Γ) (q : P ⟶ A), ContinuityChoice.sharpChoice p q = ⊤) ∧
    -- crisp induction, in both forms
    (∀ (A C : Sh) (c : C ⟶ A) (σ : (flat precohesive).obj A ⟶ C),
      σ ≫ c = (flatCounit precohesive).app A →
        ∃ s : A ⟶ pullback ((ModalForm.sharpUnit precohesive).app A) ((sharp precohesive).map c),
          s ≫ pullback.fst _ _ = 𝟙 A) ∧
    (∀ (A C : Sh) (c : C ⟶ A) (σ₀ : points.obj A ⟶ points.obj C), σ₀ ≫ points.map c = 𝟙 _ →
      ∃ s : A ⟶ ContinuityChoice.sharpOver c, s ≫ ContinuityChoice.sharpOverπ c = 𝟙 A) ∧
    -- `Finite-Height`, in both forms
    (∀ (X : Sh) (x y : 𝟙_ Sh ⟶ X),
      x ≫ (shapeUnit precohesive).app X = y ≫ (shapeUnit precohesive).app X →
        ∃ m : ℕ, x ≫ etaIt m X = y ≫ etaIt m X) ∧
    (∀ (X : Sh) (x y : Sec X point), precohesive.theta.app X x = precohesive.theta.app X y →
      ∃ m : ℕ, (etaIt m X).hom.app (op point) x = (etaIt m X).hom.app (op point) y) ∧
    -- the tower has equal zero-shapes, in both forms
    (∀ n, bGl n ≫ (shapeUnit precohesive).app (ysh.obj (towerB n)) =
      tGl n ≫ (shapeUnit precohesive).app (ysh.obj (towerB n))) ∧
    (∀ n, precohesive.theta.app (ysh.obj (towerB n)) (pointAt (bPt n)) =
      precohesive.theta.app (ysh.obj (towerB n)) (pointAt (tPt n))) ∧
    -- continuity fails for the crisp set `A` and the crisp discrete set `Δℕ`, in both forms
    IsDiscrete precohesive (disc.obj ℕ) ∧
    ¬ Mono (shapeComparison (p := precohesive) RealContinuity.A isDiscrete_nat) ∧
    ¬ ShapeContinuity precohesive ∧
    ¬ Mono (precohesive.continuityComparison RealContinuity.A ℕ) ∧
    ¬ precohesive.Continuity :=
  ⟨rflat, rdNull_iff_constant, isIso_shapeUnit_iff_rdNull, not_isDiscrete_yreal, crisp_em,
    fun _ S => ContinuityChoice.crisp_em S, nullstellensatz, fun X => precohesive.theta_epi X,
    sharpObj_eq, sharpUnit_eq, fun _ S => sharpSub_eq S, fun _ _ q => sharpOver_eq q,
    ContinuityChoice.sharp_choice, fun _ _ c σ hσ => crispInd_flat c σ hσ,
    fun _ _ c σ₀ hσ => ContinuityChoice.crispInd_section c σ₀ hσ, finiteHeight_shape,
    finiteHeight, tower_shape_eq, tower_theta_eq, isDiscrete_nat, not_mono_shapeComparison,
    not_shapeContinuity, kappa_not_mono, not_continuity⟩

end ModalForm.LongRay
