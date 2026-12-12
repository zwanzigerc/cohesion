import ModalForm.Generic
import PointlessEnd

/-!
# The pointless-end model, in modal form

The minimal-site model `E_min = Sh(Chart, topology; Type)` of `PointlessEnd`, the countermodel for
nLab problems (2) and (3), with the modalities `ʃ = ΔΠ`, `♭ = ΔΓ`, `♯ = ∇Γ` of its pre-cohesive
morphism (`ModalForm.Generic`). The principles that involve a modality are stated with the
modalities, as in Shulman's type theory. For R♭, crisp excluded middle, the Nullstellensatz,
crisp induction and continuity, the forms with the adjoints, proved in `PointlessEnd`, are stated
alongside. Sharp choice, the `Sharp-Modality` interface and Axiom T are stated with `♯` in
`PointlessEnd` itself.

* **Axiom R♭**: an object is discrete (`♭F ⟶ F` invertible) iff it is `R_D`-null (`rflat`). So
  the `ʃ`-modal objects are exactly the `R_D`-null ones, and `ʃ` is the reflection onto them,
  as in Shulman's Definition 9.6 of `ʃ` as `ℝ`-nullification (`isIso_shapeUnit_iff_rdNull`).
* **Crisp excluded middle**: every subobject of `♭X` is complemented (`crisp_em`).
* **The Nullstellensatz** (Shulman's Theorem 10.1): `♭X ⟶ X ⟶ ʃX` is epic.
* **Axiom AC**, the `Sharp-Modality` interface and the refutation of **Axiom T** are stated in
  `PointlessEnd` with the monad `♯ = ∇Γ`: its unit, `♯` on propositions and the dependent `♯`
  are those of the modality (`sharpObj_eq`, `sharpUnit_eq`, `sharpSub_eq`, `sharpOver_eq`).
  Crisp induction takes a lift through `♭` (`crispInd_flat`). `PointlessEnd` proves recursion for
  closed types; recursion in every context is proved in the check file
  `verification-continuitychoice/PointlessEndProbe.lean`.
* The analytic Markov principle and the fan theorem fail; they involve no modality.
* **Continuity holds**, stated with `ʃ`: for every `X` and every discrete `Y`, the canonical map
  `ʃ(X^Y) ⟶ (ʃX)^Y` is an isomorphism (`shapeContinuity`). Here `ʃ = ΔΠ` is the shape of the
  ordinary (1,1) topos, the 0-truncated shape, so this is the 0-truncated form of Shulman's
  continuity, which is Lawvere's.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity PointlessEnd

namespace ModalForm.PointlessEndModel

open PointlessEnd.Chart in
/-- **Axiom R♭, in modal form**: a sheaf is discrete iff it is `R_D`-null. -/
theorem rflat (F : Chart.Sh) :
    IsDiscrete Chart.precohesive F ↔ IsIso (Chart.constPath Chart.RD F) := by
  rw [isDiscrete_iff_exists_iso, rdNull_iff_constant]
  exact Iff.rfl

/-- **`ʃ` is the `R_D`-nullification**: the `ʃ`-modal sheaves are exactly the `R_D`-null ones. -/
theorem isIso_shapeUnit_iff_rdNull (F : Chart.Sh) :
    IsIso ((shapeUnit Chart.precohesive).app F) ↔ IsIso (Chart.constPath Chart.RD F) :=
  (isDiscrete_iff_isIso_shapeUnit F).symm.trans (rflat F)

/-- **Crisp excluded middle, in modal form**: subobjects of `♭X` are complemented. -/
theorem crisp_em (X : Chart.Sh) (S : Subobject ((flat Chart.precohesive).obj X)) :
    S ⊔ Chart.neg S = ⊤ :=
  Chart.crisp_em (K := Chart.points.obj X) S

/-- **The Nullstellensatz, in modal form**: `♭X ⟶ X ⟶ ʃX` is epic. -/
theorem nullstellensatz (X : Chart.Sh) :
    Epi ((flatCounit Chart.precohesive).app X ≫ (shapeUnit Chart.precohesive).app X) :=
  epi_flatCounit_shapeUnit X

/-! ### The modality `♯` -/

/-- The `♯` of `PointlessEnd` is the modality `♯ = ∇Γ`. -/
theorem sharpObj_eq (A : Chart.Sh) : Chart.sharpObj A = (sharp Chart.precohesive).obj A := rfl

/-- The unit of `PointlessEnd`'s `♯` is the unit of the modality `♯`. -/
theorem sharpUnit_eq (A : Chart.Sh) :
    Chart.sharpUnit A = (ModalForm.sharpUnit Chart.precohesive).app A := rfl

/-- `♯` on a proposition `S ⊆ F` is the pullback of `♯S ⊆ ♯F` along the unit `F ⟶ ♯F`. -/
theorem sharpSub_eq {F : Chart.Sh} (S : Subobject F) :
    Chart.sharpSub S =
      (Subobject.pullback ((ModalForm.sharpUnit Chart.precohesive).app F)).obj
        ((Subobject.exists ((sharp Chart.precohesive).map S.arrow)).obj ⊤) := rfl

/-- The dependent `♯` of `q : P ⟶ A` is `A ×_{♯A} ♯P`. -/
theorem sharpOver_eq {A P : Chart.Sh} (q : P ⟶ A) :
    Chart.sharpOver q =
      pullback ((ModalForm.sharpUnit Chart.precohesive).app A) ((sharp Chart.precohesive).map q) :=
  rfl

/-- **Crisp induction, in modal form**: a lift `σ : ♭A ⟶ C` of the counit `♭A ⟶ A` through
`c : C ⟶ A` gives a section of the dependent `♯_A C = A ×_{♯A} ♯C ⟶ A`. -/
theorem crispInd_flat {A C : Chart.Sh} (c : C ⟶ A) (σ : (flat Chart.precohesive).obj A ⟶ C)
    (hσ : σ ≫ c = (flatCounit Chart.precohesive).app A) :
    ∃ s : A ⟶ pullback ((ModalForm.sharpUnit Chart.precohesive).app A)
        ((sharp Chart.precohesive).map c), s ≫ pullback.fst _ _ = 𝟙 A :=
  Chart.crispInd_section c _ (flat_lift_transpose c σ hσ)

/-! ### Continuity -/

/-- **Continuity holds, stated with `ʃ`.** -/
theorem shapeContinuity : ShapeContinuity Chart.precohesive :=
  shapeContinuity_iff.mpr Chart.fullContinuity

/-! ### The main theorem -/

/-- **The pointless-end model, in modal form and with the adjoints.** In
`E_min = Sh(Chart, topology; Type)`, with `ʃ = ΔΠ`, `♭ = ΔΓ`, `♯ = ∇Γ`:

* Axiom R♭: discrete objects (`♭F ≅ F`) are exactly the `R_D`-null ones, and also exactly the
  constant ones; the `ʃ`-modal objects are exactly the `R_D`-null ones;
* crisp excluded middle, for the subobjects of `♭X` and of `ΔK`;
* the Nullstellensatz: `♭X ⟶ X ⟶ ʃX` is epic, and so is `θ : Γ ⟶ Π`;
* the monad `♯`: the `♯` of `PointlessEnd`, its unit, `♯` on propositions and the dependent `♯`
  are those of the modality; recursion for closed types; crisp induction through `♭` and
  through `Γ`; `¬¬S ≤ ♯S`;
* sharp choice in every context;
* nLab (2): the analytic Markov principle fails; for the witness `t`, `♯[0 < t] = ⊤ ≠ [0 < t]`,
  and Axiom T fails;
* nLab (3): the fan theorem fails;
* continuity holds, stated with `ʃ` and in Lawvere's form. With `ʃ = ΔΠ` these are the same
  statement, the 0-truncated form of Shulman's continuity. -/
theorem main :
    -- Axiom R♭, in both forms; `ʃ` is the `R_D`-nullification
    (∀ F : Chart.Sh, IsDiscrete Chart.precohesive F ↔ IsIso (Chart.constPath Chart.RD F)) ∧
    (∀ F : Chart.Sh, IsIso (Chart.constPath Chart.RD F) ↔
      ∃ K, Nonempty (F ≅ Chart.disc.obj K)) ∧
    (∀ F : Chart.Sh,
      IsIso ((shapeUnit Chart.precohesive).app F) ↔ IsIso (Chart.constPath Chart.RD F)) ∧
    -- crisp excluded middle, in both forms
    (∀ (X : Chart.Sh) (S : Subobject ((flat Chart.precohesive).obj X)), S ⊔ Chart.neg S = ⊤) ∧
    (∀ (K : Type) (S : Subobject (Chart.disc.obj K)), S ⊔ Chart.neg S = ⊤) ∧
    -- the Nullstellensatz, in both forms
    (∀ X : Chart.Sh,
      Epi ((flatCounit Chart.precohesive).app X ≫ (shapeUnit Chart.precohesive).app X)) ∧
    (∀ X : Chart.Sh, Epi (Chart.precohesive.theta.app X)) ∧
    -- the monad `♯ = ∇Γ`: object, unit, `♯` on propositions, dependent `♯`
    (∀ A : Chart.Sh, Chart.sharpObj A = (sharp Chart.precohesive).obj A) ∧
    (∀ A : Chart.Sh, Chart.sharpUnit A = (ModalForm.sharpUnit Chart.precohesive).app A) ∧
    (∀ (F : Chart.Sh) (S : Subobject F), Chart.sharpSub S =
      (Subobject.pullback ((ModalForm.sharpUnit Chart.precohesive).app F)).obj
        ((Subobject.exists ((sharp Chart.precohesive).map S.arrow)).obj ⊤)) ∧
    (∀ (A P : Chart.Sh) (q : P ⟶ A), Chart.sharpOver q =
      pullback ((ModalForm.sharpUnit Chart.precohesive).app A) ((sharp Chart.precohesive).map q)) ∧
    -- recursion for closed types, crisp induction in both forms, `¬¬ ≤ ♯`
    (∀ (A B : Chart.Sh) (f : A ⟶ (sharp Chart.precohesive).obj B),
      (ModalForm.sharpUnit Chart.precohesive).app A ≫ Chart.sharpRec f = f) ∧
    (∀ (A C : Chart.Sh) (c : C ⟶ A) (σ : (flat Chart.precohesive).obj A ⟶ C),
      σ ≫ c = (flatCounit Chart.precohesive).app A →
        ∃ s : A ⟶ pullback ((ModalForm.sharpUnit Chart.precohesive).app A)
          ((sharp Chart.precohesive).map c), s ≫ pullback.fst _ _ = 𝟙 A) ∧
    (∀ (A C : Chart.Sh) (c : C ⟶ A) (σ₀ : Chart.points.obj A ⟶ Chart.points.obj C),
      σ₀ ≫ Chart.points.map c = 𝟙 _ →
        ∃ s : A ⟶ Chart.sharpOver c, s ≫ Chart.sharpOverπ c = 𝟙 A) ∧
    (∀ (F : Chart.Sh) (S : Subobject F), Chart.neg (Chart.neg S) ≤ Chart.sharpSub S) ∧
    -- sharp choice in every context
    (∀ (Γ A P : Chart.Sh) (p : A ⟶ Γ) (q : P ⟶ A), Chart.sharpChoice p q = ⊤) ∧
    -- nLab (2): analytic Markov fails; positivity of the witness `t` is not `♯`-closed;
    -- Axiom T fails
    Chart.AMP = ⊥ ∧ Chart.sharpSub Chart.posT = ⊤ ∧ Chart.sharpSub Chart.posT ≠ Chart.posT ∧
    Chart.AxiomT = ⊥ ∧
    -- nLab (3): the fan theorem fails
    Chart.FAN = ⊥ ∧
    -- continuity holds, in both forms
    ShapeContinuity Chart.precohesive ∧ Chart.precohesive.Continuity :=
  ⟨rflat, Chart.rdNull_iff_constant, isIso_shapeUnit_iff_rdNull, crisp_em,
    fun _ S => Chart.crisp_em S, nullstellensatz, fun X => Chart.precohesive.theta_epi X,
    sharpObj_eq, sharpUnit_eq, fun _ S => sharpSub_eq S, fun _ _ q => sharpOver_eq q,
    fun _ _ f => Chart.unit_sharpRec f, fun _ _ c σ hσ => crispInd_flat c σ hσ,
    fun _ _ c σ₀ hσ => Chart.crispInd_section c σ₀ hσ, fun _ S => Chart.negneg_le_sharp S,
    Chart.sharp_choice, Chart.AMP_eq_bot, Chart.sharp_posT, Chart.posT_not_sharp_closed,
    Chart.AxiomT_eq_bot, Chart.FAN_eq_bot, shapeContinuity, Chart.fullContinuity⟩

end ModalForm.PointlessEndModel
