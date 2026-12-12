import ContinuityChoice.SharpChoice
import ContinuityChoice.CrispEM

/-!
# The continuity countermodel satisfies R♭, crisp excluded middle and sharp choice

Shulman conjectured (*Brouwer's fixed-point theorem in real-cohesive homotopy type theory*, end
of §10.3) that Axiom R♭ and Axiom AC (sharp choice) together imply continuity: the canonical map
`ʃ(A^S) → (ʃA)^S` is an equivalence for every crisp set `A` and every crisp discrete set `S`.

`RealContinuity` constructs the ordinary (1,1) countermodel `E = Sh(Stage, topology; Type)` with
its pre-cohesive morphism, proves the (1,1) reading of `R♭` (a sheaf is `R_D`-null iff it is
constant), and refutes continuity for the wedge `A` and `S = ℕ`: the comparison
`κ : Π(A^(Δℕ)) → (Π A)^ℕ` is not injective. `InternalHeight` proves two-valuedness.

This library adds the remaining hypotheses, read as categorical statements in the same model.
We use the same categorical readings as in the pointless-end model.

* **sharp choice** in every context, keeping both `♯`'s (`sharp_choice`). Here the outer `♯` is
  idle, so the schema also holds without it (`scCons_eq`, `sharpChoiceUnsharp_eq_top`): this is
  the form (3.2) of choice that Shulman rejects in favour of Axiom AC;
* **crisp excluded middle**: subobjects of constant sheaves are base subsets, hence
  complemented (`crisp_em`, `subobject_disc_eq`);
* the **`♯ = ∇Γ` interface**: recursion for closed types and in every context, crisp induction as
  a section of the dependent `♯`, and `♯S = ¬¬S` on subobjects (so `¬¬S ≤ ♯S`).

`main` collects these with the results of `RealContinuity` and `InternalHeight`. It imports both
libraries and edits none of their files.

The standard is that of the other model libraries: a formalized (1,1)-categorical model, with each
principle read as a categorical statement. There is no syntax or soundness layer, and the higher
model, in which the full-shape comparison fails, is not formalized.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity RealContinuity.Stage
  InternalHeight

namespace ContinuityChoice

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-- **The ordinary continuity countermodel, with its hypotheses.** In
`E = Sh(Stage, topology; Type)`, with the pre-cohesive morphism `precohesive : E → Type`:

* `Π ⊣ Δ ⊣ Γ ⊣ ∇`, and `θ : Γ ⟶ Π` is epic;
* `Sub(1)` is two-valued, and sheaves without global points are initial;
* `R♭`: a sheaf is `R_D`-null iff it is constant;
* crisp excluded middle, for crisp propositions, which are base subsets;
* the `♯ = ∇Γ` interface: recursion for closed types and in every context, crisp induction, and
  `♯S = ¬¬S` on subobjects;
* sharp choice holds in every context, and so does the schema without the outer `♯` (the
  rejected form (3.2)), since the outer `♯` is idle in this model;
* yet for the wedge `A` (with `Π A` terminal) and `S = ℕ`, the comparison
  `κ : Π(A^(Δℕ)) → (Π A)^ℕ` identifies the two different elements `eltB ≠ eltT`, so it is not
  monic, and monic continuity and continuity fail, while the morphism is locally connected. -/
theorem main :
    -- the pre-cohesive structure
    Nonempty (Adjunction.Quadruple pieces disc points codisc) ∧
    (∀ X : Sh, Epi (precohesive.theta.app X)) ∧
    -- two-valuedness of `Sub(1)`, and sheaves without global points are initial
    (∀ S : Subobject (𝟙_ Sh), S = ⊥ ∨ S = ⊤) ∧
    (∀ F : Sh, IsEmpty (Sec F point) → Nonempty (IsInitial F)) ∧
    -- `R♭`: the `R_D`-null sheaves are exactly the discrete ones
    (∀ F : Sh, IsIso (constPath RD F) ↔ ∃ K, Nonempty (F ≅ disc.obj K)) ∧
    -- crisp excluded middle, for crisp propositions, which are base subsets
    (∀ (K : Type) (S : Subobject (disc.obj K)), S ⊔ neg S = ⊤) ∧
    (∀ (K : Type) (S : Subobject (disc.obj K)), S = discSub (baseSubset S)) ∧
    -- the `♯ = ∇Γ` interface: recursion, for closed types and in every context
    (∀ (A B : Sh) (f : A ⟶ sharpObj B), sharpUnit A ≫ sharpRec f = f) ∧
    (∀ (Γ A B : Sh) (p : A ⟶ Γ) (r : B ⟶ Γ) (f : A ⟶ sharpOver r), f ≫ sharpOverπ r = p →
      ∃ g : sharpOver p ⟶ sharpOver r, g ≫ sharpOverπ r = sharpOverπ p ∧
        sharpOverUnit p ≫ g = f) ∧
    -- crisp induction, as a section of the dependent `♯`
    (∀ (A C : Sh) (c : C ⟶ A) (σ₀ : points.obj A ⟶ points.obj C), σ₀ ≫ points.map c = 𝟙 _ →
      ∃ s : A ⟶ sharpOver c, s ≫ sharpOverπ c = 𝟙 A) ∧
    -- `♯ = ¬¬` on subobjects; in particular `¬¬S ≤ ♯S`
    (∀ (F : Sh) (S : Subobject F), sharpSub S = neg (neg S)) ∧
    -- sharp choice (Shulman's Axiom AC), in every context
    (∀ (Γ A P : Sh) (p : A ⟶ Γ) (q : P ⟶ A), sharpChoice p q = ⊤) ∧
    -- the outer `♯` is idle here, and the schema also holds without it (the rejected form (3.2))
    (∀ (Γ A P : Sh) (p : A ⟶ Γ) (q : P ⟶ A),
      scCons p q = scConsUnsharp p q ∧ sharpChoiceUnsharp p q = ⊤) ∧
    -- continuity fails for the crisp set `A` and the crisp discrete set `ℕ`
    Nonempty (IsTerminal (precohesive.pieces.obj RealContinuity.A)) ∧
    eltB ≠ eltT ∧
    precohesive.continuityComparison RealContinuity.A ℕ eltB =
      precohesive.continuityComparison RealContinuity.A ℕ eltT ∧
    ¬ Mono (precohesive.continuityComparison RealContinuity.A ℕ) ∧
    ¬ precohesive.MonicContinuity ∧ ¬ precohesive.Continuity ∧
    precohesive.LocallyConnected :=
  ⟨⟨quadruple⟩, fun X => precohesive.theta_epi X, subterminal_eq_bot_or_top,
    fun F h => ⟨isInitial_of_isEmpty_points F h⟩, rdNull_iff_constant,
    fun _ S => crisp_em S, fun _ S => subobject_disc_eq S, fun _ _ f => unit_sharpRec f,
    fun _ _ _ p r f hf => sharpRec_over p r f hf,
    fun _ _ c σ₀ hσ => crispInd_section c σ₀ hσ, fun _ S => sharpSub_eq_negneg S, sharp_choice,
    fun _ _ _ p q => ⟨scCons_eq p q, sharpChoiceUnsharp_eq_top p q⟩,
    ⟨piecesA_isTerminal⟩, eltB_ne_eltT, kappa_eltB_eq_eltT, kappa_not_mono,
    not_monicContinuity, not_continuity, precohesive_locallyConnected⟩

end ContinuityChoice
