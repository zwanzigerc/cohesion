import PointlessEnd.FanTheorem
import PointlessEnd.Principles
import PointlessEnd.SharpChoice
import PointlessEnd.Exponential
import PointlessEnd.FullContinuity
import PointlessEnd.RFlat

/-!
# The pointless-end model: the readings of the Agda hypotheses (nLab 2–3)

`E = Sh(Chart, topology; Type)` on the minimal site of charts `pt`, `ℝ` and the pointless-end
locales `L_e`, with open covers. All ingredients are constructed in this library, none assumed:
the Cohen frame and the glued frames, the real locale and its cut presentation, the site and its
four adjoints, the internal Dedekind reals `R_D ≅ yℝ`, the contraction of `L_e`, the witnesses
`X = y(L_⊤)`, `t : X → R_D` and `B ⊆ X × Δ(List Bool)`, dependent products, and the codiscrete
modality `♯ = ∇Γ`.

Each hypothesis of the Agda refutations (`AnalyticMarkovObstruction`, `BinaryBarObstruction`,
`AxiomTObstruction`) is interpreted and proved here as a categorical statement.

* the five conditions B1–B5 (`fiveConditions`, the reading of the Agda record
  `Five-Conditions X t B`), and `dense-positive`, both directly and derived from B1–B4
  (`FiveConditions.dense`), and `proper-positive`;
* the truth subobjects `[t > 0] = openSub u`, `[t ≤ 0] = ⊥`, `[Bar B] = ⊤`,
  `[Uniform B] = openSub u`;
* `AMP = ⊥` and `FAN = ⊥`, with valid internal negations;
* crisp excluded middle, the `♯ = ∇Γ` interface, `Axiom T = ⊥`;
* `R♭`, sharp choice in every context, two-valuedness;
* full continuity, so the model is cohesive (`cohesive`).
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity

namespace PointlessEnd

namespace Chart

/-! ### The five conditions -/

/-- **The reading of the Agda record `Five-Conditions X t B`** for a sheaf `F`, a map
`t : F ⟶ R_D` and a predicate `Bv ⊆ F × Δ(List Bool)`. -/
structure FiveConditions {F : Sh} (t : F ⟶ RD) (Bv : Subobject (F ⊗ Words)) : Prop where
  /-- `root`: `[B(−, [])] = [0 < t]`. -/
  root : fib Bv [] = (Subobject.pullback t).obj ltZero
  /-- `splitting`: `[B(−, s)] = [B(−, s⌢₀)] ⊓ [B(−, s⌢₁)]`. -/
  splitting : ∀ s, fib Bv s = fib Bv (snoc s false) ⊓ fib Bv (snoc s true)
  /-- `sibling-cover`: `[B(−, s⌢₀)] ⊔ [B(−, s⌢₁)] = ⊤`. -/
  siblingCover : ∀ s, fib Bv (snoc s false) ⊔ fib Bv (snoc s true) = ⊤
  /-- `bar`: for all generalized sequences `α` and points `x`, `∃ n, B(x, α↾n)`. -/
  bar : barInner Bv = ⊤
  /-- `proper`: `[∀ x, 0 < t x] = ⊥` in `Sub(1)`. -/
  proper : Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit F)
    ((Subobject.pullback t).obj ltZero) = ⊥

/-- **Dense-positive, derived from B1–B4**, for any data satisfying the five conditions:
`¬[0 < t] = ⊥`, so `¬¬[0 < t] = ⊤`. -/
theorem FiveConditions.dense {F : Sh} {t : F ⟶ RD} {Bv : Subobject (F ⊗ Words)}
    (h : FiveConditions t Bv) : neg ((Subobject.pullback t).obj ltZero) = ⊥ := by
  rw [← h.root]
  exact neg_root_eq_bot_of_bar Bv h.splitting h.siblingCover h.bar

/-- **The five conditions hold for the pointless-end data.** -/
theorem fiveConditions : FiveConditions t B where
  root := B1_root.1
  splitting := B2_splitting
  siblingCover := B3_cover
  bar := B4_bar
  proper := B5_proper

/-! ### The main theorem -/

/-- **The readings of the hypotheses of the Agda refutations of nLab 2–3, and full
continuity, in the pointless-end model.** -/
theorem main :
    -- two-valuedness of `Sub(1)`, and sheaves without global points are initial
    (∀ S : Subobject (𝟙_ Sh), S = ⊥ ∨ S = ⊤) ∧
    (∀ F : Sh, IsEmpty (Sec F pt) → Nonempty (IsInitial F)) ∧
    -- `R♭`: the `R_D`-null sheaves are exactly the discrete ones
    (∀ F : Sh, IsIso (constPath RD F) ↔ ∃ K, Nonempty (F ≅ disc.obj K)) ∧
    -- crisp excluded middle, for crisp propositions, which are base subsets
    (∀ (K : Type) (S : Subobject (disc.obj K)), S ⊔ neg S = ⊤) ∧
    (∀ (K : Type) (S : Subobject (disc.obj K)), S = discSub (baseSubset S)) ∧
    -- the five conditions, and `[0 < t] = openSub u`
    FiveConditions t B ∧ posT = openSub u ∧
    -- dense-positive, directly and as the closed statement
    neg (neg posT) = ⊤ ∧ Dense = ⊤ ∧
    -- dense-positive is derived from B1–B4 for any data satisfying the five conditions
    (∀ {F : Sh} {t' : F ⟶ RD} {Bv : Subobject (F ⊗ Words)}, FiveConditions t' Bv →
      neg ((Subobject.pullback t').obj ltZero) = ⊥) ∧
    -- proper-positive
    neg allPos = ⊤ ∧
    -- the truth subobjects
    nonposT = ⊥ ∧ barSub B = ⊤ ∧ uniformSub B = openSub u ∧
    -- analytic Markov and the fan theorem fail
    AMP = ⊥ ∧ neg AMP = ⊤ ∧ FAN = ⊥ ∧ neg FAN = ⊤ ∧
    -- the `♯ = ∇Γ` interface: recursion and crisp induction, and `¬¬ ≤ ♯`
    (∀ (A B : Sh) (f : A ⟶ sharpObj B), sharpUnit A ≫ sharpRec f = f) ∧
    (∀ (A C : Sh) (c : C ⟶ A) (σ₀ : points.obj A ⟶ points.obj C), σ₀ ≫ points.map c = 𝟙 _ →
      ∃ s : A ⟶ sharpOver c, s ≫ sharpOverπ c = 𝟙 A) ∧
    (∀ (F : Sh) (S : Subobject F), neg (neg S) ≤ sharpSub S) ∧
    -- Axiom T fails, with positivity not `♯`-closed
    sharpSub posT ≠ posT ∧ AxiomT = ⊥ ∧ neg AxiomT = ⊤ ∧
    -- sharp choice, in every context
    (∀ (Γ A P : Sh) (p : A ⟶ Γ) (q : P ⟶ A), sharpChoice p q = ⊤) ∧
    -- full continuity
    precohesive.Continuity :=
  ⟨subterminal_eq_bot_or_top, fun F h => ⟨isInitial_of_isEmpty_points F h⟩, rdNull_iff_constant,
    fun _ S => crisp_em S, fun _ S => subobject_disc_eq S, fiveConditions, posT_eq,
    dense_positive, Dense_eq_top, fun h => h.dense, proper_positive, nonposT_eq_bot, barSub_B,
    uniformSub_B, AMP_eq_bot, not_AMP, FAN_eq_bot, not_FAN, fun _ _ f => unit_sharpRec f,
    fun _ _ c σ₀ hσ => crispInd_section c σ₀ hσ, fun _ S => negneg_le_sharp S,
    posT_not_sharp_closed, AxiomT_eq_bot, not_AxiomT, sharp_choice, fullContinuity⟩

end Chart

end PointlessEnd
