import ToposPort.PowerObjects
import ToposPort.ClassifierLogic
import ToposPort.SubobjectQuantification
import ToposPort.Elementary

/-!
# The internal object of two-sided Dedekind cuts (specification)

In an elementary topos `C` with an object `Q` and a strict order relation
`lt ⊆ Q × Q`, this file defines

* `IsGenCut lt L U` — the cut axioms for a pair of subobjects
  `L U ⊆ Q × Γ` at stage `Γ`, in Kripke–Joyal form: inhabitedness and
  existence are images, disjunction is union of subobjects, and roundedness,
  disjointness and locatedness are equalities and inequalities of subobjects;
* `cutObject lt ⊆ P Q × P Q` — the internal cut object, built from the
  universal pair of subsets (`ToposPort` power objects) with the internal
  connectives: images (mathlib's `Subobject.exists`), universal quantification
  (`ToposPort.subobjectForall`), Heyting implication
  (`ToposPort.ClassifierLogic.implication`), unions and intersections.

`CutBridge` states that generalized elements of `cutObject` at stage `X`
correspond exactly to generalized cuts at stage `X`. In a general topos its proof
needs Beck–Chevalley stability of images and of `subobjectForall` under pullback.
In the long-ray sheaf topos it is proved at every representable stage
(`Stage.cutBridge` in `RealObject`), from the explicit Kripke–Joyal description of
the connectives (`SheafLogic`); this is all that the identification of the real
object needs.

The model-specific statement — in the long-ray sheaf topos, with `Q = Δ ℚ`,
generalized cuts over a stage `U` correspond naturally to `C(U, ℝ)`, so that
`cutObject ≅ yℝ` — is proved in `ModelCuts` and `RealObject`.

The axioms follow TypeTopology's `DedekindReals.Type` (inhabited, rounded,
disjoint, located two-sided cuts), with one difference of form: disjointness is
stated as `¬ (q ∈ L ∧ q ∈ U)`, where TypeTopology states `p ∈ L ∧ q ∈ U → p < q`.
Given roundedness and a decidable order (as for `Δ ℚ`) the two are equivalent;
in the model the second form is proved for every generalized cut
(`Stage.GenCut.lt_of_mem` in `ModelCuts`). `ℚ → Prop` predicates are NOT used: the
subsets are subobjects in `C`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

namespace RealContinuity.Cuts

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
  [HasFiniteLimits C] [HasSubobjectClassifier C] [HasImages C] [HasBinaryCoproducts C]
  [HasInitial C] [InitialMonoClass C]

variable {Q : C} (lt : Subobject (Q ⊗ Q))

/-! ### Variables and substitutions

Contexts are `Q ⊗ Γ` (one rational variable `q`) and `Q ⊗ (Q ⊗ Γ)` (two rational
variables `q`, `r`). -/

/-- `(q, r, γ) ↦ (q, γ)`. -/
def keepFirst (Γ : C) : Q ⊗ (Q ⊗ Γ) ⟶ Q ⊗ Γ := Q ◁ snd Q Γ

/-- `(q, r, γ) ↦ (r, γ)`. -/
def keepSecond (Γ : C) : Q ⊗ (Q ⊗ Γ) ⟶ Q ⊗ Γ := snd Q (Q ⊗ Γ)

/-- `(q, r, γ) ↦ (q, r)`. -/
def pairQR (Γ : C) : Q ⊗ (Q ⊗ Γ) ⟶ Q ⊗ Q := Q ◁ fst Q Γ

/-- `(q, r, γ) ↦ (r, q)`. -/
def pairRQ (Γ : C) : Q ⊗ (Q ⊗ Γ) ⟶ Q ⊗ Q := lift (snd Q (Q ⊗ Γ) ≫ fst Q Γ) (fst Q (Q ⊗ Γ))

/-- `(q, γ) ↦ γ`. -/
def dropQ (Γ : C) : Q ⊗ Γ ⟶ Γ := snd Q Γ

/-- `(q, r, γ) ↦ γ`. -/
def dropQQ (Γ : C) : Q ⊗ (Q ⊗ Γ) ⟶ Γ := snd Q (Q ⊗ Γ) ≫ snd Q Γ

/-! ### Generalized cuts (Kripke–Joyal form) -/

/-- `L, U ⊆ Q × Γ` form a two-sided Dedekind cut at stage `Γ`. -/
structure IsGenCut {Γ : C} (L U : Subobject (Q ⊗ Γ)) : Prop where
  /-- `∃ q, q ∈ L` -/
  inhabitedL : (Subobject.exists (dropQ (Q := Q) Γ)).obj L = ⊤
  /-- `∃ r, r ∈ U` -/
  inhabitedU : (Subobject.exists (dropQ (Q := Q) Γ)).obj U = ⊤
  /-- `q ∈ L ↔ ∃ r, q < r ∧ r ∈ L` -/
  roundedL : L = (Subobject.exists (keepFirst Γ)).obj
    ((Subobject.pullback (pairQR Γ)).obj lt ⊓ (Subobject.pullback (keepSecond Γ)).obj L)
  /-- `q ∈ U ↔ ∃ r, r < q ∧ r ∈ U` -/
  roundedU : U = (Subobject.exists (keepFirst Γ)).obj
    ((Subobject.pullback (pairRQ Γ)).obj lt ⊓ (Subobject.pullback (keepSecond Γ)).obj U)
  /-- `¬ (q ∈ L ∧ q ∈ U)` -/
  disjoint : L ⊓ U = ⊥
  /-- `q < r → q ∈ L ∨ r ∈ U` -/
  located : (Subobject.pullback (pairQR Γ)).obj lt ≤
    (Subobject.pullback (keepFirst Γ)).obj L ⊔ (Subobject.pullback (keepSecond Γ)).obj U

/-! ### The internal cut object -/

/-- The two-sided context `P Q × P Q`. -/
abbrev cutContext (Q : C) : C := ToposPort.powerObject Q ⊗ ToposPort.powerObject Q

/-- The universal lower subset `{(q, L, U) | q ∈ L}`. -/
def univL (Q : C) : Subobject (Q ⊗ cutContext Q) :=
  ToposPort.powerHomEquiv Q (cutContext Q) (fst _ _)

/-- The universal upper subset `{(q, L, U) | q ∈ U}`. -/
def univU (Q : C) : Subobject (Q ⊗ cutContext Q) :=
  ToposPort.powerHomEquiv Q (cutContext Q) (snd _ _)

/-- Universal quantification along a map of an elementary topos. -/
def forallAlong {X Y : C} (f : X ⟶ Y) : Subobject X → Subobject Y :=
  letI := ToposPort.elementaryTopos_pullback_isLeftAdjoint f
  (ToposPort.subobjectForall f).obj

/-- Internal biconditional of subobjects. -/
def iff' {X : C} (A B : Subobject X) : Subobject X :=
  ToposPort.ClassifierLogic.implication A B ⊓ ToposPort.ClassifierLogic.implication B A

/-- The internal truth value, at `P Q × P Q`, of "`(L, U)` is a two-sided cut". -/
def cutObject : Subobject (cutContext Q) :=
  let Γ := cutContext Q
  let L := univL Q
  let U := univU Q
  (Subobject.exists (dropQ (Q := Q) Γ)).obj L ⊓
  (Subobject.exists (dropQ (Q := Q) Γ)).obj U ⊓
  forallAlong (dropQ (Q := Q) Γ) (iff' L ((Subobject.exists (keepFirst Γ)).obj
    ((Subobject.pullback (pairQR Γ)).obj lt ⊓ (Subobject.pullback (keepSecond Γ)).obj L))) ⊓
  forallAlong (dropQ (Q := Q) Γ) (iff' U ((Subobject.exists (keepFirst Γ)).obj
    ((Subobject.pullback (pairRQ Γ)).obj lt ⊓ (Subobject.pullback (keepSecond Γ)).obj U))) ⊓
  forallAlong (dropQ (Q := Q) Γ) (ToposPort.ClassifierLogic.implication (L ⊓ U) ⊥) ⊓
  forallAlong (dropQQ (Q := Q) Γ) (ToposPort.ClassifierLogic.implication
    ((Subobject.pullback (pairQR Γ)).obj lt)
    ((Subobject.pullback (keepFirst Γ)).obj L ⊔ (Subobject.pullback (keepSecond Γ)).obj U))

/-- **The cut bridge (statement).** A generalized element `x` of
`P Q × P Q` factors through the internal cut object exactly when the pair of
subsets it names is a generalized cut at stage `X`. -/
def CutBridge : Prop :=
  ∀ {X : C} (x : X ⟶ cutContext Q),
    (cutObject lt).Factors x ↔
      IsGenCut lt ((Subobject.pullback (Q ◁ x)).obj (univL Q))
        ((Subobject.pullback (Q ◁ x)).obj (univU Q))

omit [HasImages C] [HasBinaryCoproducts C] [HasInitial C] [InitialMonoClass C] in
/-- The pair of subsets named by a generalized element is the pullback of the
universal pair (naturality of the power-object correspondence). -/
theorem univL_pullback {X : C} (x : X ⟶ cutContext Q) :
    (Subobject.pullback (Q ◁ x)).obj (univL Q) =
      ToposPort.powerHomEquiv Q X (x ≫ fst _ _) := by
  rw [univL, ToposPort.powerHomEquiv_natural]

omit [HasImages C] [HasBinaryCoproducts C] [HasInitial C] [InitialMonoClass C] in
theorem univU_pullback {X : C} (x : X ⟶ cutContext Q) :
    (Subobject.pullback (Q ◁ x)).obj (univU Q) =
      ToposPort.powerHomEquiv Q X (x ≫ snd _ _) := by
  rw [univU, ToposPort.powerHomEquiv_natural]

end RealContinuity.Cuts
