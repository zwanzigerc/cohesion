import PointlessEnd.Witness
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# `Δ` preserves exponentials, and the crisp Cantor space

`Π` preserves binary products and `Δ` is fully faithful, so by Frobenius reciprocity `Δ`
preserves exponentials (mathlib's `cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts`).

In particular the object `Cantor = Δ(ℕ → Bool)`, over which the bar and fan readings quantify,
is the internal function type `Δℕ → ΔBool` that interprets the Agda type `ℕ → 𝟚`
(`cantorIso`), and the comparison isomorphisms match internal evaluation with `Δ` of external
evaluation (`discExpIso_ev`).

The exponentials of sheaves are taken for the monoidal structure of the chosen finite products
(`expSh`, `evSh`), as in `RealContinuity.Instances`.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed RealContinuity

namespace PointlessEnd

namespace Chart

instance : disc.Full := discFullyFaithful.full

instance : disc.Faithful := discFullyFaithful.faithful

/-- **`Δ` preserves exponentials.** -/
instance discMonoidalClosed : MonoidalClosedFunctor disc :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts disc adjPiecesDisc

/-- Exponentials of sheaves, for the monoidal structure of the chosen finite products. -/
abbrev expSh (A : Sh) : Sh ⥤ Sh :=
  @ihom Sh _ SemiCartesianMonoidalCategory.toMonoidalCategory A
    (@MonoidalClosed.closed Sh _ SemiCartesianMonoidalCategory.toMonoidalCategory
      (sheafMonoidalClosed topology) A)

/-- Evaluation for `expSh`. -/
abbrev evSh (A : Sh) : expSh A ⋙ tensorLeft A ⟶ 𝟭 Sh :=
  @ihom.ev Sh _ SemiCartesianMonoidalCategory.toMonoidalCategory A
    (@MonoidalClosed.closed Sh _ SemiCartesianMonoidalCategory.toMonoidalCategory
      (sheafMonoidalClosed topology) A)

/-- **`Δ(B^A) ≅ (ΔB)^(ΔA)`.** -/
def discExpIso (A B : Type) : disc.obj ((ihom A).obj B) ≅ (expSh (disc.obj A)).obj (disc.obj B) :=
  asIso ((expComparison disc A).natTrans.app B)

/-- The comparison matches internal evaluation with `Δ` of external evaluation. -/
theorem discExpIso_ev (A B : Type) :
    disc.obj A ◁ (discExpIso A B).hom ≫ (evSh (disc.obj A)).app (disc.obj B) =
      inv (CartesianMonoidalCategory.prodComparison disc A ((ihom A).obj B)) ≫
        disc.map ((ihom.ev A).app B) :=
  expComparison_ev disc A B

/-- **`Cantor = Δ(ℕ → Bool) ≅ (ΔBool)^(Δℕ)`**: the crisp Cantor space is the internal type
`ℕ → 𝟚`. -/
def cantorIso : Cantor ≅ (expSh Nats).obj (disc.obj Bool) :=
  disc.mapIso (Equiv.toIso TypeCat.homEquiv.symm) ≪≫ discExpIso ℕ Bool

end Chart

end PointlessEnd
