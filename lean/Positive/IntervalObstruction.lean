import ToposPort.Heyting
import ToposPort.Extensive
import Mathlib.CategoryTheory.Subobject.Limits
import ToposPort.DoublePushout

/-!
# The interval obstruction behind the Boolean-base reduction

The quotient's two vertices agree exactly on the gluing subobject. If chosen
lifts are each locally either the indicated vertex or over that subobject,
disjointness of the vertices makes the gluing subobject complemented.

The covering assumptions are explicit in this intermediate result; constructing
those covers from the interval pushout is a separate remaining step.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace Positive.IntervalObstruction

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

/-- With a subobject classifier, the two vertices of `B ⨿[Q] B` have equalizer
`Q`. This uses the regularity of the monomorphism and does not assume adhesivity. -/
def quotientVertices_equalizer [HasSubobjectClassifier C] {Q B : C}
    (m : Q ⟶ B) [Mono m] [HasPushout m m] :
    IsLimit (Fork.ofι m (pushout.condition (f := m) (g := m))) :=
  (ToposPort.doublePushout_isPullback_of_classifier m
    (IsPushout.of_hasPushout m m)).isLimitFork

/-- Restricting to a subobject contained in an equalizer makes the two maps agree. -/
theorem restriction_eq {X Y : C} (f g : X ⟶ Y) (R : Subobject X)
    (h : R ≤ equalizerSubobject f g) : R.arrow ≫ f = R.arrow ≫ g := by
  rw [← Subobject.ofLE_arrow h, Category.assoc, Category.assoc,
    equalizerSubobject_arrow_comp]

variable [HasInitial C] [InitialMonoClass C] [HasImages C]
  [HasBinaryCoproducts C] [HasSubobjectClassifier C]

/-- The actual complementary subobject is the locus where both lifts are their
prescribed vertices. The hypotheses are categorical, hence hold under arbitrary
interpretation of generalized elements. -/
theorem complemented_of_lift_cover {B K H : C} (Q : Subobject B)
    (k₀ k₁ : B ⟶ K) (v₀ v₁ : B ⟶ H) (s : K ⟶ H)
    (hQ : Q.arrow ≫ k₀ = Q.arrow ≫ k₁)
    (disjoint : IsPullback (initial.to B) (initial.to B) v₀ v₁)
    (cover₀ : Q ⊔ equalizerSubobject (k₀ ≫ s) v₀ = ⊤)
    (cover₁ : Q ⊔ equalizerSubobject (k₁ ≫ s) v₁ = ⊤) :
    IsCompl Q (equalizerSubobject (k₀ ≫ s) v₀ ⊓
      equalizerSubobject (k₁ ≫ s) v₁) := by
  let := ToposPort.subobjectHeytingAlgebra B
  let R₀ := equalizerSubobject (k₀ ≫ s) v₀
  let R₁ := equalizerSubobject (k₁ ≫ s) v₁
  let R := Q ⊓ (R₀ ⊓ R₁)
  have hR₀ : R.arrow ≫ (k₀ ≫ s) = R.arrow ≫ v₀ :=
    restriction_eq _ _ R (inf_le_right.trans inf_le_left)
  have hR₁ : R.arrow ≫ (k₁ ≫ s) = R.arrow ≫ v₁ :=
    restriction_eq _ _ R (inf_le_right.trans inf_le_right)
  have hRQ : R.arrow ≫ k₀ = R.arrow ≫ k₁ := by
    rw [← Subobject.ofLE_arrow (show R ≤ Q from inf_le_left),
      Category.assoc, Category.assoc, hQ]
  have heq : R.arrow ≫ v₀ = R.arrow ≫ v₁ := by
    rw [← hR₀, ← hR₁, ← Category.assoc, ← Category.assoc, hRQ]
  have hbot : R ≤ ⊥ := by
    rw [Subobject.bot_eq_initial_to]
    exact Subobject.le_mk_of_comm (disjoint.lift R.arrow R.arrow heq)
      (disjoint.lift_fst _ _ _)
  refine ⟨disjoint_iff_inf_le.mpr hbot, codisjoint_iff_le_sup.mpr ?_⟩
  rw [sup_inf_left, cover₀, cover₁, inf_top_eq]

/-- In particular the gluing subobject is complemented. -/
theorem isComplemented_of_lift_cover {B K H : C} (Q : Subobject B)
    (k₀ k₁ : B ⟶ K) (v₀ v₁ : B ⟶ H) (s : K ⟶ H)
    (hQ : Q.arrow ≫ k₀ = Q.arrow ≫ k₁)
    (disjoint : IsPullback (initial.to B) (initial.to B) v₀ v₁)
    (cover₀ : Q ⊔ equalizerSubobject (k₀ ≫ s) v₀ = ⊤)
    (cover₁ : Q ⊔ equalizerSubobject (k₁ ≫ s) v₁ = ⊤) : IsComplemented Q :=
  ⟨_, complemented_of_lift_cover Q k₀ k₁ v₀ v₁ s hQ disjoint cover₀ cover₁⟩

end Positive.IntervalObstruction
