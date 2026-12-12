import ContinuityChoice

/-!
# Non-vacuity of the sharp-choice schema in the continuity model

`sharpChoice p q = ⊤` would be uninformative if the antecedent were always `⊥` or the consequent
always `⊤`. Neither is the case:

* for the family `P := A` (with `q = 𝟙`), the antecedent `Π x:A, ♯∥P x∥` is `⊤`;
* for the empty family over the point (`P := Δ∅`, `A := Γ := Δ1`), the consequent
  `♯∥Π x:A, ♯ P x∥` is not `⊤`.

These checks are adapted from the independent review of `ContinuityChoice`.
-/

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity RealContinuity.Stage
  InternalHeight ContinuityChoice

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

noncomputable section

namespace ContinuityChoiceNonVacuity

/-- For `P = A`, the antecedent is `⊤`. -/
theorem scAnte_id_eq_top {Γ A : Sh} (p : A ⟶ Γ) : scAnte p (𝟙 A) = ⊤ := by
  refine (eq_top_iff_smem _).mpr fun W γ => ?_
  rw [scAnte_eq, smem_forall]
  intro W' f t ht
  rw [smem_sharpSub]
  intro x
  rw [smem_exists_top_point]
  exact ⟨_, rfl⟩

/-- The empty sheaf `Δ∅`. -/
abbrev E0 : Sh := disc.obj PEmpty

/-- The terminal constant sheaf `Δ1`. -/
abbrev U1 : Sh := disc.obj PUnit

/-- The empty family over `Δ1`. -/
def q0 : E0 ⟶ U1 := disc.map (↾(fun e : PEmpty => PEmpty.elim e))

/-- The global point of `Δ1`. -/
def pt1 : Sec U1 point := (PUnit.unit : PUnit)

/-- For the empty family over the point, the consequent is not `⊤`. -/
theorem scCons_empty_ne_top : scCons (𝟙 U1) q0 ≠ ⊤ := by
  intro h
  have h1 := (eq_top_iff_smem _).mp h point pt1
  rw [scCons, scConsUnsharp, smem_sharpSub] at h1
  have h2 := h1 default
  rw [smem_exists_top_point] at h2
  obtain ⟨u, -⟩ := h2
  have v := u.2.val (𝟙 point) pt1 (Subsingleton.elim (α := PUnit) _ _)
  have w : point.X → PEmpty := (sharpOverφ q0).hom.app (op point) v
  exact PEmpty.elim (w default)

/-- So in that case the antecedent is not `⊤` either: the schema holds, but not because one side
is trivial. -/
theorem scAnte_empty_ne_top : scAnte (𝟙 U1) q0 ≠ ⊤ := fun h =>
  scCons_empty_ne_top (top_le_iff.mp (h ▸ scAnte_le_scCons (𝟙 U1) q0))

end ContinuityChoiceNonVacuity

#print axioms ContinuityChoiceNonVacuity.scAnte_id_eq_top
#print axioms ContinuityChoiceNonVacuity.scCons_empty_ne_top
#print axioms ContinuityChoiceNonVacuity.scAnte_empty_ne_top
