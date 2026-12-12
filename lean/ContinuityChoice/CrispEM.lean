import ContinuityChoice.Sharp

/-!
# Crisp excluded middle in the continuity model

Every stage is nonempty, and restriction in a constant sheaf `ΔK` is the identity. So membership
of an element `k : K` in a subobject `S ⊆ ΔK` does not depend on the stage (`smem_disc_iff`), and
every subobject of `ΔK` is `Δ` of a subset of `K` (`subobject_disc_eq`). Hence it is
complemented: `S ⊔ ¬S = ⊤` (`crisp_em`) and `S ⊓ ¬S = ⊥` (`crisp_em_inf`).

This is the reading of crisp excluded middle: a crisp proposition in a crisp context `ΔK` is a
subobject of `ΔK`. The proofs are those of `PointlessEnd.Subobjects`, on the site of stages.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity RealContinuity.Stage
  InternalHeight

namespace ContinuityChoice

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-- **Subobjects of a constant sheaf are subsets of the base**: membership of an element is
independent of the stage. -/
theorem smem_disc_iff {K : Type} (S : Subobject (disc.obj K)) {W : Stage} (k : K) :
    smem S W k ↔ smem S point k := by
  constructor
  · intro h
    obtain ⟨w⟩ := (inferInstance : Nonempty W.X)
    exact smem_restrict S (pointAt w) k h
  · intro h
    exact smem_restrict S (toPoint W) k h

/-- The subset of the base named by a subobject of `ΔK`. -/
def baseSubset {K : Type} (S : Subobject (disc.obj K)) : Set K := {k | smem S point k}

theorem isLocalPred_mem {K : Type} (A : Set K) :
    IsLocalPred (F := disc.obj K) fun _ k => k ∈ A where
  restrict := fun _ _ _ _ h => h
  loc := fun V k ⟨R, hR, h⟩ => by
    obtain ⟨W, f, hf⟩ := cover_nonempty hR
    exact h f hf

/-- `Δ` of a subset, as a subobject of `ΔK`. -/
def discSub {K : Type} (A : Set K) : Subobject (disc.obj K) := ofPred _ (isLocalPred_mem A)

/-- **Every subobject of `ΔK` is `Δ` of a subset.** -/
theorem subobject_disc_eq {K : Type} (S : Subobject (disc.obj K)) :
    S = discSub (baseSubset S) :=
  eq_ofPred _ fun _ k => smem_disc_iff S k

/-- **Crisp excluded middle**: subobjects of constant sheaves are complemented. -/
theorem crisp_em {K : Type} (S : Subobject (disc.obj K)) : S ⊔ neg S = ⊤ := by
  refine (eq_top_iff_smem _).mpr fun W k => ?_
  by_cases h : smem S point (k : K)
  · exact le_iff_smem.mp le_sup_left W k ((smem_disc_iff S (W := W) k).mpr h)
  · refine le_iff_smem.mp le_sup_right W k ((smem_neg S k).mpr fun W' f hS => h ?_)
    exact (smem_disc_iff S (W := W') (k : K)).mp hS

theorem crisp_em_inf {K : Type} (S : Subobject (disc.obj K)) : S ⊓ neg S = ⊥ := by
  refine (eq_bot_iff_smem _).mpr fun W k h => ?_
  rw [smem_inf, smem_neg] at h
  exact h.2 (𝟙 W) (by rw [res_id]; exact h.1)

end ContinuityChoice
