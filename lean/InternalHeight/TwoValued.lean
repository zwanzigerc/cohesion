import InternalHeight.Quotient

/-!
# Two-valuedness of the continuity model

Every stage of the continuity model is nonempty, so a section of any sheaf over a stage
restricts along a point of the stage to a global section. Hence every subterminal is `⊥` or `⊤`
(`subterminal_eq_bot_or_top`), and a sheaf without global points is initial
(`isInitial_of_isEmpty_points`). This reduces the closed statements of the continuity readings
to external ones, as in the pointless-end model.
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite MonoidalCategory RealContinuity
  RealContinuity.Stage

namespace InternalHeight

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-- Global sections, by restriction along a point. -/
theorem exists_global_of_smem {F : Sh} {S : Subobject F} {W : Stage} {s : Sec F W}
    (h : smem S W s) : ∃ g : Sec F point, smem S point g := by
  obtain ⟨w⟩ := (inferInstance : Nonempty W.X)
  exact ⟨res F (pointAt w) s, smem_restrict S (pointAt w) s h⟩

theorem exists_global_of_ne_bot {F : Sh} {S : Subobject F} (h : S ≠ ⊥) :
    ∃ g : Sec F point, smem S point g := by
  by_contra hno
  apply h
  refine (eq_bot_iff_smem S).mpr fun W s hs => hno ?_
  exact exists_global_of_smem hs

instance (W : Stage) : Subsingleton ((𝟙_ Sh).obj.obj (op W)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- **Two-valuedness**: every subterminal is `⊥` or `⊤`. -/
theorem subterminal_eq_bot_or_top (S : Subobject (𝟙_ Sh)) : S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  · right
    obtain ⟨g, hg⟩ := exists_global_of_ne_bot h
    refine (eq_top_iff_smem S).mpr fun W s => ?_
    have := smem_restrict S (toPoint W) g hg
    rwa [Subsingleton.elim (res _ (toPoint W) g) s] at this

/-- **A sheaf without global sections is initial.** -/
def isInitial_of_isEmpty_points (F : Sh) (h : IsEmpty (Sec F point)) : IsInitial F := by
  have hW : ∀ W : Stage, IsEmpty (Sec F W) := fun W => ⟨fun s => by
    obtain ⟨w⟩ := (inferInstance : Nonempty W.X)
    exact h.false (res F (pointAt w) s)⟩
  exact IsInitial.ofUniqueHom
    (fun G => ObjectProperty.homMk {
      app := fun W => ↾fun s => ((hW W.unop).false s).elim
      naturality := fun W W' k => by
        ext s
        exact ((hW W.unop).false s).elim })
    (fun G φ => by
      apply ObjectProperty.hom_ext
      ext W s
      exact ((hW W.unop).false s).elim)

end InternalHeight
