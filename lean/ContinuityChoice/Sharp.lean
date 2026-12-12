import RealContinuity
import InternalHeight

/-!
# The codiscrete modality `♯ = ∇Γ` in the continuity model

The continuity countermodel `E = Sh(Stage, topology; Type)` of `RealContinuity` has the explicit
adjunction `Γ ⊣ ∇`, where a section of `∇K` at a stage `W` is a function from the points of `W`
to `K`, and the unit `F ⟶ ∇ΓF` sends a section to its restrictions along the points
`pointAt x : point ⟶ W`.

* **Point arrows.** Every covering sieve contains every point arrow `pointAt x`
  (`pointAt_mem`): covering families are point-surjective.
* **`♯` on subobjects.** For `S ⊆ F`, `♯S` is the pullback along the unit `F ⟶ ∇ΓF` of the image
  of `∇ΓS ⟶ ∇ΓF` (`sharpSub`). Its sections are those whose restrictions to all points lie in
  `S` (`smem_sharpSub`). It is monotone, inflationary, idempotent and stable under pullback.
  Since every stage has a point, `♯S = ¬¬S` (`sharpSub_eq_negneg`); in particular `¬¬S ≤ ♯S`
  (`negneg_le_sharp`).
* **The `Sharp-Modality` interface**, realized by `♯ = ∇Γ`: unit, recursion for closed types
  (`sharpRec`, `unit_sharpRec`) and crisp induction (`sharpCrispInd`, `sharpCrispInd_over`).
  Recursion and crisp induction in a context are in `ContinuityChoice.SharpChoice`.

The definitions are those of `PointlessEnd.Principles`, transported to the site of stages.
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite MonoidalCategory RealContinuity
  RealContinuity.Stage InternalHeight

namespace ContinuityChoice

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-! ### Point arrows and covering sieves -/

/-- Every map from the point is `pointAt` of its value. -/
theorem eq_pointAt {W : Stage} (z : point ⟶ W) : z = pointAt (z default) :=
  hom_ext fun y => by rw [Subsingleton.elim y default]; rfl

/-- **Covering sieves contain every point arrow**: covering families are point-surjective. -/
theorem pointAt_mem {W : Stage} {R : Sieve W} (hR : R ∈ topology W) (x : W.X) :
    R (pointAt x) := by
  obtain ⟨V, h, hRh, -, v, hv⟩ := (mem_topology.mp hR) x
  have e : pointAt v ≫ h = pointAt x := by rw [pointAt_comp, hv]
  rw [← e]
  exact R.downward_closed hRh _

/-! ### Negation, by sections -/

/-- Internal negation (`InternalHeight.neg`), by sections. -/
theorem smem_neg {F : Sh} (S : Subobject F) {V : Stage} (s : Sec F V) :
    smem (neg S) V s ↔ ∀ ⦃W⦄ (k : W ⟶ V), ¬ smem S W (res F k s) := by
  rw [smem_implication]
  exact forall₂_congr fun W k => ⟨fun h hS => smem_bot _ (h hS), fun h hS => absurd hS h⟩

/-! ### The codiscrete modality on subobjects -/

/-- **`♯S`**, for a subobject `S ⊆ F`: the pullback along the unit `F ⟶ ∇ΓF` of the image of
`∇ΓS ⟶ ∇ΓF`. -/
def sharpSub {F : Sh} (S : Subobject F) : Subobject F :=
  (Subobject.pullback (adjPointsCodisc.unit.app F)).obj
    ((Subobject.exists (codisc.map (points.map S.arrow))).obj ⊤)

/-- **Sections of `♯S`**: all restrictions to points lie in `S`. -/
theorem smem_sharpSub {F : Sh} (S : Subobject F) {W : Stage} (s : Sec F W) :
    smem (sharpSub S) W s ↔ ∀ x : W.X, smem S point (res F (pointAt x) s) := by
  rw [sharpSub, smem_pullback, smem_exists]
  constructor
  · rintro ⟨R, hR, hP⟩ x
    obtain ⟨v, -, hv⟩ := hP (pointAt x) (pointAt_mem hR x)
    have := congrFun hv default
    exact ⟨_, this⟩
  · intro H
    choose v hv using H
    refine ⟨⊤, topology.top_mem _, fun W' k _ => ⟨fun y => v (k y), smem_top _, ?_⟩⟩
    funext y
    exact hv (k y)

theorem sharpSub_mono {F : Sh} {S T : Subobject F} (h : S ≤ T) : sharpSub S ≤ sharpSub T :=
  le_iff_smem.mpr fun W s hs => by
    rw [smem_sharpSub] at hs ⊢
    exact fun x => le_iff_smem.mp h _ _ (hs x)

theorem le_sharpSub {F : Sh} (S : Subobject F) : S ≤ sharpSub S :=
  le_iff_smem.mpr fun _ s hs => (smem_sharpSub S s).mpr fun x => smem_restrict S (pointAt x) s hs

/-- **`¬¬S ≤ ♯S`**: double negation is detected at points. -/
theorem negneg_le_sharp {F : Sh} (S : Subobject F) : neg (neg S) ≤ sharpSub S := by
  refine le_iff_smem.mpr fun W s hs => (smem_sharpSub S s).mpr fun x => ?_
  have h1 := smem_restrict _ (pointAt x) s hs
  rw [smem_neg] at h1
  by_contra hno
  apply h1 (𝟙 point)
  rw [smem_neg]
  intro V k hk
  obtain ⟨v⟩ := (inferInstance : Nonempty V.X)
  have := smem_restrict S (pointAt v) _ hk
  rw [← res_comp, ← res_comp, toPoint_eq ((pointAt v ≫ k) ≫ 𝟙 point), toPoint_point,
    res_id] at this
  exact hno this

/-- **`♯S ≤ ¬¬S`**: a section whose points all lie in `S` is nowhere outside `S`, since every
stage has a point. -/
theorem sharpSub_le_negneg {F : Sh} (S : Subobject F) : sharpSub S ≤ neg (neg S) := by
  refine le_iff_smem.mpr fun W s hs => ?_
  rw [smem_sharpSub] at hs
  rw [smem_neg]
  intro W' k hk
  rw [smem_neg] at hk
  obtain ⟨z⟩ := (inferInstance : Nonempty W'.X)
  apply hk (pointAt z)
  rw [← res_comp, pointAt_comp]
  exact hs (k z)

/-- **In this model `♯ = ¬¬` on subobjects.** -/
theorem sharpSub_eq_negneg {F : Sh} (S : Subobject F) : sharpSub S = neg (neg S) :=
  le_antisymm (sharpSub_le_negneg S) (negneg_le_sharp S)

/-- `♯` commutes with pulling back along maps of sheaves. -/
theorem pullback_sharpSub {F F' : Sh} (φ : F' ⟶ F) (S : Subobject F) :
    (Subobject.pullback φ).obj (sharpSub S) = sharpSub ((Subobject.pullback φ).obj S) :=
  ext_smem fun W s => by
    rw [smem_pullback, smem_sharpSub, smem_sharpSub]
    refine forall_congr' fun x => ?_
    rw [smem_pullback, res_hom]

/-- `♯` is idempotent on subobjects. -/
theorem sharpSub_sharpSub {F : Sh} (S : Subobject F) : sharpSub (sharpSub S) = sharpSub S :=
  ext_smem fun W s => by
    rw [smem_sharpSub, smem_sharpSub]
    refine forall_congr' fun x => ?_
    rw [smem_sharpSub]
    refine ⟨fun h => ?_, fun h y => ?_⟩
    · have := h default
      rwa [← res_comp, pointAt_comp, pointAt_apply] at this
    · rwa [← res_comp, pointAt_comp, pointAt_apply]

/-! ### The `Sharp-Modality` interface, realized by `∇Γ` -/

/-- `♯A = ∇ΓA`. -/
abbrev sharpObj (A : Sh) : Sh := codisc.obj (points.obj A)

/-- The unit `A ⟶ ♯A`. -/
abbrev sharpUnit (A : Sh) : A ⟶ sharpObj A := adjPointsCodisc.unit.app A

/-- **Recursion**, for closed types: `(A ⟶ ♯B) → (♯A ⟶ ♯B)`. -/
def sharpRec {A B : Sh} (f : A ⟶ sharpObj B) : sharpObj A ⟶ sharpObj B :=
  codisc.map ((adjPointsCodisc.homEquiv A (points.obj B)).symm f)

theorem unit_sharpRec {A B : Sh} (f : A ⟶ sharpObj B) : sharpUnit A ≫ sharpRec f = f := by
  rw [sharpRec, ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

/-- **Crisp induction**: a choice of global points of `C` over the global points of `A` (the
crisp elements) gives a section of `♯_A C → A`, that is, a map `A ⟶ ♯C` over the unit. -/
def sharpCrispInd {A C : Sh} (σ₀ : points.obj A ⟶ points.obj C) : A ⟶ sharpObj C :=
  adjPointsCodisc.homEquiv A (points.obj C) σ₀

theorem sharpCrispInd_over {A C : Sh} (c : C ⟶ A) (σ₀ : points.obj A ⟶ points.obj C)
    (hσ : σ₀ ≫ points.map c = 𝟙 _) :
    sharpCrispInd σ₀ ≫ codisc.map (points.map c) = sharpUnit A := by
  rw [sharpCrispInd, Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp, hσ,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- At the crisp points, crisp induction returns the chosen elements. -/
theorem sharpCrispInd_points {A C : Sh} (σ₀ : points.obj A ⟶ points.obj C) :
    (adjPointsCodisc.homEquiv A (points.obj C)).symm (sharpCrispInd σ₀) = σ₀ :=
  Equiv.symm_apply_apply _ _

end ContinuityChoice
