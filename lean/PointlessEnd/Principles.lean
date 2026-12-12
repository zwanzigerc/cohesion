import PointlessEnd.FanTheorem

/-!
# Analytic Markov, positivity stability, `♯`, and Axiom T

**Analytic Markov** (`AMP`, TypeTopology form `∀ r : ℝ, ¬ (r ≤ 0) → 0 < r`) and the
**stability of positivity** (`PosStable`, `∀ r, ¬¬ (0 < r) → 0 < r`) are closed propositions,
built with the internal `∀` over `R_D`. Both are `⊥` (`AMP_eq_bot`, `PosStable_eq_bot`),
so their negations are valid: instantiate at the generic point `t` of `X`, where
`¬(t ≤ 0)` and `¬¬(0 < t)` hold everywhere but `0 < t` holds only on the collar.

The internal **Dense** and **Proper** statements of the dense positive family hold
(`Dense_eq_top`, `proper_positive`).

**`♯`.** For a subobject `S` of a sheaf `F`, `♯S` is the pullback along the unit
`F ⟶ ∇ΓF` of the image of `∇ΓS ⟶ ∇ΓF` (`sharpSub`): the relative codiscrete modality. Its
sections are those whose restrictions to all points lie in `S` (`smem_sharpSub`).
The interface `Sharp-Modality` of the Agda development is realized by `♯ = ∇Γ`: unit, recursion
(`sharpRec`, `unit_sharpRec`), and crisp induction (`sharpCrispInd`). In this model
`¬¬S ≤ ♯S` (`negneg_le_sharp`), the semantic content of `¬¬-gives-♯`.

**Axiom T** (`AxiomT`, `∀ r : R_D, ♯(0 < r) → 0 < r`, codiscreteness of positivity) is `⊥`
(`AxiomT_eq_bot`): positivity is not `♯`-closed, as `♯[0 < t] = ⊤` (all points of `X` are
positive) while `[0 < t] ≠ ⊤`.
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory RealContinuity

namespace PointlessEnd

namespace Chart

/-! ### Pulling back along `t` -/

theorem res_t {W W' : Chart} (k : W' ⟶ W) (f : W ⟶ Xc) :
    res RD k (t.hom.app (op W) f) = t.hom.app (op W') (k ≫ f) :=
  (res_hom t k f).symm

theorem smem_ltZero_t {W : Chart} (f : W ⟶ Xc) : smem ltZero W (t.hom.app (op W) f) ↔ f u = ⊤ := by
  rw [← smem_posT, posT, smem_pullback]

theorem smem_leZero_t {W : Chart} (f : W ⟶ Xc) : ¬ smem leZero W (t.hom.app (op W) f) := by
  intro h
  have : smem nonposT W f := by rw [nonposT, smem_pullback]; exact h
  rw [nonposT_eq_bot] at this
  exact smem_bot _ this

/-! ### Analytic Markov and stability of positivity -/

/-- `¬(r ≤ 0) ⇒ 0 < r`. -/
def ampBody : Subobject RD := ToposPort.ClassifierLogic.implication (neg leZero) ltZero

/-- **The analytic Markov principle**, `∀ r : R_D, ¬(r ≤ 0) → 0 < r`. -/
def AMP : Subobject (𝟙_ Sh) := Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit RD) ampBody

/-- `¬¬(0 < r) ⇒ 0 < r`. -/
def stableBody : Subobject RD := ToposPort.ClassifierLogic.implication (neg (neg ltZero)) ltZero

/-- **Stability of positivity**, `∀ r : R_D, ¬¬(0 < r) → 0 < r`. -/
def PosStable : Subobject (𝟙_ Sh) :=
  Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit RD) stableBody

/-- At the generic point of `X`, a valid body would make the collar `⊤`. -/
theorem refute_at_generic {φ : Subobject RD} (hφ : ∀ {W : Chart} (f : W ⟶ Xc),
      smem φ W (t.hom.app (op W) f) → f u = ⊤) :
    Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit RD) φ = ⊥ := by
  rcases subterminal_eq_bot_or_top (Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit RD) φ)
    with h | h
  · exact h
  · exfalso
    have hs : smem (Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit RD) φ) Xc
        (PUnit.unit : (𝟙_ Sh).obj.obj (op Xc)) := by rw [h]; exact smem_top _
    rw [smem_forall] at hs
    exact u_ne_top (hφ (𝟙 Xc) (hs (𝟙 Xc) (t.hom.app (op Xc) (𝟙 Xc)) (Subsingleton.elim _ _)))

/-- **`AMP = ⊥`.** -/
theorem AMP_eq_bot : AMP = ⊥ := by
  refine refute_at_generic fun f h => ?_
  rw [ampBody, smem_implication] at h
  have h1 := h (𝟙 _)
  rw [res_id] at h1
  refine (smem_ltZero_t f).mp (h1 ((smem_neg _ _).mpr fun W' k hk => ?_))
  rw [res_t] at hk
  exact smem_leZero_t _ hk

/-- **`¬AMP` is valid.** -/
theorem not_AMP : neg AMP = ⊤ := by rw [AMP_eq_bot, neg_bot_eq_top]

/-- `¬¬(0 < t x)` holds at every section of `X`. -/
theorem smem_negneg_ltZero_t {W : Chart} (f : W ⟶ Xc) :
    smem (neg (neg ltZero)) W (t.hom.app (op W) f) := by
  rw [smem_neg]
  intro W' k hk
  rw [smem_neg] at hk
  obtain ⟨p⟩ := nonempty_point W'
  apply hk p
  rw [res_t, res_t, smem_ltZero_t]
  exact point_mem_collar _

/-- **`PosStable = ⊥`.** -/
theorem PosStable_eq_bot : PosStable = ⊥ := by
  refine refute_at_generic fun f h => ?_
  rw [stableBody, smem_implication] at h
  have h1 := h (𝟙 _)
  rw [res_id] at h1
  exact (smem_ltZero_t f).mp (h1 (smem_negneg_ltZero_t f))

theorem not_PosStable : neg PosStable = ⊤ := by rw [PosStable_eq_bot, neg_bot_eq_top]

/-! ### The dense positive family, internally -/

/-- **`Dense(t) = ∀ x : X, ¬¬(0 < t x)`.** -/
def Dense : Subobject (𝟙_ Sh) :=
  Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit X) (neg (neg posT))

theorem Dense_eq_top : Dense = ⊤ :=
  (eq_top_iff_smem _).mpr fun W s => by
    rw [Dense, smem_forall]
    intro W' k x _
    rw [dense_positive]
    exact smem_top _

/-! ### The codiscrete modality `♯` -/

/-- **`♯S`**, for a subobject `S ⊆ F`: the pullback along the unit `F ⟶ ∇ΓF` of the image of
`∇ΓS ⟶ ∇ΓF`. -/
def sharpSub {F : Sh} (S : Subobject F) : Subobject F :=
  (Subobject.pullback (adjPointsCodisc.unit.app F)).obj
    ((Subobject.exists (codisc.map (points.map S.arrow))).obj ⊤)

/-- **Sections of `♯S`**: all restrictions to points lie in `S`. -/
theorem smem_sharpSub {F : Sh} (S : Subobject F) {W : Chart} (s : Sec F W) :
    smem (sharpSub S) W s ↔ ∀ p : pt ⟶ W, smem S pt (res F p s) := by
  rw [sharpSub, smem_pullback, smem_exists]
  constructor
  · rintro ⟨R, hR, hP⟩ p
    obtain ⟨T, k, a, hk, hka, hpa⟩ := exists_mem_of_point hR p
    have hfac := hka.lift_comp p (eq_true hpa)
    obtain ⟨v, -, hv⟩ := hP k hk
    have := congrFun hv (hka.lift p (eq_true hpa))
    change S.arrow.hom.app (op pt) (v (hka.lift p (eq_true hpa))) =
      res F (hka.lift p (eq_true hpa) ≫ k) s at this
    rw [hfac] at this
    exact ⟨_, this⟩
  · intro H
    choose v hv using H
    refine ⟨⊤, topology.top_mem _, fun W' k _ => ⟨fun q => v (q ≫ k), smem_top _, ?_⟩⟩
    funext q
    change S.arrow.hom.app (op pt) (v (q ≫ k)) = res F (q ≫ k) s
    exact hv _

theorem sharpSub_mono {F : Sh} {S T : Subobject F} (h : S ≤ T) : sharpSub S ≤ sharpSub T :=
  le_iff_smem.mpr fun W s hs => by
    rw [smem_sharpSub] at hs ⊢
    exact fun p => le_iff_smem.mp h _ _ (hs p)

theorem le_sharpSub {F : Sh} (S : Subobject F) : S ≤ sharpSub S :=
  le_iff_smem.mpr fun _ s hs => (smem_sharpSub S s).mpr fun p => smem_restrict S p s hs

/-- **`¬¬S ≤ ♯S`**: double negation is detected at points. -/
theorem negneg_le_sharp {F : Sh} (S : Subobject F) : neg (neg S) ≤ sharpSub S := by
  refine le_iff_smem.mpr fun W s hs => (smem_sharpSub S s).mpr fun p => ?_
  have h1 := smem_restrict _ p s hs
  rw [smem_neg] at h1
  by_contra hno
  apply h1 (𝟙 pt)
  rw [smem_neg]
  intro V k hk
  obtain ⟨q⟩ := nonempty_point V
  have := smem_restrict S q _ hk
  rw [← res_comp, ← res_comp, toPt_eq ((q ≫ k) ≫ 𝟙 pt), toPt_pt, res_id] at this
  exact hno this

/-- `♯` commutes with pulling back along maps of sheaves. -/
theorem pullback_sharpSub {F F' : Sh} (φ : F' ⟶ F) (S : Subobject F) :
    (Subobject.pullback φ).obj (sharpSub S) = sharpSub ((Subobject.pullback φ).obj S) :=
  ext_smem fun W s => by
    rw [smem_pullback, smem_sharpSub, smem_sharpSub]
    refine forall_congr' fun p => ?_
    rw [smem_pullback, res_hom]

/-! ### The `Sharp-Modality` interface, realized by `∇Γ` -/

/-- `♯A = ∇ΓA`. -/
abbrev sharpObj (A : Sh) : Sh := codisc.obj (points.obj A)

/-- The unit `A ⟶ ♯A`. -/
abbrev sharpUnit (A : Sh) : A ⟶ sharpObj A := adjPointsCodisc.unit.app A

/-- **Recursion**: `(A ⟶ ♯B) → (♯A ⟶ ♯B)`. -/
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

/-! ### Axiom T -/

/-- `♯(0 < r) ⇒ 0 < r`: positivity is codiscrete. -/
def axiomTBody : Subobject RD := ToposPort.ClassifierLogic.implication (sharpSub ltZero) ltZero

/-- **Axiom T**, `∀ r : R_D, ♯(0 < r) → 0 < r`. -/
def AxiomT : Subobject (𝟙_ Sh) :=
  Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit RD) axiomTBody

/-- `♯[0 < t] = ⊤`: every point of `X` is positive. -/
theorem sharp_posT : sharpSub posT = ⊤ :=
  (eq_top_iff_smem _).mpr fun W f => (smem_sharpSub _ _).mpr fun p => by
    rw [smem_posT]
    exact point_mem_collar _

/-- **Positivity is not `♯`-closed**: `♯[0 < t] = ⊤` but `[0 < t] ≠ ⊤`. -/
theorem posT_not_sharp_closed : sharpSub posT ≠ posT := by
  rw [sharp_posT]
  exact posT_ne_top.symm

/-- **`AxiomT = ⊥`.** -/
theorem AxiomT_eq_bot : AxiomT = ⊥ := by
  refine refute_at_generic fun f h => ?_
  rw [axiomTBody, smem_implication] at h
  have h1 := h (𝟙 _)
  rw [res_id] at h1
  refine (smem_ltZero_t f).mp (h1 ?_)
  have : smem (sharpSub posT) _ f := by rw [sharp_posT]; exact smem_top _
  rw [posT, ← pullback_sharpSub, smem_pullback] at this
  exact this

theorem not_AxiomT : neg AxiomT = ⊤ := by rw [AxiomT_eq_bot, neg_bot_eq_top]

end Chart

end PointlessEnd
