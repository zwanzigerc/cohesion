import ContinuityChoice.DepProd

/-!
# Sharp choice in the continuity model

The schema of Shulman's sharp choice (Axiom AC of *Brouwer's fixed-point theorem in
real-cohesive homotopy type theory*, (3.3)),

    (Π x:A, ♯∥P x∥) → ♯∥Π x:A, ♯ P x∥,

read categorically, holds in every context of the continuity countermodel
`E = Sh(Stage, topology; Type)`. A context of ordinary parameters is a sheaf `Γ`, the type `A`
in context `Γ` is a map `p : A ⟶ Γ`, and the family `P` over `x : A` is a map `q : P ⟶ A`.
Both `♯`'s are kept.

* `∥P x∥` is the image of `q`, a subobject of `A` (`trunc`).
* The dependent `♯` of `q : P ⟶ A` is `♯_A P = A ×_{♯A} ♯P`, the pullback of `∇Γq` along the unit
  `A ⟶ ∇ΓA` (`sharpOver`). On a proposition `S ⊆ A` it is `sharpSub S`
  (`exists_sharpOverπ_arrow`).
* `Π x:A` is the dependent product `Π_p` of `ContinuityChoice.DepProd`, with its universal
  property.
* A proposition built from a type is the image of that type in the context.

So the antecedent is the image of `Π_p (♯∥P∥) ⟶ Γ` (`scAnte`), which is `∀_p ♯∥P∥`, and the
consequent is `♯` of the image of `Π_p (♯_A P) ⟶ Γ` (`scCons`). The schema is the Heyting
implication between them (`sharpChoice`), and `sharpChoice_eq_top` proves it valid for every
`Γ`, `p` and `q`.

**The proof.** Choices made separately at the points of a stage assemble into a section of
`Π_p (♯_A P)` (`pointwiseFam`): the inner `♯` is relative to the whole context `A`, so it imposes
no continuity in any direction, including the parameters in `Γ`. Hence a section `γ` of `Γ` lies
in `∥Π x:A, ♯ P x∥` iff, at every point `x` of its stage, every global element of `A` above `γ|_x`
has an element of `P` over it (`smem_scConsUnsharp`). The antecedent gives exactly this.

**The outer `♯` is idle in this model.** The membership condition above is pointwise, so
`∥Π x:A, ♯ P x∥` is already `♯`-closed (`scCons_eq`), and the model also validates the stronger
schema without the outer `♯` (`sharpChoiceUnsharp_eq_top`). That schema,
`(Π x:A, ♯∥P x∥) → ∥Π x:A, ♯ P x∥`, is the form (3.2) of choice that Shulman rejects in favour of
Axiom AC. The statement `sharpChoice_eq_top` retains both occurrences of `♯` in the
consequent of Axiom AC.

**Recursion in a context.** The unit `A ⟶ ♯_Γ A` of the dependent `♯` (`sharpOverUnit`) has the
recursion property in every context (`sharpRec_over`).

The definitions of the schema are those of `PointlessEnd.SharpChoice`; a point of a stage `W` is
an element `x : W.X`, with the point arrow `pointAt x : point ⟶ W`.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity RealContinuity.Stage
  InternalHeight

namespace ContinuityChoice

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-! ### The dependent `♯` -/

section SharpOver

variable {A P : Sh} (q : P ⟶ A)

/-- **The dependent `♯`**: `♯_A P = A ×_{♯A} ♯P`. -/
abbrev sharpOver : Sh := pullback (sharpUnit A) (codisc.map (points.map q))

/-- Its projection to `A`. -/
abbrev sharpOverπ : sharpOver q ⟶ A := pullback.fst _ _

/-- Its projection to `♯P`. -/
abbrev sharpOverφ : sharpOver q ⟶ sharpObj P := pullback.snd _ _

theorem isPullback_sharpOver :
    IsPullback (sharpOverπ q) (sharpOverφ q) (sharpUnit A) (codisc.map (points.map q)) :=
  IsPullback.of_hasPullback _ _

/-- The unit `A ⟶ ♯A` at a section: its restrictions to the points. -/
theorem sharpUnit_app {W : Stage} (a : Sec A W) :
    (sharpUnit A).hom.app (op W) a = fun x => res A (pointAt x) a := rfl

/-- `∇Γq` at a section of `♯P`. -/
theorem codisc_map_points_app {W : Stage} (φ : Sec (sharpObj P) W) :
    (codisc.map (points.map q)).hom.app (op W) φ = fun x => q.hom.app (op point) (φ x) := rfl

/-- Restriction in `♯P` is precomposition. -/
theorem res_sharpObj {W W₂ : Stage} (m : W₂ ⟶ W) (φ : Sec (sharpObj P) W) :
    res (sharpObj P) m φ = fun x => φ (m x) := rfl

/-- **On a proposition, the dependent `♯` is `sharpSub`.** The image of `♯_A S ⟶ A` is `♯S`. -/
theorem exists_sharpOverπ_arrow (S : Subobject A) :
    (Subobject.exists (sharpOverπ S.arrow)).obj ⊤ = sharpSub S := by
  refine ext_smem fun W a => ?_
  rw [smem_exists]
  constructor
  · intro h
    refine smem_loc _ (loc_mono (fun W' a' ha' => ?_) h)
    obtain ⟨t, -, rfl⟩ := ha'
    rw [smem_sharpSub]
    intro x
    have hc := congrFun (pb_cond (isPullback_sharpOver S.arrow) t) x
    rw [sharpUnit_app, codisc_map_points_app] at hc
    exact ⟨_, hc.symm⟩
  · intro h
    rw [smem_sharpSub] at h
    choose φ hφ using h
    refine loc_of (restrictClosed_liftPred _ _) ⟨pbMk (isPullback_sharpOver S.arrow) a φ ?_,
      smem_top _, pbMk_fst _ _ _ _⟩
    funext x
    exact (hφ x).symm

/-- **Crisp induction, as a section of the dependent `♯`** (the reading of Agda's
`crisp-ind-sharp`): for `c : C ⟶ A` and a choice of a global element of `C` over each global
element of `A`, there is a section of `♯_A C ⟶ A`. Taking `A := Γ ⊗ A'` gives crisp induction
in an arbitrary context `Γ`. -/
theorem crispInd_section {A C : Sh} (c : C ⟶ A) (σ₀ : points.obj A ⟶ points.obj C)
    (hσ : σ₀ ≫ points.map c = 𝟙 _) : ∃ s : A ⟶ sharpOver c, s ≫ sharpOverπ c = 𝟙 A :=
  ⟨pullback.lift (𝟙 A) (sharpCrispInd σ₀)
    ((Category.id_comp _).trans (sharpCrispInd_over c σ₀ hσ).symm), pullback.lift_fst _ _ _⟩

end SharpOver

/-! ### Membership in images at the point -/

/-- At the point stage, membership in an image is having a preimage. -/
theorem smem_exists_top_point {F G : Sh} (g : F ⟶ G) (t : Sec G point) :
    smem ((Subobject.exists g).obj ⊤) point t ↔ ∃ u, g.hom.app (op point) u = t := by
  rw [smem_exists]
  constructor
  · rintro ⟨R, hR, hP⟩
    obtain ⟨u, -, hu⟩ := hP (𝟙 point) (point_cover hR)
    rw [res_id] at hu
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact loc_of (restrictClosed_liftPred _ _) ⟨u, smem_top _, hu⟩


/-! ### The schema -/

section Schema

variable {Γ A P : Sh} (p : A ⟶ Γ) (q : P ⟶ A)

/-- `∥P x∥`: the image of `q`, a subobject of `A`. -/
abbrev trunc : Subobject A := (Subobject.exists q).obj ⊤

/-- **The antecedent** `Π x:A, ♯∥P x∥`: the image of `Π_p (♯∥P∥) ⟶ Γ`. -/
def scAnte : Subobject Γ := (Subobject.exists (piπ p (sharpSub (trunc q)).arrow)).obj ⊤

/-- `∥Π x:A, ♯ P x∥`: the image of `Π_p (♯_A P) ⟶ Γ`. -/
def scConsUnsharp : Subobject Γ := (Subobject.exists (piπ p (sharpOverπ q))).obj ⊤

/-- **The consequent** `♯∥Π x:A, ♯ P x∥`: `♯` of the image of `Π_p (♯_A P) ⟶ Γ`. -/
def scCons : Subobject Γ := sharpSub (scConsUnsharp p q)

/-- **The sharp choice schema** in context `Γ`, as a subobject of `Γ`. -/
def sharpChoice : Subobject Γ := ToposPort.ClassifierLogic.implication (scAnte p q) (scCons p q)

/-- The schema without the outer `♯`, `(Π x:A, ♯∥P x∥) → ∥Π x:A, ♯ P x∥` (Shulman's rejected form
(3.2) of choice), as a subobject of `Γ`. -/
def sharpChoiceUnsharp : Subobject Γ :=
  ToposPort.ClassifierLogic.implication (scAnte p q) (scConsUnsharp p q)

/-- The antecedent is `∀_p ♯∥P∥`. -/
theorem scAnte_eq : scAnte p q = Cuts.forallAlong p (sharpSub (trunc q)) :=
  exists_piπ_arrow p _

/-- A section of `A` above `γ|_k`, restricted to a point `z`, lies above `γ` at the point `k z`. -/
theorem fibre_point {W W' : Stage} (γ : Sec Γ W) (k : W' ⟶ W) (a : Sec A W')
    (h : p.hom.app (op W') a = res Γ k γ) (z : W'.X) :
    p.hom.app (op point) (res A (pointAt z) a) = res Γ (pointAt (k z)) γ := by
  rw [res_hom, h, ← res_comp, pointAt_comp]

/-- Choices at the points of a stage: for each point `x` and each global element `e` of `A` above
`γ|_x`, a global element of `P`. -/
abbrev PointChoice (P : Sh) {W : Stage} (γ : Sec Γ W) : Type :=
  ∀ (x : W.X) (e : Sec A point), p.hom.app (op point) e = res Γ (pointAt x) γ → Sec P point

theorem PointChoice.congr {W : Stage} {γ : Sec Γ W} (c : PointChoice p P γ) {x x' : W.X}
    {e e' : Sec A point} (hx : x = x') (he : e = e')
    (h : p.hom.app (op point) e = res Γ (pointAt x) γ)
    (h' : p.hom.app (op point) e' = res Γ (pointAt x') γ) : c x e h = c x' e' h' := by
  subst hx he
  rfl

/-- **Pointwise choices assemble into a section of `Π_p (♯_A P)`**: over a section `a` of `A`
above `γ|_k`, the section of `♯P` whose value at each point `z` is the element chosen over
`a|_z`. -/
def pointwiseFam {W : Stage} (γ : Sec Γ W) (c : PointChoice p P γ)
    (hc : ∀ x e h, q.hom.app (op point) (c x e h) = e) : Fam p (sharpOverπ q) γ where
  val _ k a h := pbMk (isPullback_sharpOver q) a
    (fun z => c (k z) (res A (pointAt z) a) (fibre_point p γ k a h z))
    (funext fun z => (hc _ _ _).symm)
  over _ _ _ _ := pbMk_fst _ _ _ _
  nat _ _ _ k' a _ _ :=
    (pbMk_congr _ rfl (funext fun z => PointChoice.congr p c rfl (by
      change res A (pointAt z) (res A k' a) = res A (pointAt (k' z)) a
      rw [← res_comp, pointAt_comp]) _ _)).trans
      (res_pbMk (isPullback_sharpOver q) k' a _ _).symm

/-- **Sections of `∥Π x:A, ♯ P x∥`**: `γ` lies in it iff, at every point `x` of its stage, every
global element of `A` above `γ|_x` has a global element of `P` over it. -/
theorem smem_scConsUnsharp {W : Stage} (γ : Sec Γ W) :
    smem (scConsUnsharp p q) W γ ↔ ∀ (x : W.X) (e : Sec A point),
      p.hom.app (op point) e = res Γ (pointAt x) γ →
        ∃ d : Sec P point, q.hom.app (op point) d = e := by
  constructor
  · intro h x e he
    have hx := smem_restrict _ (pointAt x) γ h
    rw [scConsUnsharp, smem_exists_top_point] at hx
    obtain ⟨u, hu⟩ := hx
    have hx' : p.hom.app (op point) e = res Γ (𝟙 point) u.1 := by
      rw [res_id]
      exact he.trans hu.symm
    have hpb : res A (pointAt (default : point.X))
        ((sharpOverπ q).hom.app (op point) (u.2.val (𝟙 point) e hx')) =
        q.hom.app (op point) ((sharpOverφ q).hom.app (op point)
          (u.2.val (𝟙 point) e hx') default) :=
      congrFun (pb_cond (isPullback_sharpOver q) (u.2.val (𝟙 point) e hx')) default
    refine ⟨(sharpOverφ q).hom.app (op point) (u.2.val (𝟙 point) e hx') default, ?_⟩
    rw [← hpb, u.2.over (𝟙 point) e hx', pointAt_default, res_id]
  · intro H
    choose c hc using H
    rw [scConsUnsharp, smem_exists]
    exact loc_of (restrictClosed_liftPred _ _) ⟨⟨γ, pointwiseFam p q γ c hc⟩, smem_top _, rfl⟩

/-- **The outer `♯` is idle in this model**: `∥Π x:A, ♯ P x∥` is already `♯`-closed, since its
membership condition is pointwise. -/
theorem sharpSub_scConsUnsharp : sharpSub (scConsUnsharp p q) = scConsUnsharp p q := by
  refine le_antisymm (le_iff_smem.mpr fun W γ hγ => ?_) (le_sharpSub _)
  rw [smem_sharpSub] at hγ
  rw [smem_scConsUnsharp]
  intro x e he
  have h1 := hγ x
  rw [smem_scConsUnsharp] at h1
  exact h1 default e (by rw [pointAt_default, res_id]; exact he)

/-- The consequent is `∥Π x:A, ♯ P x∥`. -/
theorem scCons_eq : scCons p q = scConsUnsharp p q := sharpSub_scConsUnsharp p q

/-- **Sharp choice, without the outer `♯`**: the antecedent is contained in
`∥Π x:A, ♯ P x∥`. -/
theorem scAnte_le_scConsUnsharp : scAnte p q ≤ scConsUnsharp p q := by
  rw [scAnte_eq]
  refine le_iff_smem.mpr fun W γ hγ => ?_
  rw [smem_forall] at hγ
  rw [smem_scConsUnsharp]
  intro x e he
  -- at the point `x`, every element of `A` above `γ|_x` has an element of `P` over it
  have h1 := hγ (pointAt x) e he
  rw [smem_sharpSub] at h1
  have h2 := h1 default
  rw [pointAt_default, res_id, smem_exists_top_point] at h2
  exact h2

/-- **Sharp choice**: the antecedent is contained in the consequent. -/
theorem scAnte_le_scCons : scAnte p q ≤ scCons p q :=
  (scAnte_le_scConsUnsharp p q).trans (le_sharpSub _)

/-- **The sharp choice schema is valid in every context.** -/
theorem sharpChoice_eq_top : sharpChoice p q = ⊤ :=
  (eq_top_iff_smem _).mpr fun _ _ => (smem_implication _ _ _).mpr fun _ _ h =>
    le_iff_smem.mp (scAnte_le_scCons p q) _ _ h

/-- **The schema without the outer `♯` (the rejected form (3.2)) is also valid in every
context.** -/
theorem sharpChoiceUnsharp_eq_top : sharpChoiceUnsharp p q = ⊤ :=
  (eq_top_iff_smem _).mpr fun _ _ => (smem_implication _ _ _).mpr fun _ _ h =>
    le_iff_smem.mp (scAnte_le_scConsUnsharp p q) _ _ h

end Schema

/-- **Sharp choice, for all contexts, types and families.** -/
theorem sharp_choice : ∀ (Γ A P : Sh) (p : A ⟶ Γ) (q : P ⟶ A), sharpChoice p q = ⊤ :=
  fun _ _ _ p q => sharpChoice_eq_top p q

/-! ### Recursion in a context -/

section RecOver

variable {Γ A B : Sh} (p : A ⟶ Γ) (r : B ⟶ Γ)

/-- The unit of the dependent `♯` of `p : A ⟶ Γ`: the map `A ⟶ ♯_Γ A = Γ ×_{♯Γ} ♯A` over `Γ`. -/
def sharpOverUnit : A ⟶ sharpOver p :=
  pullback.lift p (sharpUnit A) (adjPointsCodisc.unit.naturality p)

theorem sharpOverUnit_π : sharpOverUnit p ≫ sharpOverπ p = p := pullback.lift_fst _ _ _

theorem sharpOverUnit_φ : sharpOverUnit p ≫ sharpOverφ p = sharpUnit A := pullback.lift_snd _ _ _

/-- **Recursion in context `Γ`**: a map `f : A ⟶ ♯_Γ B` over `Γ` extends along the unit to a map
`♯_Γ A ⟶ ♯_Γ B` over `Γ`. -/
theorem sharpRec_over (f : A ⟶ sharpOver r) (hf : f ≫ sharpOverπ r = p) :
    ∃ g : sharpOver p ⟶ sharpOver r, g ≫ sharpOverπ r = sharpOverπ p ∧
      sharpOverUnit p ≫ g = f := by
  have h₀ : sharpUnit A ≫ codisc.map (points.map p) =
      (f ≫ sharpOverφ r) ≫ codisc.map (points.map r) := by
    rw [Category.assoc, ← (isPullback_sharpOver r).w, ← Category.assoc, hf]
    exact (adjPointsCodisc.unit.naturality p).symm
  have h₁ : points.map p =
      (adjPointsCodisc.homEquiv A (points.obj B)).symm (f ≫ sharpOverφ r) ≫ points.map r := by
    apply (adjPointsCodisc.homEquiv A (points.obj Γ)).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    exact h₀
  have key : sharpRec (f ≫ sharpOverφ r) ≫ codisc.map (points.map r) =
      codisc.map (points.map p) := by
    rw [sharpRec, ← Functor.map_comp, ← h₁]
  refine ⟨pullback.lift (sharpOverπ p) (sharpOverφ p ≫ sharpRec (f ≫ sharpOverφ r)) ?_,
    pullback.lift_fst _ _ _, ?_⟩
  · rw [Category.assoc, key]
    exact (isPullback_sharpOver p).w
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, sharpOverUnit_π]
      exact hf.symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, sharpOverUnit_φ, unit_sharpRec]

end RecOver

end ContinuityChoice
