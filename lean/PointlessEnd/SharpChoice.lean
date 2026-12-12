import PointlessEnd.DepProd

/-!
# Sharp choice

The schema of Shulman's sharp choice,

    (Π x:A, ♯∥P x∥) → ♯∥Π x:A, ♯ P x∥,

read categorically, holds in every context. A context of ordinary parameters is a sheaf `Γ`, the
type `A` in context `Γ` is a map `p : A ⟶ Γ`, and the family `P` over `x : A` is a map
`q : P ⟶ A`. Both `♯`'s are kept.

* `∥P x∥` is the image of `q`, a subobject of `A` (`trunc`).
* The dependent `♯` of `q : P ⟶ A` is `♯_A P = A ×_{♯A} ♯P`, the pullback of `∇Γq` along the unit
  `A ⟶ ∇ΓA` (`sharpOver`). On a proposition `S ⊆ A` it is `sharpSub S`
  (`exists_sharpOverπ_arrow`).
* `Π x:A` is the dependent product `Π_p` of `PointlessEnd.DepProd`, with its universal property.
* A proposition built from a type is the image of that type in the context.

So the antecedent is the image of `Π_p (♯∥P∥) ⟶ Γ` (`scAnte`), which is `∀_p ♯∥P∥`, and the
consequent is `♯` of the image of `Π_p (♯_A P) ⟶ Γ` (`scCons`). The schema is the Heyting
implication between them (`sharpChoice`), and `sharpChoice_eq_top` proves it valid for every
`Γ`, `p` and `q`.

The proof chooses, separately at each point of a stage, a global element of `P` over each global
element of `A` in the fibre. The inner dependent `♯` is relative to the whole context, so these
choices may vary discontinuously with the parameters. The resulting image is already
`♯`-closed, as proved in `verification-continuitychoice/PointlessEndProbe.lean`.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity

namespace PointlessEnd

namespace Chart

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
theorem sharpUnit_app {W : Chart} (a : Sec A W) :
    (sharpUnit A).hom.app (op W) a = fun z => res A z a := rfl

/-- `∇Γq` at a section of `♯P`. -/
theorem codisc_map_points_app {W : Chart} (φ : Sec (sharpObj P) W) :
    (codisc.map (points.map q)).hom.app (op W) φ = fun z => q.hom.app (op pt) (φ z) := rfl

/-- Restriction in `♯P` is precomposition. -/
theorem res_sharpObj {W W₂ : Chart} (m : W₂ ⟶ W) (φ : Sec (sharpObj P) W) :
    res (sharpObj P) m φ = fun z => φ (z ≫ m) := rfl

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
    intro z
    have hc := congrFun (pb_cond (isPullback_sharpOver S.arrow) t) z
    rw [sharpUnit_app, codisc_map_points_app] at hc
    exact ⟨_, hc.symm⟩
  · intro h
    rw [smem_sharpSub] at h
    choose φ hφ using h
    refine loc_of (restrictClosed_liftPred _ _) ⟨pbMk (isPullback_sharpOver S.arrow) a φ ?_,
      smem_top _, pbMk_fst _ _ _ _⟩
    funext z
    exact (hφ z).symm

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

/-- At the point chart, membership in an image is having a preimage. -/
theorem smem_exists_top_pt {F G : Sh} (g : F ⟶ G) (t : Sec G pt) :
    smem ((Subobject.exists g).obj ⊤) pt t ↔ ∃ u, g.hom.app (op pt) u = t := by
  rw [smem_exists]
  constructor
  · rintro ⟨R, hR, hP⟩
    obtain ⟨u, -, hu⟩ := hP (𝟙 pt) (point_cover hR)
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

/-- **The consequent** `♯∥Π x:A, ♯ P x∥`: `♯` of the image of `Π_p (♯_A P) ⟶ Γ`. -/
def scCons : Subobject Γ := sharpSub ((Subobject.exists (piπ p (sharpOverπ q))).obj ⊤)

/-- **The sharp choice schema** in context `Γ`, as a subobject of `Γ`. -/
def sharpChoice : Subobject Γ := ToposPort.ClassifierLogic.implication (scAnte p q) (scCons p q)

/-- The antecedent is `∀_p ♯∥P∥`. -/
theorem scAnte_eq : scAnte p q = Cuts.forallAlong p (sharpSub (trunc q)) :=
  exists_piπ_arrow p _

theorem choice_fibre {W W' : Chart} (γ : Sec Γ W) (x : pt ⟶ W) (k : W' ⟶ pt) (a : Sec A W')
    (h : p.hom.app (op W') a = res Γ k (res Γ x γ)) (z : pt ⟶ W') :
    p.hom.app (op pt) (res A z a) = res Γ x γ := by
  rw [res_hom, h, ← res_comp, toPt_eq (z ≫ k), toPt_pt, res_id]

/-- The chosen section of `♯P` over a section `a` of `A` above `γ|_x`: at each point `z`, the
chosen element over `a|_z`. -/
def choiceSec {W W' : Chart} (γ : Sec Γ W) (x : pt ⟶ W)
    (c : {e : Sec A pt // p.hom.app (op pt) e = res Γ x γ} → Sec P pt) (k : W' ⟶ pt)
    (a : Sec A W') (h : p.hom.app (op W') a = res Γ k (res Γ x γ)) : Sec (sharpObj P) W' :=
  fun z => c ⟨res A z a, choice_fibre p γ x k a h z⟩

/-- The family over a point: crisp choices of elements of `P` over the elements of `A` above
`γ|_x`, assembled into a section of `Π_p (♯_A P)` at the point. -/
def choiceFam {W : Chart} (γ : Sec Γ W) (x : pt ⟶ W)
    (c : {e : Sec A pt // p.hom.app (op pt) e = res Γ x γ} → Sec P pt)
    (hc : ∀ e, q.hom.app (op pt) (c e) = e.1) : Fam p (sharpOverπ q) (res Γ x γ) where
  val _ k a h := pbMk (isPullback_sharpOver q) a (choiceSec p γ x c k a h)
    (funext fun z => (hc ⟨res A z a, choice_fibre p γ x k a h z⟩).symm)
  over _ _ _ _ := pbMk_fst _ _ _ _
  nat _ _ _ k' a _ _ :=
    (pbMk_congr _ rfl (funext fun z => congrArg c (Subtype.ext (res_comp A z k' a).symm))).trans
      (res_pbMk (isPullback_sharpOver q) k' a _ _).symm

/-- **Sharp choice**: the antecedent is contained in the consequent. -/
theorem scAnte_le_scCons : scAnte p q ≤ scCons p q := by
  rw [scAnte_eq]
  refine le_iff_smem.mpr fun W γ hγ => ?_
  rw [smem_forall] at hγ
  rw [scCons, smem_sharpSub]
  intro x
  rw [smem_exists_top_pt]
  -- at the point `x`, choose an element of `P` over each element of `A` above `γ|_x`
  have hc : ∀ e : {e : Sec A pt // p.hom.app (op pt) e = res Γ x γ},
      ∃ c : Sec P pt, q.hom.app (op pt) c = e.1 := by
    rintro ⟨e, he⟩
    have h1 := hγ x e he
    rw [smem_sharpSub] at h1
    have h2 := h1 (𝟙 pt)
    rw [res_id, smem_exists_top_pt] at h2
    exact h2
  choose c hc using hc
  exact ⟨⟨res Γ x γ, choiceFam p q γ x c hc⟩, rfl⟩

/-- **The sharp choice schema is valid in every context.** -/
theorem sharpChoice_eq_top : sharpChoice p q = ⊤ :=
  (eq_top_iff_smem _).mpr fun _ _ => (smem_implication _ _ _).mpr fun _ _ h =>
    le_iff_smem.mp (scAnte_le_scCons p q) _ _ h

end Schema

/-- **Sharp choice, for all contexts, types and families.** -/
theorem sharp_choice : ∀ (Γ A P : Sh) (p : A ⟶ Γ) (q : P ⟶ A), sharpChoice p q = ⊤ :=
  fun _ _ _ p q => sharpChoice_eq_top p q

end Chart

end PointlessEnd
