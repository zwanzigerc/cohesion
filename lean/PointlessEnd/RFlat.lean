import PointlessEnd.Contraction

/-!
# Real cohesion `R♭`: the real-null sheaves are exactly the constant sheaves

`F` is `R`-null when the constant-path map `F ⟶ F^R`, the transpose of the projection
`R × F ⟶ F`, is invertible. Equivalently: at every chart `V`, every map `R × yV ⟶ F`
factors uniquely through the projection to `yV` (`isIso_constPath_iff`).

**Null implies constant.** The minimal site has no products, so the argument uses maps out of
`yℝ × yV` directly.

* At `V = pt`: a section `t ∈ F(ℝ)` gives the map `yℝ × y(pt) ⟶ F` through `t`; it factors
  through the projection, so `t` is restricted from a point. Hence `F(pt) → F(ℝ)` is onto.
* At `V = L_e`: for `s ∈ F(L_e)`, the map `yℝ × yL_e ⟶ yL_e ⟶ F` (contraction, then `s`)
  factors through the projection. At time `0` the contraction is the identity, at time `1`
  it factors through the collar interval `ℝ ⟶ L_e`. So `s` is restricted from `F(ℝ)`, hence
  from `F(pt)`.

So the counit `Δ Γ F ⟶ F` is invertible.

**Constant implies null.** A map `yℝ × yV ⟶ ΔK` is constant: restrict along a point of each
chart, and join any two pairs of points by paths in `ℝ` and in `V`.

The statement transfers to the internal Dedekind reals along `R_D ≅ yℝ`.
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed RealContinuity

namespace PointlessEnd

namespace Chart

/-! ### Isomorphisms of sheaves are detected on sections -/

theorem isIso_iff_bijective_app {F G : Sh} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ V : Chart, Function.Bijective (φ.hom.app (op V)) := by
  constructor
  · intro _ V
    have : IsIso ((sheafToPresheaf topology Type).map φ) := Functor.map_isIso _ φ
    have : IsIso (((sheafToPresheaf topology Type).map φ).app (op V)) := inferInstance
    exact (isIso_iff_bijective _).mp this
  · intro h
    have : ∀ V : Chartᵒᵖ, IsIso (((sheafToPresheaf topology Type).map φ).app V) :=
      fun V => (isIso_iff_bijective _).mpr (h V.unop)
    have : IsIso ((sheafToPresheaf topology Type).map φ) := NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso φ (sheafToPresheaf topology Type)

/-! ### The constant-path map -/

/-- The constant-path map `F ⟶ F^R`: the transpose of the projection `R × F ⟶ F`. -/
def constPath (R F : Sh) : F ⟶ (ihom R).obj F :=
  curry (SemiCartesianMonoidalCategory.snd R F)

theorem secMap_constPath (R F : Sh) {V : Chart} (s : Sec F V) :
    secMap s ≫ constPath R F =
      curry (SemiCartesianMonoidalCategory.snd R (ysh.obj V) ≫ secMap s) := by
  rw [constPath, ← curry_natural_left]
  exact congrArg curry (CartesianMonoidalCategory.whiskerLeft_snd _ _)

/-- The constant-path map is invertible iff, at every chart, sections correspond bijectively
to maps `R × yV ⟶ F` by precomposition with the projection. -/
theorem isIso_constPath_iff (R F : Sh) : IsIso (constPath R F) ↔
    ∀ V : Chart, Function.Bijective
      fun s : Sec F V => SemiCartesianMonoidalCategory.snd R (ysh.obj V) ≫ secMap s := by
  rw [isIso_iff_bijective_app]
  refine forall_congr' fun V => ?_
  have hcurry : Function.Bijective (curry : (R ⊗ ysh.obj V ⟶ F) → _) :=
    ⟨curry_injective, fun g => ⟨uncurry g, curry_uncurry g⟩⟩
  have hb := (secEquiv ((ihom R).obj F) V).bijective.comp hcurry
  have e : ⇑((constPath R F).hom.app (op V)) =
      ((secEquiv ((ihom R).obj F) V) ∘ (curry : (R ⊗ ysh.obj V ⟶ F) → _)) ∘
        fun s : Sec F V => SemiCartesianMonoidalCategory.snd R (ysh.obj V) ≫ secMap s := by
    funext s
    change (constPath R F).hom.app (op V) s =
      secEquiv _ V (curry (SemiCartesianMonoidalCategory.snd R (ysh.obj V) ≫ secMap s))
    rw [← secMap_constPath, secEquiv_comp, secEquiv_secMap]
  rw [e, Function.Bijective.of_comp_iff' hb]

/-- Precomposition with an isomorphism of exponents. -/
def preIso {R R' : Sh} (e : R ≅ R') (F : Sh) : (ihom R').obj F ≅ (ihom R).obj F where
  hom := (pre e.hom).app F
  inv := (pre e.inv).app F
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]

/-- The constant-path maps for isomorphic exponents agree up to an isomorphism. -/
theorem isIso_constPath_congr {R R' : Sh} (e : R ≅ R') (F : Sh) :
    IsIso (constPath R F) ↔ IsIso (constPath R' F) := by
  have h : constPath R F = constPath R' F ≫ (preIso e F).hom := by
    change curry _ = curry _ ≫ (pre e.hom).app F
    rw [curry_pre_app]
    exact congrArg curry (CartesianMonoidalCategory.whiskerRight_snd _ _).symm
  rw [h]
  constructor
  · intro _; exact IsIso.of_isIso_comp_right _ (preIso e F).hom
  · intro _; infer_instance

/-- The constant-path map is natural in the sheaf. -/
theorem constPath_natural (R : Sh) {F G : Sh} (φ : F ⟶ G) :
    constPath R F ≫ (ihom R).map φ = φ ≫ constPath R G := by
  rw [constPath, constPath, ← curry_natural_right, ← curry_natural_left]
  exact congrArg curry (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm

theorem isIso_constPath_of_iso (R : Sh) {F G : Sh} (e : F ≅ G) (h : IsIso (constPath R F)) :
    IsIso (constPath R G) := by
  have : constPath R G = e.inv ≫ constPath R F ≫ (ihom R).map e.hom := by
    rw [constPath_natural, Iso.inv_hom_id_assoc]
  rw [this]
  infer_instance

/-! ### Sections of maps out of products of representables -/

theorem snd_secMap_app {R : Sh} {V W : Chart} {F : Sh} (s : Sec F V) (a : Sec R W) (b : W ⟶ V) :
    (SemiCartesianMonoidalCategory.snd R (ysh.obj V) ≫ secMap s).hom.app (op W)
      ((a, b) : Sec R W × (W ⟶ V)) = res F b s :=
  secMap_app s b

theorem fst_secMap_app {V W : Chart} {F : Sh} (t : Sec F V) (a : W ⟶ V) {R : Sh} (b : Sec R W) :
    (SemiCartesianMonoidalCategory.fst (ysh.obj V) R ≫ secMap t).hom.app (op W)
      ((a, b) : (W ⟶ V) × Sec R W) = res F a t :=
  secMap_app t a

/-! ### Real-null sheaves are constant -/

theorem res_toPt_injective (F : Sh) (U : Chart) : Function.Injective (res F (toPt U)) := by
  intro a b h
  obtain ⟨p⟩ := nonempty_point U
  have := congrArg (res F p) h
  rwa [← res_comp, ← res_comp, toPt_eq (p ≫ toPt U), toPt_pt, res_id, res_id] at this

section Null

variable {F : Sh} (hF : ∀ V : Chart, Function.Bijective
  fun s : Sec F V => SemiCartesianMonoidalCategory.snd (ysh.obj real) (ysh.obj V) ≫ secMap s)
include hF

/-- **Triviality of the real chart**: sections over `ℝ` are restricted from the point. -/
theorem surj_res_toPt_real : Function.Surjective (res F (toPt real)) := by
  intro t
  obtain ⟨s, hs⟩ := (hF pt).2
    (SemiCartesianMonoidalCategory.fst (ysh.obj real) (ysh.obj pt) ≫ secMap t)
  refine ⟨s, ?_⟩
  have := congrArg (fun χ : ysh.obj real ⊗ ysh.obj pt ⟶ F =>
    χ.hom.app (op real) ((𝟙 real, toPt real) : (real ⟶ real) × (real ⟶ pt))) hs
  simp only at this
  rw [snd_secMap_app, fst_secMap_app, res_id] at this
  exact this

/-- **Triviality of the pointless-end charts**, through the contraction. -/
theorem surj_res_toPt_endc {e : P} (he : e ≠ ⊥) :
    Function.Surjective (res F (toPt (endc e he))) := by
  intro s
  obtain ⟨c, hc⟩ := (hF (endc e he)).2 (contrSh e he ≫ secMap s)
  have hev : ∀ x : ℝ, c = res F (contr (toPt (endc e he) ≫ ptAt x) (𝟙 (endc e he))) s := by
    intro x
    have := congrArg (fun χ : ysh.obj real ⊗ ysh.obj (endc e he) ⟶ F =>
      χ.hom.app (op (endc e he)) ((toPt (endc e he) ≫ ptAt x, 𝟙 (endc e he)) :
        (endc e he ⟶ real) × (endc e he ⟶ endc e he))) hc
    simp only at this
    rw [snd_secMap_app, res_id] at this
    rw [this]
    exact secMap_app s _
  have h0 := hev 0
  rw [contr_zero, res_id] at h0
  have h1 := hev 1
  obtain ⟨ℓ, hℓ⟩ := contr_one_factor (he := he) (𝟙 (endc e he))
  rw [hℓ, res_comp, h0] at h1
  obtain ⟨s₀, hs₀⟩ := surj_res_toPt_real hF (res F (collarQEmb he) s)
  refine ⟨s₀, ?_⟩
  rw [h1, ← hs₀, ← res_comp, toPt_eq (ℓ ≫ toPt real)]

theorem surj_res_toPt (U : Chart) : Function.Surjective (res F (toPt U)) := by
  cases U with
  | pt =>
    intro s
    exact ⟨s, by rw [toPt_pt, res_id]⟩
  | real => exact surj_res_toPt_real hF
  | endc e he => exact surj_res_toPt_endc hF he

/-- The counit `Δ Γ F ⟶ F` of a real-null sheaf is invertible. -/
theorem isIso_counit_of_null : IsIso (adjDiscPoints.counit.app F) :=
  (isIso_iff_bijective_app _).mpr fun V => ⟨res_toPt_injective F V, surj_res_toPt hF V⟩

end Null

/-! ### Constant sheaves are real-null -/

/-- Maps `yℝ × yV ⟶ ΔK` are constant. -/
theorem disc_null_bijective (K : Type) (V : Chart) : Function.Bijective
    fun s : Sec (disc.obj K) V =>
      SemiCartesianMonoidalCategory.snd (ysh.obj real) (ysh.obj V) ≫ secMap s := by
  constructor
  · intro s s' h
    have := congrArg (fun χ : ysh.obj real ⊗ ysh.obj V ⟶ disc.obj K =>
      χ.hom.app (op V) ((toPt V ≫ ptAt 0, 𝟙 V) : (V ⟶ real) × (V ⟶ V))) h
    simp only at this
    rwa [snd_secMap_app, snd_secMap_app, res_id, res_id] at this
  · intro φ
    -- the value on a pair of sections only depends on nothing
    have hnat : ∀ {W W' : Chart} (k : W' ⟶ W) (a : W ⟶ real) (b : W ⟶ V),
        φ.hom.app (op W') ((k ≫ a, k ≫ b) : (W' ⟶ real) × (W' ⟶ V)) =
          φ.hom.app (op W) ((a, b) : (W ⟶ real) × (W ⟶ V)) := by
      intro W W' k a b
      exact NatTrans.naturality_apply φ.hom k.op ((a, b) : (W ⟶ real) × (W ⟶ V))
    obtain ⟨p₀⟩ := nonempty_point V
    let c : K := φ.hom.app (op pt) ((ptAt 0, p₀) : (pt ⟶ real) × (pt ⟶ V))
    have hpts : ∀ (x : pt ⟶ real) (y : pt ⟶ V),
        φ.hom.app (op pt) ((x, y) : (pt ⟶ real) × (pt ⟶ V)) = c := by
      intro x y
      obtain ⟨γ, hγ0, hγ1⟩ := exists_path real (ptAt 0) x
      obtain ⟨δ, hδ0, hδ1⟩ := exists_path V p₀ y
      have e0 := hnat (ptAt 0) γ δ
      have e1 := hnat (ptAt 1) γ δ
      rw [hγ0, hδ0] at e0
      rw [hγ1, hδ1] at e1
      exact e1.trans e0.symm
    refine ⟨c, ?_⟩
    apply ObjectProperty.hom_ext
    ext W ⟨a, b⟩
    obtain ⟨w⟩ := nonempty_point W.unop
    change res (disc.obj K) b c = φ.hom.app W ((a, b) : (W.unop ⟶ real) × (W.unop ⟶ V))
    rw [← hnat w a b, hpts]
    rfl

theorem disc_null (K : Type) : IsIso (constPath (ysh.obj real) (disc.obj K)) :=
  (isIso_constPath_iff _ _).mpr (disc_null_bijective K)

/-! ### The classification -/

/-- **Classification of `yℝ`-null sheaves.** -/
theorem isNull_real_iff_constant (F : Sh) :
    IsIso (constPath (ysh.obj real) F) ↔ ∃ K : Type, Nonempty (F ≅ disc.obj K) := by
  constructor
  · intro h
    have := isIso_counit_of_null ((isIso_constPath_iff _ _).mp h)
    exact ⟨points.obj F, ⟨(asIso (adjDiscPoints.counit.app F)).symm⟩⟩
  · rintro ⟨K, ⟨e⟩⟩
    exact isIso_constPath_of_iso _ e.symm (disc_null K)

/-- **`R♭`, the real-cohesion axiom.** For every sheaf `F`, the constant-path map
`F ⟶ F^(R_D)` into the exponential by the internal Dedekind reals is invertible iff `F` is
constant. -/
theorem rdNull_iff_constant (F : Sh) :
    IsIso (constPath RD F) ↔ ∃ K : Type, Nonempty (F ≅ disc.obj K) :=
  (isIso_constPath_congr rdIso F).trans (isNull_real_iff_constant F)

end Chart

end PointlessEnd
