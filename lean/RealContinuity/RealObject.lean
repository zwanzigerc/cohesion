import RealContinuity.ModelCuts

/-!
# The internal Dedekind reals of the countermodel are the represented real line

`R_D` is the subobject `Cuts.cutObject ltQ ⊆ P(Δℚ) × P(Δℚ)`, built with the internal
connectives of `ToposPort`: images, universal quantification, Heyting implication,
unions and intersections of subobjects. Here `R_D` denotes its underlying sheaf.

* **Cut bridge** (`cutBridge`). A section `c` of `P(Δℚ) × P(Δℚ)` at a stage `V` lies in
  `R_D` exactly when the pair of subobjects of `Δℚ × yV` it names (`Lc`, `Uc`) is a
  generalized cut (`Cuts.IsGenCut`). Both sides are computed with the explicit
  connectives of `SheafLogic`. The quantifiers of the internal formula become
  quantification over all restrictions.
* Through the power-object correspondence, sections of `R_D` at `V` are the generalized
  cuts at `V`, hence (`ModelCuts.cutEquiv`) the continuous maps `V → ℝ`. These
  bijections are natural in `V`.

This gives the natural isomorphism `R_D ≅ yℝ`: an isomorphism of the actual cut
object with the representable sheaf of the stage `ℝ`, not merely an agreement of
global elements.
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite MonoidalCategory

namespace RealContinuity

namespace Stage

/-- The context `P(Δℚ) × P(Δℚ)` of the cut object. -/
abbrev Γc : Sh := Cuts.cutContext Qs

/-! ### Generic substitutions -/

section Generic

variable {G : Sh}

/-- A section `(q, t)` of `Q × G`. -/
def qg {W : Stage} (q : ℚ) (t : Sec G W) : Sec (Qs ⊗ G) W := (q, t)

/-- A section `(q, r, t)` of `Q × (Q × G)`. -/
def qqg {W : Stage} (q r : ℚ) (t : Sec G W) : Sec (Qs ⊗ (Qs ⊗ G)) W := (q, (r, t))

theorem res_qg {W W' : Stage} (h : W' ⟶ W) (q : ℚ) (t : Sec G W) :
    res _ h (qg q t) = qg q (res G h t) := rfl

theorem res_qqg {W W' : Stage} (h : W' ⟶ W) (q r : ℚ) (t : Sec G W) :
    res _ h (qqg q r t) = qqg q r (res G h t) := rfl

theorem liftPred_dropQ (Z : Subobject (Qs ⊗ G)) {W : Stage} (t : Sec G W) :
    liftPred (Cuts.dropQ (Q := Qs) G) Z W t ↔ ∃ q : ℚ, smem Z W (qg q t) := by
  constructor
  · rintro ⟨⟨q, t'⟩, hu, hue⟩
    change t' = t at hue
    subst hue
    exact ⟨q, hu⟩
  · rintro ⟨q, hq⟩
    exact ⟨(q, t), hq, rfl⟩

theorem liftPred_keepFirstG (Z : Subobject (Qs ⊗ (Qs ⊗ G))) {W : Stage} (q : ℚ) (t : Sec G W) :
    liftPred (Cuts.keepFirst (Q := Qs) G) Z W (qg q t) ↔
      ∃ r : ℚ, smem Z W (qqg q r t) := by
  constructor
  · rintro ⟨⟨q', r, t'⟩, hu, hue⟩
    have h1 : q' = q := congrArg Prod.fst hue
    have h2 : t' = t := congrArg Prod.snd hue
    subst h1
    subst h2
    exact ⟨r, hu⟩
  · rintro ⟨r, hr⟩
    exact ⟨(q, (r, t)), hr, rfl⟩

/-- Membership in an image along `keepFirst` of the roundedness conjunction. -/
theorem smem_roundExists (Z : Subobject (Qs ⊗ G)) (k₁ : Qs ⊗ (Qs ⊗ G) ⟶ Qs ⊗ Qs)
    (σ : ℚ → ℚ → Prop)
    (hk₁ : ∀ (W : Stage) (q r : ℚ) (t : Sec G W),
      smem ltQ W (k₁.hom.app (op W) (qqg q r t)) ↔ σ q r)
    {W : Stage} (q : ℚ) (t : Sec G W) :
    smem ((Subobject.exists (Cuts.keepFirst (Q := Qs) G)).obj
      ((Subobject.pullback k₁).obj ltQ ⊓
        (Subobject.pullback (Cuts.keepSecond (Q := Qs) G)).obj Z)) W (qg q t) ↔
      LocAt W fun W' h => ∃ r : ℚ, σ q r ∧ smem Z W' (qg r (res G h t)) := by
  rw [smem_exists]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' h =>
    imp_congr_right fun _ => ?_
  change liftPred _ _ W' (qg q (res G h t)) ↔ _
  rw [liftPred_keepFirstG]
  refine exists_congr fun r => ?_
  rw [smem_inf, smem_pullback, smem_pullback, hk₁]
  rfl

end Generic

/-! ### The cut named by a section of `P(Δℚ) × P(Δℚ)` -/

section Named

variable {V : Stage} (c : Sec Γc V)

/-- The lower subobject named by `c`. -/
def Lc : Subobject (Qs ⊗ ysh.obj V) := (Subobject.pullback (Qs ◁ secMap c)).obj (Cuts.univL Qs)

/-- The upper subobject named by `c`. -/
def Uc : Subobject (Qs ⊗ ysh.obj V) := (Subobject.pullback (Qs ◁ secMap c)).obj (Cuts.univU Qs)

theorem smem_Lc {W : Stage} (q : ℚ) (f : W ⟶ V) :
    smem (Lc c) W (qy q f) ↔ smem (Cuts.univL Qs) W (qg q (res Γc f c)) := by
  rw [Lc, smem_pullback]
  change smem _ W (qg q ((secMap c).hom.app (op W) f)) ↔ _
  rw [secMap_app]

theorem smem_Uc {W : Stage} (q : ℚ) (f : W ⟶ V) :
    smem (Uc c) W (qy q f) ↔ smem (Cuts.univU Qs) W (qg q (res Γc f c)) := by
  rw [Uc, smem_pullback]
  change smem _ W (qg q ((secMap c).hom.app (op W) f)) ↔ _
  rw [secMap_app]

end Named

/-! ### The conjuncts of the cut object -/

section Conjuncts

variable (Z Z' : Subobject (Qs ⊗ Γc))

theorem smem_inhabited {W : Stage} (d : Sec Γc W) :
    smem ((Subobject.exists (Cuts.dropQ (Q := Qs) Γc)).obj Z) W d ↔
      LocAt W fun W' h => ∃ q : ℚ, smem Z W' (qg q (res Γc h d)) := by
  rw [smem_exists]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' h =>
    imp_congr_right fun _ => ?_
  exact liftPred_dropQ Z _

theorem smem_forall_dropQ (ψ : Subobject (Qs ⊗ Γc)) {W : Stage} (d : Sec Γc W) :
    smem (Cuts.forallAlong (Cuts.dropQ (Q := Qs) Γc) ψ) W d ↔
      ∀ ⦃W'⦄ (h : W' ⟶ W) (q : ℚ), smem ψ W' (qg q (res Γc h d)) := by
  rw [smem_forall]
  constructor
  · intro H W' h q
    exact H h (qg q (res Γc h d)) rfl
  · intro H W' h t ht
    obtain ⟨q, t'⟩ := t
    change t' = res Γc h d at ht
    subst ht
    exact H h q

theorem smem_forall_dropQQ (ψ : Subobject (Qs ⊗ (Qs ⊗ Γc))) {W : Stage} (d : Sec Γc W) :
    smem (Cuts.forallAlong (Cuts.dropQQ (Q := Qs) Γc) ψ) W d ↔
      ∀ ⦃W'⦄ (h : W' ⟶ W) (q r : ℚ),
        smem ψ W' (qqg q r (res Γc h d)) := by
  rw [smem_forall]
  constructor
  · intro H W' h q r
    exact H h (qqg q r (res Γc h d)) rfl
  · intro H W' h t ht
    obtain ⟨q, r, t'⟩ := t
    change t' = res Γc h d at ht
    subst ht
    exact H h q r

theorem smem_iff' (A B : Subobject (Qs ⊗ Γc)) {W : Stage} (s : Sec (Qs ⊗ Γc) W) :
    smem (Cuts.iff' A B) W s ↔
      (∀ ⦃W'⦄ (k : W' ⟶ W), smem A W' (res _ k s) → smem B W' (res _ k s)) ∧
        (∀ ⦃W'⦄ (k : W' ⟶ W), smem B W' (res _ k s) → smem A W' (res _ k s)) := by
  rw [Cuts.iff', smem_inf, smem_implication, smem_implication]

end Conjuncts

/-! ### The cut bridge -/

/-- The lower roundedness formula over `Γc`. -/
abbrev roundL : Subobject (Qs ⊗ Γc) :=
  (Subobject.exists (Cuts.keepFirst (Q := Qs) Γc)).obj
    ((Subobject.pullback (Cuts.pairQR (Q := Qs) Γc)).obj ltQ ⊓
      (Subobject.pullback (Cuts.keepSecond (Q := Qs) Γc)).obj (Cuts.univL Qs))

/-- The upper roundedness formula over `Γc`. -/
abbrev roundU : Subobject (Qs ⊗ Γc) :=
  (Subobject.exists (Cuts.keepFirst (Q := Qs) Γc)).obj
    ((Subobject.pullback (Cuts.pairRQ (Q := Qs) Γc)).obj ltQ ⊓
      (Subobject.pullback (Cuts.keepSecond (Q := Qs) Γc)).obj (Cuts.univU Qs))

theorem smem_roundL {W : Stage} (q : ℚ) (d : Sec Γc W) :
    smem roundL W (qg q d) ↔
      LocAt W fun W' h => ∃ r : ℚ, q < r ∧
        smem (Cuts.univL Qs) W' (qg r (res Γc h d)) :=
  smem_roundExists (Cuts.univL Qs) _ (· < ·) (fun _ q r _ => smem_ltQ' q r) q d

theorem smem_roundU {W : Stage} (q : ℚ) (d : Sec Γc W) :
    smem roundU W (qg q d) ↔
      LocAt W fun W' h => ∃ r : ℚ, r < q ∧
        smem (Cuts.univU Qs) W' (qg r (res Γc h d)) :=
  smem_roundExists (Cuts.univU Qs) _ (fun q r => r < q) (fun _ q r _ => smem_ltQ' r q) q d

/-- From "for all restrictions, both implications" to a pointwise biconditional. -/
theorem forall_iff'_iff {W : Stage} (A B : Subobject (Qs ⊗ Γc)) (d : Sec Γc W) :
    (∀ ⦃W'⦄ (h : W' ⟶ W) (q : ℚ), smem (Cuts.iff' A B) W' (qg q (res Γc h d))) ↔
      ∀ ⦃W'⦄ (h : W' ⟶ W) (q : ℚ),
        (smem A W' (qg q (res Γc h d)) ↔
          smem B W' (qg q (res Γc h d))) := by
  constructor
  · intro H W' h q
    have := (smem_iff' A B _).mp (H h q)
    have e : res (Qs ⊗ Γc) (𝟙 W') (qg q (res Γc h d)) =
        (qg q (res Γc h d)) := res_id _ _
    exact ⟨fun hA => by have := this.1 (𝟙 W'); rw [e] at this; exact this hA,
      fun hB => by have := this.2 (𝟙 W'); rw [e] at this; exact this hB⟩
  · intro H W' h q
    rw [smem_iff']
    have e : ∀ ⦃W''⦄ (k : W'' ⟶ W'), res (Qs ⊗ Γc) k (qg q (res Γc h d)) =
        (qg q (res Γc (k ≫ h) d)) := fun W'' k => by
      change (qg q (res Γc k (res Γc h d))) = _
      rw [res_comp]
    exact ⟨fun W'' k hA => by rw [e] at hA ⊢; exact (H (k ≫ h) q).mp hA,
      fun W'' k hB => by rw [e] at hB ⊢; exact (H (k ≫ h) q).mpr hB⟩

/-- **The cut bridge.** A section `c` of `P(Δℚ) × P(Δℚ)` lies in the internal cut object
exactly when the pair of subobjects it names is a generalized cut. -/
theorem cutBridge {V : Stage} (c : Sec Γc V) :
    smem (Cuts.cutObject ltQ) V c ↔ Cuts.IsGenCut ltQ (Lc c) (Uc c) := by
  rw [isGenCut_iff]
  have hres : ∀ {W : Stage} (f : W ⟶ V) {W' : Stage} (h : W' ⟶ W),
      res Γc h (res Γc f c) = res Γc (h ≫ f) c := fun f W' h => (res_comp _ _ _ _).symm
  simp only [Cuts.cutObject, smem_inf]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨fun W f => ?_, fun W f => ?_, fun W q f => ?_, fun W q f => ?_, fun W q f => ?_,
      fun W q r f hqr => ?_⟩
    · have := (smem_inhabited _ _).mp (smem_restrict _ f c h1)
      obtain ⟨R, hR, hP⟩ := this
      refine ⟨R, hR, fun W' h hh => ?_⟩
      obtain ⟨q, hq⟩ := hP h hh
      exact ⟨q, (smem_Lc c q _).mpr (by rw [← hres]; exact hq)⟩
    · have := (smem_inhabited _ _).mp (smem_restrict _ f c h2)
      obtain ⟨R, hR, hP⟩ := this
      refine ⟨R, hR, fun W' h hh => ?_⟩
      obtain ⟨q, hq⟩ := hP h hh
      exact ⟨q, (smem_Uc c q _).mpr (by rw [← hres]; exact hq)⟩
    · have := ((forall_iff'_iff _ _ c).mp ((smem_forall_dropQ _ c).mp h3)) f q
      rw [smem_Lc, this, smem_roundL]
      refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' h =>
        imp_congr_right fun _ => exists_congr fun r => and_congr_right fun _ => ?_
      rw [smem_Lc, hres]
    · have := ((forall_iff'_iff _ _ c).mp ((smem_forall_dropQ _ c).mp h4)) f q
      rw [smem_Uc, this, smem_roundU]
      refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' h =>
        imp_congr_right fun _ => exists_congr fun r => and_congr_right fun _ => ?_
      rw [smem_Uc, hres]
    · rintro ⟨hL, hU⟩
      have := (smem_forall_dropQ _ c).mp h5 f q
      rw [smem_implication] at this
      have h' := this (𝟙 W)
      rw [res_id] at h'
      exact smem_bot _ (h' ((smem_inf _ _ _).mpr ⟨(smem_Lc c q f).mp hL, (smem_Uc c q f).mp hU⟩))
    · have := (smem_forall_dropQQ _ c).mp h6 f q r
      rw [smem_implication] at this
      have h' := this (𝟙 W)
      rw [res_id, smem_pullback, smem_sup] at h'
      have hlt : smem ltQ W ((Cuts.pairQR (Q := Qs) Γc).hom.app (op W)
          (qqg q r (res Γc f c))) := (smem_ltQ' q r).mpr hqr
      obtain ⟨R, hR, hP⟩ := h' hlt
      refine ⟨R, hR, fun W' h hh => ?_⟩
      have := hP h hh
      change smem _ W' (qqg q r (res Γc h (res Γc f c))) ∨
        smem _ W' (qqg q r (res Γc h (res Γc f c))) at this
      rw [smem_pullback, smem_pullback, hres] at this
      rcases this with h7 | h7
      · exact Or.inl ((smem_Lc c q _).mpr h7)
      · exact Or.inr ((smem_Uc c r _).mpr h7)
  · intro H
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [smem_inhabited]
      obtain ⟨R, hR, hP⟩ := H.inhL V (𝟙 V)
      refine ⟨R, hR, fun W h hh => ?_⟩
      obtain ⟨q, hq⟩ := hP h hh
      rw [Category.comp_id, smem_Lc] at hq
      exact ⟨q, hq⟩
    · rw [smem_inhabited]
      obtain ⟨R, hR, hP⟩ := H.inhU V (𝟙 V)
      refine ⟨R, hR, fun W h hh => ?_⟩
      obtain ⟨q, hq⟩ := hP h hh
      rw [Category.comp_id, smem_Uc] at hq
      exact ⟨q, hq⟩
    · rw [smem_forall_dropQ, forall_iff'_iff]
      intro W h q
      rw [← smem_Lc, H.rndL W q h, smem_roundL]
      refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' k =>
        imp_congr_right fun _ => exists_congr fun r => and_congr_right fun _ => ?_
      rw [smem_Lc, hres]
    · rw [smem_forall_dropQ, forall_iff'_iff]
      intro W h q
      rw [← smem_Uc, H.rndU W q h, smem_roundU]
      refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' k =>
        imp_congr_right fun _ => exists_congr fun r => and_congr_right fun _ => ?_
      rw [smem_Uc, hres]
    · rw [smem_forall_dropQ]
      intro W h q
      rw [smem_implication]
      intro W' k hk
      exfalso
      change smem _ W' (qg q (res Γc k (res Γc h c))) at hk
      rw [smem_inf, hres, ← smem_Lc, ← smem_Uc] at hk
      exact H.disj W' q (k ≫ h) hk
    · rw [smem_forall_dropQQ]
      intro W h q r
      rw [smem_implication]
      intro W' k hk
      change smem _ W' (qqg q r (res Γc k (res Γc h c))) at hk
      rw [smem_pullback] at hk
      have hqr : q < r := (smem_ltQ' q r).mp hk
      obtain ⟨R, hR, hP⟩ := H.loc W' q r (k ≫ h) hqr
      change smem _ W' (qqg q r (res Γc k (res Γc h c)))
      rw [smem_sup]
      refine ⟨R, hR, fun W'' k' hk' => ?_⟩
      change smem _ W'' (qqg q r (res Γc k' (res Γc k (res Γc h c)))) ∨ smem _ W'' (qqg q r (res Γc k' (res Γc k (res Γc h c))))
      rw [smem_pullback, smem_pullback, hres, hres]
      rcases hP k' hk' with h7 | h7
      · exact Or.inl ((smem_Lc c q _).mp h7)
      · exact Or.inr ((smem_Uc c r _).mp h7)

/-! ### `R_D ≅ yℝ` -/

/-- **`R_D`**: the internal object of two-sided Dedekind cuts of `Δℚ`, the underlying
sheaf of `Cuts.cutObject ltQ ⊆ P(Δℚ) × P(Δℚ)`. -/
abbrev RD : Sh := Subobject.underlying.obj (Cuts.cutObject ltQ)

/-- Sections of `R_D` are the sections of `P(Δℚ)²` lying in the cut object. -/
def rdSecEquiv (V : Stage) : Sec RD V ≃ {c : Sec Γc V // smem (Cuts.cutObject ltQ) V c} :=
  Equiv.ofBijective (fun a => ⟨(Cuts.cutObject ltQ).arrow.hom.app (op V) a, a, rfl⟩)
    ⟨fun _ _ h => arrow_injective _ V (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

/-- Sections of `P(Δℚ)²` at `V` are pairs of subobjects of `Δℚ × yV`. -/
def namedPairEquiv (V : Stage) :
    Sec Γc V ≃ Subobject (Qs ⊗ ysh.obj V) × Subobject (Qs ⊗ ysh.obj V) :=
  (secEquiv Γc V).symm.trans (CartesianMonoidalCategory.homEquivToProd.trans
    (Equiv.prodCongr (ToposPort.powerHomEquiv Qs (ysh.obj V))
      (ToposPort.powerHomEquiv Qs (ysh.obj V))))

theorem namedPairEquiv_apply {V : Stage} (c : Sec Γc V) : namedPairEquiv V c = (Lc c, Uc c) := by
  change (ToposPort.powerHomEquiv Qs (ysh.obj V) (secMap c ≫ CartesianMonoidalCategory.fst _ _),
    ToposPort.powerHomEquiv Qs (ysh.obj V) (secMap c ≫ CartesianMonoidalCategory.snd _ _)) = _
  exact Prod.ext (Cuts.univL_pullback (secMap c)).symm (Cuts.univU_pullback (secMap c)).symm

/-- Sections of `R_D` are generalized cuts. -/
def rdCutEquiv (V : Stage) : Sec RD V ≃ GenCut V :=
  (rdSecEquiv V).trans (Equiv.subtypeEquiv (namedPairEquiv V) fun c => by
    rw [namedPairEquiv_apply]
    exact cutBridge c)

theorem rdCutEquiv_val {V : Stage} (a : Sec RD V) :
    (rdCutEquiv V a).1 = (Lc ((Cuts.cutObject ltQ).arrow.hom.app (op V) a),
      Uc ((Cuts.cutObject ltQ).arrow.hom.app (op V) a)) :=
  namedPairEquiv_apply _

/-- **Sections of `R_D` are the continuous real functions.** -/
def rdFunEquiv (V : Stage) : Sec RD V ≃ C(V.X, ℝ) := (rdCutEquiv V).trans (cutEquiv V)

/-- Sections of the represented real line are the continuous real functions. -/
def yrealEquiv (V : Stage) : Sec (ysh.obj real) V ≃ C(V.X, ℝ) where
  toFun f := (realHomeo : C(real.X, ℝ)).comp (toCont (secHom f))
  invFun g := ofHom ((realHomeo.symm : C(ℝ, real.X)).comp g)
  left_inv f := by
    apply hom_ext
    intro v
    exact realHomeo.symm_apply_apply _
  right_inv g := by
    ext v
    exact realHomeo.apply_symm_apply _

theorem secMap_res {F : Sh} {V W : Stage} (h : W ⟶ V) (s : Sec F V) :
    secMap (res F h s) = ysh.map h ≫ secMap s := by
  apply (secEquiv F W).injective
  rw [secEquiv_secMap, secEquiv_comp, secEquiv_apply]
  change res F h s = (secMap s).hom.app (op W) (𝟙 W ≫ h)
  rw [Category.id_comp, secMap_app]

theorem Lc_res {V W : Stage} (h : W ⟶ V) (c : Sec Γc V) :
    Lc (res Γc h c) = (Subobject.pullback (Qs ◁ ysh.map h)).obj (Lc c) := by
  rw [Lc, Lc, secMap_res, MonoidalCategory.whiskerLeft_comp, Subobject.pullback_comp]

theorem Uc_res {V W : Stage} (h : W ⟶ V) (c : Sec Γc V) :
    Uc (res Γc h c) = (Subobject.pullback (Qs ◁ ysh.map h)).obj (Uc c) := by
  rw [Uc, Uc, secMap_res, MonoidalCategory.whiskerLeft_comp, Subobject.pullback_comp]

/-- Restriction of generalized cuts corresponds to precomposition. -/
theorem funOfCut_pullback {V W : Stage} (h : W ⟶ V) (c : GenCut V) (c' : GenCut W)
    (hc' : c'.1 = ((Subobject.pullback (Qs ◁ ysh.map h)).obj c.1.1,
      (Subobject.pullback (Qs ◁ ysh.map h)).obj c.1.2)) :
    funOfCut c' = (funOfCut c).comp (toCont h) := by
  have e : c' = cutOfFun ((funOfCut c).comp (toCont h)) := by
    apply Subtype.ext
    rw [hc', ← cutOfFun_funOfCut c]
    change ((Subobject.pullback (Qs ◁ ysh.map h)).obj (lowerSub (funOfCut c)),
      (Subobject.pullback (Qs ◁ ysh.map h)).obj (upperSub (funOfCut c))) = _
    rw [lowerSub_pullback, upperSub_pullback, funOfCut_cutOfFun]
    rfl
  rw [e, funOfCut_cutOfFun]

theorem rdFunEquiv_res {V W : Stage} (h : W ⟶ V) (a : Sec RD V) :
    rdFunEquiv W (res RD h a) = (rdFunEquiv V a).comp (toCont h) := by
  apply funOfCut_pullback h
  rw [rdCutEquiv_val, rdCutEquiv_val, res_hom, Lc_res, Uc_res]

theorem yrealEquiv_res {V W : Stage} (h : W ⟶ V) (b : Sec (ysh.obj real) V) :
    yrealEquiv W (res _ h b) = (yrealEquiv V b).comp (toCont h) := rfl

/-- The componentwise bijections `R_D(V) ≃ yℝ(V)`. -/
def rdYrealEquiv (V : Stage) : Sec RD V ≃ Sec (ysh.obj real) V :=
  (rdFunEquiv V).trans (yrealEquiv V).symm

theorem yrealEquiv_rdYrealEquiv {V : Stage} (a : Sec RD V) :
    yrealEquiv V (rdYrealEquiv V a) = rdFunEquiv V a :=
  (yrealEquiv V).apply_symm_apply _

theorem rdYrealEquiv_res {V W : Stage} (h : W ⟶ V) (a : Sec RD V) :
    rdYrealEquiv W (res RD h a) = res _ h (rdYrealEquiv V a) := by
  apply (yrealEquiv W).injective
  rw [yrealEquiv_rdYrealEquiv, yrealEquiv_res, rdFunEquiv_res, yrealEquiv_rdYrealEquiv]

/-- **The internal Dedekind real object is the represented real line**: a natural
isomorphism of sheaves `R_D ≅ yℝ`. -/
def rdIso : RD ≅ ysh.obj real :=
  (fullyFaithfulSheafToPresheaf topology Type).preimageIso
    (NatIso.ofComponents (fun V => (rdYrealEquiv V.unop).toIso) fun {V V'} f => by
      ext a
      exact rdYrealEquiv_res f.unop a)

end Stage

end RealContinuity
