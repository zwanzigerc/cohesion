import PointlessEnd.ModelCuts

/-!
# The internal Dedekind reals of the pointless-end model are the represented real line

`R_D` is the subobject `Cuts.cutObject ltQ ⊆ P(Δℚ) × P(Δℚ)`, built with the internal
connectives of `ToposPort`: images, universal quantification, Heyting implication, unions
and intersections of subobjects (`RealContinuity.Cuts`, shared with the continuity model).
Here `R_D` denotes its underlying sheaf.

* **Cut bridge** (`cutBridge`). A section `c` of `P(Δℚ) × P(Δℚ)` at a chart `V` lies in
  `R_D` exactly when the pair of subobjects of `Δℚ × yV` it names (`Lc`, `Uc`) is a
  generalized cut. Both sides are computed with the explicit connectives of `Logic`. This
  part is the continuity model's argument, with charts for stages.
* Through the power-object correspondence, sections of `R_D` at `V` are the generalized
  cuts at `V`, hence (`ModelCuts.cutEquiv`) the locale maps `V → ℝ`, that is, the
  sections of `yℝ`. These bijections are natural in `V`.

This gives the natural isomorphism `R_D ≅ yℝ`, for nonspatial charts as well.
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory RealContinuity

namespace PointlessEnd

namespace Chart

/-- The context `P(Δℚ) × P(Δℚ)` of the cut object. -/
abbrev Γc : Sh := Cuts.cutContext Qs

/-! ### Generic substitutions -/

section Generic

variable {G : Sh}

/-- A section `(q, t)` of `Q × G`. -/
def qg {W : Chart} (q : ℚ) (t : Sec G W) : Sec (Qs ⊗ G) W := (q, t)

/-- A section `(q, r, t)` of `Q × (Q × G)`. -/
def qqg {W : Chart} (q r : ℚ) (t : Sec G W) : Sec (Qs ⊗ (Qs ⊗ G)) W := (q, (r, t))

theorem res_qg {W W' : Chart} (h : W' ⟶ W) (q : ℚ) (t : Sec G W) :
    res _ h (qg q t) = qg q (res G h t) := rfl

theorem res_qqg {W W' : Chart} (h : W' ⟶ W) (q r : ℚ) (t : Sec G W) :
    res _ h (qqg q r t) = qqg q r (res G h t) := rfl

theorem liftPred_dropQ (Z : Subobject (Qs ⊗ G)) {W : Chart} (t : Sec G W) :
    liftPred (Cuts.dropQ (Q := Qs) G) Z W t ↔ ∃ q : ℚ, smem Z W (qg q t) := by
  constructor
  · rintro ⟨⟨q, t'⟩, hu, hue⟩
    change t' = t at hue
    subst hue
    exact ⟨q, hu⟩
  · rintro ⟨q, hq⟩
    exact ⟨(q, t), hq, rfl⟩

theorem liftPred_keepFirstG (Z : Subobject (Qs ⊗ (Qs ⊗ G))) {W : Chart} (q : ℚ) (t : Sec G W) :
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
    (hk₁ : ∀ (W : Chart) (q r : ℚ) (t : Sec G W),
      smem ltQ W (k₁.hom.app (op W) (qqg q r t)) ↔ σ q r)
    {W : Chart} (q : ℚ) (t : Sec G W) :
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

variable {V : Chart} (c : Sec Γc V)

/-- The lower subobject named by `c`. -/
def Lc : Subobject (Qs ⊗ ysh.obj V) := (Subobject.pullback (Qs ◁ secMap c)).obj (Cuts.univL Qs)

/-- The upper subobject named by `c`. -/
def Uc : Subobject (Qs ⊗ ysh.obj V) := (Subobject.pullback (Qs ◁ secMap c)).obj (Cuts.univU Qs)

theorem smem_Lc {W : Chart} (q : ℚ) (f : W ⟶ V) :
    smem (Lc c) W (qy q f) ↔ smem (Cuts.univL Qs) W (qg q (res Γc f c)) := by
  rw [Lc, smem_pullback]
  change smem _ W (qg q ((secMap c).hom.app (op W) f)) ↔ _
  rw [secMap_app]

theorem smem_Uc {W : Chart} (q : ℚ) (f : W ⟶ V) :
    smem (Uc c) W (qy q f) ↔ smem (Cuts.univU Qs) W (qg q (res Γc f c)) := by
  rw [Uc, smem_pullback]
  change smem _ W (qg q ((secMap c).hom.app (op W) f)) ↔ _
  rw [secMap_app]

end Named

/-! ### The conjuncts of the cut object -/

section Conjuncts

variable (Z Z' : Subobject (Qs ⊗ Γc))

theorem smem_inhabited {W : Chart} (d : Sec Γc W) :
    smem ((Subobject.exists (Cuts.dropQ (Q := Qs) Γc)).obj Z) W d ↔
      LocAt W fun W' h => ∃ q : ℚ, smem Z W' (qg q (res Γc h d)) := by
  rw [smem_exists]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' h =>
    imp_congr_right fun _ => ?_
  exact liftPred_dropQ Z _

theorem smem_forall_dropQ (ψ : Subobject (Qs ⊗ Γc)) {W : Chart} (d : Sec Γc W) :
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

theorem smem_forall_dropQQ (ψ : Subobject (Qs ⊗ (Qs ⊗ Γc))) {W : Chart} (d : Sec Γc W) :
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

theorem smem_iff' (A B : Subobject (Qs ⊗ Γc)) {W : Chart} (s : Sec (Qs ⊗ Γc) W) :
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

theorem smem_roundL {W : Chart} (q : ℚ) (d : Sec Γc W) :
    smem roundL W (qg q d) ↔
      LocAt W fun W' h => ∃ r : ℚ, q < r ∧
        smem (Cuts.univL Qs) W' (qg r (res Γc h d)) :=
  smem_roundExists (Cuts.univL Qs) _ (· < ·) (fun _ q r _ => smem_ltQ' q r) q d

theorem smem_roundU {W : Chart} (q : ℚ) (d : Sec Γc W) :
    smem roundU W (qg q d) ↔
      LocAt W fun W' h => ∃ r : ℚ, r < q ∧
        smem (Cuts.univU Qs) W' (qg r (res Γc h d)) :=
  smem_roundExists (Cuts.univU Qs) _ (fun q r => r < q) (fun _ q r _ => smem_ltQ' r q) q d

/-- From "for all restrictions, both implications" to a pointwise biconditional. -/
theorem forall_iff'_iff {W : Chart} (A B : Subobject (Qs ⊗ Γc)) (d : Sec Γc W) :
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
theorem cutBridge {V : Chart} (c : Sec Γc V) :
    smem (Cuts.cutObject ltQ) V c ↔ Cuts.IsGenCut ltQ (Lc c) (Uc c) := by
  rw [isGenCut_iff]
  have hres : ∀ {W : Chart} (f : W ⟶ V) {W' : Chart} (h : W' ⟶ W),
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
def rdSecEquiv (V : Chart) : Sec RD V ≃ {c : Sec Γc V // smem (Cuts.cutObject ltQ) V c} :=
  Equiv.ofBijective (fun a => ⟨(Cuts.cutObject ltQ).arrow.hom.app (op V) a, a, rfl⟩)
    ⟨fun _ _ h => arrow_injective _ V (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

/-- Sections of `P(Δℚ)²` at `V` are pairs of subobjects of `Δℚ × yV`. -/
def namedPairEquiv (V : Chart) :
    Sec Γc V ≃ Subobject (Qs ⊗ ysh.obj V) × Subobject (Qs ⊗ ysh.obj V) :=
  (secEquiv Γc V).symm.trans (CartesianMonoidalCategory.homEquivToProd.trans
    (Equiv.prodCongr (ToposPort.powerHomEquiv Qs (ysh.obj V))
      (ToposPort.powerHomEquiv Qs (ysh.obj V))))

theorem namedPairEquiv_apply {V : Chart} (c : Sec Γc V) : namedPairEquiv V c = (Lc c, Uc c) := by
  change (ToposPort.powerHomEquiv Qs (ysh.obj V) (secMap c ≫ CartesianMonoidalCategory.fst _ _),
    ToposPort.powerHomEquiv Qs (ysh.obj V) (secMap c ≫ CartesianMonoidalCategory.snd _ _)) = _
  exact Prod.ext (Cuts.univL_pullback (secMap c)).symm (Cuts.univU_pullback (secMap c)).symm

/-- Sections of `R_D` are generalized cuts. -/
def rdCutEquiv (V : Chart) : Sec RD V ≃ GenCut V :=
  (rdSecEquiv V).trans (Equiv.subtypeEquiv (namedPairEquiv V) fun c => by
    rw [namedPairEquiv_apply]
    exact cutBridge c)

theorem rdCutEquiv_val {V : Chart} (a : Sec RD V) :
    (rdCutEquiv V a).1 = (Lc ((Cuts.cutObject ltQ).arrow.hom.app (op V) a),
      Uc ((Cuts.cutObject ltQ).arrow.hom.app (op V) a)) :=
  namedPairEquiv_apply _

theorem secMap_res {F : Sh} {V W : Chart} (h : W ⟶ V) (s : Sec F V) :
    secMap (res F h s) = ysh.map h ≫ secMap s := by
  apply (secEquiv F W).injective
  rw [secEquiv_secMap, secEquiv_comp, secEquiv_apply]
  change res F h s = (secMap s).hom.app (op W) (𝟙 W ≫ h)
  rw [Category.id_comp, secMap_app]

theorem Lc_res {V W : Chart} (h : W ⟶ V) (c : Sec Γc V) :
    Lc (res Γc h c) = (Subobject.pullback (Qs ◁ ysh.map h)).obj (Lc c) := by
  rw [Lc, Lc, secMap_res, MonoidalCategory.whiskerLeft_comp, Subobject.pullback_comp]

theorem Uc_res {V W : Chart} (h : W ⟶ V) (c : Sec Γc V) :
    Uc (res Γc h c) = (Subobject.pullback (Qs ◁ ysh.map h)).obj (Uc c) := by
  rw [Uc, Uc, secMap_res, MonoidalCategory.whiskerLeft_comp, Subobject.pullback_comp]

/-- Restriction of generalized cuts corresponds to precomposition. -/
theorem homOfCut_pullback {V W : Chart} (h : W ⟶ V) (c : GenCut V) (c' : GenCut W)
    (hc' : c'.1 = ((Subobject.pullback (Qs ◁ ysh.map h)).obj c.1.1,
      (Subobject.pullback (Qs ◁ ysh.map h)).obj c.1.2)) :
    homOfCut c' = h ≫ homOfCut c := by
  have e : c' = cutOfHom (h ≫ homOfCut c) := by
    apply Subtype.ext
    rw [hc', ← cutOfHom_homOfCut c]
    change ((Subobject.pullback (Qs ◁ ysh.map h)).obj (lowerSub (homOfCut c)),
      (Subobject.pullback (Qs ◁ ysh.map h)).obj (upperSub (homOfCut c))) = _
    rw [lowerSub_pullback, upperSub_pullback, homOfCut_cutOfHom]
    rfl
  rw [e, homOfCut_cutOfHom]

/-- **Sections of `R_D` are the locale maps to `ℝ`.** -/
def rdHomEquiv (V : Chart) : Sec RD V ≃ (V ⟶ real) := (rdCutEquiv V).trans (cutEquiv V)

theorem rdHomEquiv_res {V W : Chart} (h : W ⟶ V) (a : Sec RD V) :
    rdHomEquiv W (res RD h a) = h ≫ rdHomEquiv V a := by
  apply homOfCut_pullback h
  rw [rdCutEquiv_val, rdCutEquiv_val, res_hom, Lc_res, Uc_res]

/-- The componentwise bijections `R_D(V) ≃ yℝ(V)`. -/
def rdYrealEquiv (V : Chart) : Sec RD V ≃ Sec (ysh.obj real) V := rdHomEquiv V

theorem rdYrealEquiv_res {V W : Chart} (h : W ⟶ V) (a : Sec RD V) :
    rdYrealEquiv W (res RD h a) = res _ h (rdYrealEquiv V a) :=
  rdHomEquiv_res h a

/-- **The internal Dedekind real object is the represented real line**: a natural
isomorphism of sheaves `R_D ≅ yℝ`. -/
def rdIso : RD ≅ ysh.obj real :=
  (fullyFaithfulSheafToPresheaf topology Type).preimageIso
    (NatIso.ofComponents (fun V => (rdYrealEquiv V.unop).toIso) fun {V V'} f => by
      ext a
      exact rdYrealEquiv_res f.unop a)

theorem rdIso_hom_app {V : Chart} (a : Sec RD V) :
    secHom (rdIso.hom.hom.app (op V) a) = rdHomEquiv V a := rfl

end Chart

end PointlessEnd
