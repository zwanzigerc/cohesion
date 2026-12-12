import RealContinuity.SheafSeparator
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Subobject.Lattice
import ToposPort.ClassifierLogic
import ToposPort.SubobjectQuantification
import RealContinuity.DedekindCuts

/-!
# The internal logic of the countermodel, by sections

For a sheaf `F` on the stages, a subobject `S ⊆ F` is determined by which sections
lie in it: `smem S V s` iff `s ∈ F(V)` is in the image of `S(V) → F(V)`. These
membership predicates are exactly the *local predicates*: stable under
restriction, and holding at `s` as soon as they hold on a covering sieve.

Every operation used to interpret the cut axioms is computed explicitly:

* pullback is substitution, and meets and `⊤` are pointwise;
* `⊥` is the empty predicate (covering sieves are nonempty);
* joins are *local* disjunction, and images `∃_g` are *local* existence;
* Heyting implication is: for every restriction, the antecedent implies the consequent;
* universal quantification `∀_g` (the right adjoint of pullback) is: for every
  restriction and every lift along `g`.

Each identification is obtained from the defining universal property (the
Galois connection or adjunction), not assumed.
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite

namespace RealContinuity

namespace Stage

/-! ### Sections, restriction, and the sheaf property -/

/-- Sections of a sheaf at a stage. -/
abbrev Sec (F : Sh) (V : Stage) : Type := F.obj.obj (op V)

/-- Restriction of sections along a map of stages. -/
def res (F : Sh) {V W : Stage} (f : W ⟶ V) (s : Sec F V) : Sec F W := F.obj.map f.op s

theorem res_comp (F : Sh) {U V W : Stage} (f : U ⟶ V) (g : V ⟶ W) (s : Sec F W) :
    res F (f ≫ g) s = res F f (res F g s) := by
  unfold res
  rw [op_comp, Functor.map_comp_apply]

theorem res_id (F : Sh) {V : Stage} (s : Sec F V) : res F (𝟙 V) s = s := by
  unfold res
  rw [op_id, F.obj.map_id]
  rfl

theorem res_hom {F G : Sh} (α : F ⟶ G) {V W : Stage} (f : W ⟶ V) (s : Sec F V) :
    α.hom.app (op W) (res F f s) = res G f (α.hom.app (op V) s) :=
  NatTrans.naturality_apply α.hom f.op s

theorem sheaf_isSheaf (F : Sh) : Presieve.IsSheaf topology F.obj :=
  (isSheaf_iff_isSheaf_of_type topology F.obj).mp F.property

/-- Sections agreeing on a covering sieve are equal. -/
theorem sec_ext (F : Sh) {V : Stage} {R : Sieve V} (hR : R ∈ topology V) {s t : Sec F V}
    (h : ∀ ⦃W⦄ (f : W ⟶ V), R f → res F f s = res F f t) : s = t :=
  (sheaf_isSheaf F R hR).isSeparatedFor.ext fun _ f hf => h f hf

/-- Compatible families on a covering sieve glue. -/
theorem sec_glue (F : Sh) {V : Stage} {R : Sieve V} (hR : R ∈ topology V)
    (x : ∀ ⦃W⦄ (f : W ⟶ V), R f → Sec F W)
    (hx : ∀ ⦃W₁ W₂ Z : Stage⦄ (g₁ : Z ⟶ W₁) (g₂ : Z ⟶ W₂) ⦃f₁ : W₁ ⟶ V⦄ ⦃f₂ : W₂ ⟶ V⦄
      (h₁ : R f₁) (h₂ : R f₂), g₁ ≫ f₁ = g₂ ≫ f₂ → res F g₁ (x f₁ h₁) = res F g₂ (x f₂ h₂)) :
    ∃ s, ∀ ⦃W⦄ (f : W ⟶ V) (hf : R f), res F f s = x f hf := by
  obtain ⟨s, hs, -⟩ := sheaf_isSheaf F R hR x hx
  exact ⟨s, fun W f hf => hs f hf⟩

/-- Covering sieves are nonempty (stages are nonempty). -/
theorem cover_nonempty {V : Stage} {R : Sieve V} (hR : R ∈ topology V) :
    ∃ (W : Stage) (f : W ⟶ V), R f := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V.X)
  obtain ⟨W, h, hRh, -, -⟩ := (mem_topology.mp hR) v
  exact ⟨W, h, hRh⟩

/-- Covering sieves of the point contain the identity. -/
theorem point_cover {R : Sieve point} (hR : R ∈ topology point) : R (𝟙 point) := by
  obtain ⟨W, h, hRh⟩ := cover_nonempty hR
  obtain ⟨w⟩ := (inferInstance : Nonempty W.X)
  have : pointAt w ≫ h = 𝟙 point := toPoint_eq _ |>.trans (toPoint_eq _).symm
  rw [← this]
  exact R.downward_closed hRh _

/-! ### Local predicates -/

/-- A predicate on sections. -/
abbrev SecPred (F : Sh) : Type := ∀ V : Stage, Sec F V → Prop

/-- Stability under restriction. -/
def RestrictClosed {F : Sh} (P : SecPred F) : Prop :=
  ∀ ⦃V W : Stage⦄ (f : W ⟶ V) (s : Sec F V), P V s → P W (res F f s)

/-- `P` holds locally at `s`: on some covering sieve. -/
def Loc {F : Sh} (P : SecPred F) (V : Stage) (s : Sec F V) : Prop :=
  ∃ R : Sieve V, R ∈ topology V ∧ ∀ ⦃W⦄ (f : W ⟶ V), R f → P W (res F f s)

/-- Local predicates: stable under restriction and of local character. -/
structure IsLocalPred {F : Sh} (P : SecPred F) : Prop where
  restrict : RestrictClosed P
  loc : ∀ ⦃V⦄ (s : Sec F V), Loc P V s → P V s

theorem loc_of {F : Sh} {P : SecPred F} (hP : RestrictClosed P) {V : Stage} {s : Sec F V}
    (h : P V s) : Loc P V s :=
  ⟨⊤, topology.top_mem V, fun _ f _ => hP f s h⟩

theorem loc_mono {F : Sh} {P P' : SecPred F} (hPP' : ∀ V s, P V s → P' V s) {V : Stage}
    {s : Sec F V} (h : Loc P V s) : Loc P' V s := by
  obtain ⟨R, hR, hP⟩ := h
  exact ⟨R, hR, fun W f hf => hPP' W _ (hP f hf)⟩

theorem loc_restrictClosed {F : Sh} (P : SecPred F) : RestrictClosed (Loc P) := by
  rintro V W g s ⟨R, hR, hP⟩
  refine ⟨R.pullback g, topology.pullback_stable g hR, fun Z f hf => ?_⟩
  rw [← res_comp]
  exact hP (f ≫ g) hf

theorem loc_loc {F : Sh} (P : SecPred F) {V : Stage} {s : Sec F V} (h : Loc (Loc P) V s) :
    Loc P V s := by
  obtain ⟨R, hR, hP⟩ := h
  choose R' hR' hP' using hP
  refine ⟨Sieve.bind R.arrows fun W f hf => R' f hf,
    topology.bind_covering hR fun W f hf => hR' f hf, ?_⟩
  intro Z g hg
  obtain ⟨W, g', f, hf, hg', rfl⟩ := hg
  rw [res_comp]
  exact hP' f hf g' hg'

theorem isLocalPred_loc {F : Sh} (P : SecPred F) : IsLocalPred (Loc P) :=
  ⟨loc_restrictClosed P, fun _ _ h => loc_loc P h⟩

theorem IsLocalPred.loc_iff {F : Sh} {P : SecPred F} (hP : IsLocalPred P) {V : Stage}
    {s : Sec F V} : Loc P V s ↔ P V s :=
  ⟨fun h => hP.loc s h, fun h => loc_of hP.restrict h⟩

/-! ### Sections as maps from representables -/

/-- Sections at `V` are maps from the representable `y V`. -/
def secEquiv (F : Sh) (V : Stage) : (ysh.obj V ⟶ F) ≃ Sec F V :=
  Sheaf.homEquiv.trans yonedaEquiv

/-- The map `y V ⟶ F` of a section. -/
def secMap {F : Sh} {V : Stage} (s : Sec F V) : ysh.obj V ⟶ F := (secEquiv F V).symm s

theorem secEquiv_apply {F : Sh} {V : Stage} (φ : ysh.obj V ⟶ F) :
    secEquiv F V φ = φ.hom.app (op V) (𝟙 V) := rfl

theorem secEquiv_secMap {F : Sh} {V : Stage} (s : Sec F V) : secEquiv F V (secMap s) = s :=
  (secEquiv F V).apply_symm_apply s

theorem secMap_secEquiv {F : Sh} {V : Stage} (φ : ysh.obj V ⟶ F) : secMap (secEquiv F V φ) = φ :=
  (secEquiv F V).symm_apply_apply φ

theorem secEquiv_comp {F G : Sh} {V : Stage} (φ : ysh.obj V ⟶ F) (α : F ⟶ G) :
    secEquiv G V (φ ≫ α) = α.hom.app (op V) (secEquiv F V φ) := rfl

theorem secMap_comp {F G : Sh} {V : Stage} (s : Sec F V) (α : F ⟶ G) :
    secMap s ≫ α = secMap (α.hom.app (op V) s) := by
  apply (secEquiv G V).injective
  rw [secEquiv_comp, secEquiv_secMap, secEquiv_secMap]

theorem secMap_app {F : Sh} {V W : Stage} (s : Sec F V) (f : W ⟶ V) :
    (secMap s).hom.app (op W) f = res F f s := by
  exact yonedaEquiv_symm_app_apply s (op W) f

/-! ### Membership in subobjects -/

/-- A section lies in a subobject. -/
def smem {F : Sh} (S : Subobject F) (V : Stage) (s : Sec F V) : Prop :=
  ∃ a : Sec (Subobject.underlying.obj S) V, S.arrow.hom.app (op V) a = s

theorem factors_iff_smem {F : Sh} (S : Subobject F) {V : Stage} (s : Sec F V) :
    S.Factors (secMap s) ↔ smem S V s := by
  rw [Subobject.factors_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.hom.app (op V) (𝟙 V), ?_⟩
    have h1 : S.arrow.hom.app (op V) (g.hom.app (op V) (𝟙 V)) =
        (secMap s).hom.app (op V) (𝟙 V) :=
      congrArg (fun φ : ysh.obj V ⟶ F => φ.hom.app (op V) (𝟙 V)) hg
    rw [h1, secMap_app, res_id]
  · rintro ⟨a, rfl⟩
    exact ⟨secMap a, secMap_comp a S.arrow⟩

theorem arrow_injective {F : Sh} (S : Subobject F) (V : Stage) :
    Function.Injective (S.arrow.hom.app (op V)) := by
  intro a b hab
  have : secMap a ≫ S.arrow = secMap b ≫ S.arrow := by
    rw [secMap_comp, secMap_comp, hab]
  have := (cancel_mono S.arrow).mp this
  rw [← secEquiv_secMap a, ← secEquiv_secMap b, this]

theorem smem_restrict {F : Sh} (S : Subobject F) : RestrictClosed (smem S) := by
  rintro V W f _ ⟨a, rfl⟩
  exact ⟨res _ f a, res_hom S.arrow f a⟩

theorem smem_loc {F : Sh} (S : Subobject F) {V : Stage} {s : Sec F V} (h : Loc (smem S) V s) :
    smem S V s := by
  obtain ⟨R, hR, hS⟩ := h
  choose a ha using hS
  have hcompat : ∀ ⦃W₁ W₂ Z : Stage⦄ (g₁ : Z ⟶ W₁) (g₂ : Z ⟶ W₂) ⦃f₁ : W₁ ⟶ V⦄ ⦃f₂ : W₂ ⟶ V⦄
      (h₁ : R f₁) (h₂ : R f₂), g₁ ≫ f₁ = g₂ ≫ f₂ →
        res (Subobject.underlying.obj S) g₁ (a f₁ h₁) = res _ g₂ (a f₂ h₂) := by
    intro W₁ W₂ Z g₁ g₂ f₁ f₂ h₁ h₂ he
    apply arrow_injective S Z
    rw [res_hom, res_hom, ha, ha, ← res_comp, ← res_comp, he]
  obtain ⟨b, hb⟩ := sec_glue _ hR a hcompat
  refine ⟨b, sec_ext F hR fun W f hf => ?_⟩
  rw [← res_hom, hb f hf, ha]

theorem isLocalPred_smem {F : Sh} (S : Subobject F) : IsLocalPred (smem S) :=
  ⟨smem_restrict S, fun _ _ h => smem_loc S h⟩

/-- Order of subobjects is inclusion of memberships. -/
theorem le_iff_smem {F : Sh} {S T : Subobject F} :
    S ≤ T ↔ ∀ V s, smem S V s → smem T V s := by
  constructor
  · rintro h V _ ⟨a, rfl⟩
    refine ⟨(Subobject.ofLE S T h).hom.app (op V) a, ?_⟩
    rw [← types_comp_apply ((Subobject.ofLE S T h).hom.app (op V)) (T.arrow.hom.app (op V)),
      ← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Subobject.ofLE_arrow]
  · intro h
    choose b hb using fun V (a : Sec (Subobject.underlying.obj S) V) =>
      h V (S.arrow.hom.app (op V) a) ⟨a, rfl⟩
    let ψ : Subobject.underlying.obj S ⟶ Subobject.underlying.obj T :=
      ObjectProperty.homMk {
        app := fun V => ↾fun a => b V.unop a
        naturality := fun V V' f => by
          ext a
          apply arrow_injective T V'.unop
          have e1 : T.arrow.hom.app (op V'.unop) (b V'.unop (res _ f.unop a)) =
              S.arrow.hom.app (op V'.unop) (res _ f.unop a) := hb _ _
          have e2 : T.arrow.hom.app (op V'.unop) (res _ f.unop (b V.unop a)) =
              res F f.unop (S.arrow.hom.app (op V.unop) a) := by
            rw [res_hom, hb]
          exact e1.trans ((res_hom S.arrow f.unop a).trans e2.symm) }
    refine Subobject.le_of_comm ψ ?_
    apply ObjectProperty.hom_ext
    ext V a
    exact hb V.unop a

theorem ext_smem {F : Sh} {S T : Subobject F} (h : ∀ V s, smem S V s ↔ smem T V s) : S = T :=
  le_antisymm (le_iff_smem.mpr fun V s => (h V s).mp) (le_iff_smem.mpr fun V s => (h V s).mpr)

/-! ### Subobjects from local predicates -/

/-- The subsheaf of sections satisfying a local predicate. -/
def predSheaf (F : Sh) (P : SecPred F) (hP : IsLocalPred P) : Sh where
  obj := {
    obj := fun V => {s : Sec F V.unop // P V.unop s}
    map := fun f => ↾fun s => ⟨res F f.unop s.1, hP.restrict f.unop s.1 s.2⟩
    map_id := fun V => by
      ext s
      exact res_id F s.1
    map_comp := fun f g => by
      ext s
      exact res_comp F g.unop f.unop s.1 }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro V R hR x hx
    have hx' : ∀ ⦃W₁ W₂ Z : Stage⦄ (g₁ : Z ⟶ W₁) (g₂ : Z ⟶ W₂) ⦃f₁ : W₁ ⟶ V⦄
        ⦃f₂ : W₂ ⟶ V⦄ (h₁ : R f₁) (h₂ : R f₂), g₁ ≫ f₁ = g₂ ≫ f₂ →
          res F g₁ (x f₁ h₁).1 = res F g₂ (x f₂ h₂).1 := by
      intro W₁ W₂ Z g₁ g₂ f₁ f₂ h₁ h₂ he
      exact congrArg Subtype.val (hx g₁ g₂ h₁ h₂ he)
    obtain ⟨s, hs⟩ := sec_glue F hR (fun W f hf => (x f hf).1) hx'
    have hPs : P V s := hP.loc s ⟨R, hR, fun W f hf => by rw [hs f hf]; exact (x f hf).2⟩
    refine ⟨⟨s, hPs⟩, fun W f hf => Subtype.ext (hs f hf), fun t ht => Subtype.ext ?_⟩
    exact sec_ext F hR fun W f hf => (congrArg Subtype.val (ht f hf)).trans (hs f hf).symm

/-- The inclusion of the subsheaf. -/
def predι (F : Sh) (P : SecPred F) (hP : IsLocalPred P) : predSheaf F P hP ⟶ F :=
  ObjectProperty.homMk { app := fun _ => ↾Subtype.val }

instance (F : Sh) (P : SecPred F) (hP : IsLocalPred P) : Mono (predι F P hP) := by
  have : ∀ V, Mono ((predι F P hP).hom.app V) := fun V =>
    (mono_iff_injective _).mpr Subtype.val_injective
  have : Mono (predι F P hP).hom := NatTrans.mono_of_mono_app (predι F P hP).hom
  exact Sheaf.Hom.mono_of_presheaf_mono topology Type (predι F P hP)

/-- The subobject of a local predicate. -/
def ofPred {F : Sh} (P : SecPred F) (hP : IsLocalPred P) : Subobject F :=
  Subobject.mk (predι F P hP)

theorem smem_ofPred {F : Sh} {P : SecPred F} (hP : IsLocalPred P) {V : Stage} {s : Sec F V} :
    smem (ofPred P hP) V s ↔ P V s := by
  have e := Subobject.underlyingIso_arrow (predι F P hP)
  constructor
  · rintro ⟨a, rfl⟩
    have : (Subobject.mk (predι F P hP)).arrow =
        (Subobject.underlyingIso (predι F P hP)).hom ≫ predι F P hP :=
      (Iso.inv_comp_eq _).mp e
    change P V ((Subobject.mk (predι F P hP)).arrow.hom.app (op V) a)
    rw [this]
    exact ((Subobject.underlyingIso (predι F P hP)).hom.hom.app (op V) a).2
  · intro h
    refine ⟨(Subobject.underlyingIso (predι F P hP)).inv.hom.app (op V) ⟨s, h⟩, ?_⟩
    change ((Subobject.underlyingIso (predι F P hP)).inv ≫
      (Subobject.mk (predι F P hP)).arrow).hom.app (op V) ⟨s, h⟩ = s
    rw [e]
    rfl

theorem eq_ofPred {F : Sh} {S : Subobject F} {P : SecPred F} (hP : IsLocalPred P)
    (h : ∀ V s, smem S V s ↔ P V s) : S = ofPred P hP :=
  ext_smem fun V s => (h V s).trans (smem_ofPred hP).symm

/-! ### The connectives -/

theorem smem_pullback {F G : Sh} (g : F ⟶ G) (T : Subobject G) {V : Stage} (s : Sec F V) :
    smem ((Subobject.pullback g).obj T) V s ↔ smem T V (g.hom.app (op V) s) := by
  rw [← factors_iff_smem, Limits.pullback_factors_iff, secMap_comp, factors_iff_smem]

theorem smem_inf {F : Sh} (S T : Subobject F) {V : Stage} (s : Sec F V) :
    smem (S ⊓ T) V s ↔ smem S V s ∧ smem T V s := by
  rw [← factors_iff_smem, Subobject.inf_factors, factors_iff_smem, factors_iff_smem]

theorem smem_top {F : Sh} {V : Stage} (s : Sec F V) : smem (⊤ : Subobject F) V s := by
  rw [← factors_iff_smem]
  exact Subobject.top_factors _

theorem isLocalPred_false (F : Sh) : IsLocalPred (fun (V : Stage) (_ : Sec F V) => False) where
  restrict := fun _ _ _ _ h => h
  loc := fun V s ⟨R, hR, h⟩ => by
    obtain ⟨W, f, hf⟩ := cover_nonempty hR
    exact h f hf

theorem smem_bot {F : Sh} {V : Stage} (s : Sec F V) : ¬ smem (⊥ : Subobject F) V s := by
  have : (⊥ : Subobject F) = ofPred _ (isLocalPred_false F) :=
    le_antisymm bot_le (le_iff_smem.mpr fun V s h => (smem_ofPred _).mp h |>.elim)
  rw [this, smem_ofPred]
  exact id

theorem eq_bot_iff_smem {F : Sh} (S : Subobject F) : S = ⊥ ↔ ∀ V s, ¬ smem S V s := by
  constructor
  · rintro rfl V s
    exact smem_bot s
  · intro h
    exact le_antisymm (le_iff_smem.mpr fun V s hs => absurd hs (h V s)) bot_le

theorem eq_top_iff_smem {F : Sh} (S : Subobject F) : S = ⊤ ↔ ∀ V s, smem S V s := by
  constructor
  · rintro rfl V s
    exact smem_top s
  · intro h
    exact le_antisymm le_top (le_iff_smem.mpr fun V s _ => h V s)

theorem restrictClosed_or {F : Sh} (S T : Subobject F) :
    RestrictClosed (fun V (s : Sec F V) => smem S V s ∨ smem T V s) := by
  rintro V W f s (h | h)
  · exact Or.inl (smem_restrict S f s h)
  · exact Or.inr (smem_restrict T f s h)

/-- **Joins are local disjunction.** -/
theorem smem_sup {F : Sh} (S T : Subobject F) {V : Stage} (s : Sec F V) :
    smem (S ⊔ T) V s ↔ Loc (fun V (s : Sec F V) => smem S V s ∨ smem T V s) V s := by
  have key : S ⊔ T = ofPred _ (isLocalPred_loc fun V (s : Sec F V) => smem S V s ∨ smem T V s) := by
    apply le_antisymm
    · apply sup_le
      · exact le_iff_smem.mpr fun V s h => smem_ofPred _ |>.mpr
          (loc_of (restrictClosed_or S T) (Or.inl h))
      · exact le_iff_smem.mpr fun V s h => smem_ofPred _ |>.mpr
          (loc_of (restrictClosed_or S T) (Or.inr h))
    · refine le_iff_smem.mpr fun V s h => ?_
      rw [smem_ofPred] at h
      apply smem_loc
      refine loc_mono (fun W t ht => ?_) h
      rcases ht with ht | ht
      · exact le_iff_smem.mp le_sup_left W t ht
      · exact le_iff_smem.mp le_sup_right W t ht
  rw [key, smem_ofPred]

/-- Local existence of a lift along `g` into `S`. -/
def liftPred {F G : Sh} (g : F ⟶ G) (S : Subobject F) : SecPred G :=
  fun W t => ∃ u, smem S W u ∧ g.hom.app (op W) u = t

theorem restrictClosed_liftPred {F G : Sh} (g : F ⟶ G) (S : Subobject F) :
    RestrictClosed (liftPred g S) := by
  rintro V W f _ ⟨u, hu, rfl⟩
  exact ⟨res F f u, smem_restrict S f u hu, res_hom g f u⟩

/-- **Images are local existence.** -/
theorem smem_exists {F G : Sh} (g : F ⟶ G) (S : Subobject F) {V : Stage} (t : Sec G V) :
    smem ((Subobject.exists g).obj S) V t ↔ Loc (liftPred g S) V t := by
  have key : (Subobject.exists g).obj S = ofPred _ (isLocalPred_loc (liftPred g S)) := by
    apply le_antisymm
    · refine le_trans ((Subobject.exists g).monotone ?_) (Subobject.exists_pullback_le g _)
      refine le_iff_smem.mpr fun W u hu => ?_
      rw [smem_pullback, smem_ofPred]
      exact loc_of (restrictClosed_liftPred g S) ⟨u, hu, rfl⟩
    · refine le_iff_smem.mpr fun W t h => ?_
      rw [smem_ofPred] at h
      apply smem_loc
      refine loc_mono (fun Z t' ht' => ?_) h
      obtain ⟨u, hu, rfl⟩ := ht'
      have := le_iff_smem.mp (Subobject.le_pullback_exists g S) Z u hu
      rwa [smem_pullback] at this
  rw [key, smem_ofPred]

/-- **Heyting implication**: for every restriction, the antecedent implies the
consequent. -/
theorem smem_implication {F : Sh} (A B : Subobject F) {V : Stage} (s : Sec F V) :
    smem (ToposPort.ClassifierLogic.implication A B) V s ↔
      ∀ ⦃W⦄ (f : W ⟶ V), smem A W (res F f s) → smem B W (res F f s) := by
  let P : SecPred F := fun V s => ∀ ⦃W⦄ (f : W ⟶ V), smem A W (res F f s) → smem B W (res F f s)
  have hP : IsLocalPred P := by
    refine ⟨fun V W g s h Z f hA => ?_, fun V s ⟨R, hR, h⟩ W f hA => ?_⟩
    · rw [← res_comp] at hA ⊢
      exact h (f ≫ g) hA
    · refine smem_loc B ⟨R.pullback f, topology.pullback_stable f hR, fun Z k hk => ?_⟩
      have := h (k ≫ f) hk (𝟙 Z)
      rw [res_id] at this
      rw [← res_comp]
      exact this (by rw [res_comp]; exact smem_restrict A k _ hA)
  have key : ToposPort.ClassifierLogic.implication A B = ofPred P hP := by
    apply le_antisymm
    · refine le_iff_smem.mpr fun V s h => (smem_ofPred hP).mpr fun W f hA => ?_
      have h' := smem_restrict _ f s h
      have := le_iff_smem.mp ((ToposPort.ClassifierLogic.le_implication_iff _ A B).mp le_rfl) W
        (res F f s) ((smem_inf _ _ _).mpr ⟨h', hA⟩)
      exact this
    · rw [ToposPort.ClassifierLogic.le_implication_iff]
      refine le_iff_smem.mpr fun V s h => ?_
      rw [smem_inf, smem_ofPred] at h
      have := h.1 (𝟙 V)
      rw [res_id] at this
      exact this h.2
  rw [key, smem_ofPred]

/-- **Universal quantification** along `g` (the right adjoint of pullback): for every
restriction and every lift. -/
theorem smem_forall {F G : Sh} (g : F ⟶ G) (ψ : Subobject F) {V : Stage} (s : Sec G V) :
    smem (Cuts.forallAlong g ψ) V s ↔
      ∀ ⦃W⦄ (f : W ⟶ V) (t : Sec F W), g.hom.app (op W) t = res G f s → smem ψ W t := by
  let P : SecPred G := fun V s =>
    ∀ ⦃W⦄ (f : W ⟶ V) (t : Sec F W), g.hom.app (op W) t = res G f s → smem ψ W t
  have hP : IsLocalPred P := by
    refine ⟨fun V W k s h Z f t ht => ?_, fun V s ⟨R, hR, h⟩ W f t ht => ?_⟩
    · rw [← res_comp] at ht
      exact h (f ≫ k) t ht
    · refine smem_loc ψ ⟨R.pullback f, topology.pullback_stable f hR, fun Z k hk => ?_⟩
      refine h (k ≫ f) hk (𝟙 Z) (res F k t) ?_
      rw [res_id, res_hom, ht, ← res_comp]
  have := ToposPort.elementaryTopos_pullback_isLeftAdjoint g
  have adj := ToposPort.subobjectPullbackForallAdj g
  have key : Cuts.forallAlong g ψ = ofPred P hP := by
    apply le_antisymm
    · refine le_iff_smem.mpr fun V s h => (smem_ofPred hP).mpr fun W f t ht => ?_
      have h' := smem_restrict _ f s h
      rw [← ht] at h'
      have hle : (Subobject.pullback g).obj (Cuts.forallAlong g ψ) ≤ ψ :=
        (adj.homEquiv _ _).symm (𝟙 _) |>.le
      exact le_iff_smem.mp hle W t ((smem_pullback g _ t).mpr h')
    · have : (Subobject.pullback g).obj (ofPred P hP) ≤ ψ := by
        refine le_iff_smem.mpr fun V t h => ?_
        rw [smem_pullback, smem_ofPred] at h
        have := h (𝟙 V) t (by rw [res_id])
        exact this
      exact (adj.homEquiv _ _ this.hom).le
  rw [key, smem_ofPred]

end Stage

end RealContinuity
