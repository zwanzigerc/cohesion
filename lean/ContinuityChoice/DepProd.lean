import ContinuityChoice.Sharp

/-!
# Dependent products of sheaves

For maps `p : A ⟶ Γ` and `q : B ⟶ A` of sheaves on the site of stages we construct the dependent
product `Π_p B ⟶ Γ` explicitly (`PiSh`, `piπ`), prove that it is a sheaf, and prove its
universal property: for every pullback square `P' = Y ×_Γ A`, maps `Y ⟶ Π_p B` over `Γ`
correspond to maps `P' ⟶ B` over `A` (`piHomEquiv`), naturally in `Y` (`piUnlift_natural`). So
`Π_p B` is the value at `B` of the right adjoint of pullback along `p`.

A section of `Π_p B` at a stage `W` is a section `γ` of `Γ` at `W` together with a natural family
of sections of `B` over the fibres of `p` above `γ` (`Fam`): for every restriction `k : W' ⟶ W` and
every `a : A(W')` with `p a = γ|_k`, a section `b : B(W')` with `q b = a`, natural in `W'`.

For a subobject `S ⊆ A`, the image of `Π_p S ⟶ Γ` is `∀_p S` (`exists_piπ_arrow`): the dependent
product of a family of propositions is universal quantification.

The construction uses only the sheaf-logic interface of `RealContinuity.SheafLogic`; it is the
construction of `PointlessEnd.DepProd`, transported to the site of stages.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity RealContinuity.Stage

namespace ContinuityChoice

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

section DepProd

variable {Γ A B : Sh} (p : A ⟶ Γ) (q : B ⟶ A)

/-- A natural family of sections of `B` over the fibres of `p` above `γ`. -/
structure Fam {W : Stage} (γ : Sec Γ W) where
  /-- The section over `a`, for `a` above `γ|_k`. -/
  val : ∀ ⦃W' : Stage⦄ (k : W' ⟶ W) (a : Sec A W'), p.hom.app (op W') a = res Γ k γ → Sec B W'
  over : ∀ ⦃W' : Stage⦄ (k : W' ⟶ W) (a : Sec A W') (h : p.hom.app (op W') a = res Γ k γ),
    q.hom.app (op W') (val k a h) = a
  nat : ∀ ⦃W' W'' : Stage⦄ (k : W' ⟶ W) (k' : W'' ⟶ W') (a : Sec A W')
    (h : p.hom.app (op W') a = res Γ k γ)
    (h' : p.hom.app (op W'') (res A k' a) = res Γ (k' ≫ k) γ),
    val (k' ≫ k) (res A k' a) h' = res B k' (val k a h)

variable {p q}

theorem Fam.val_congr {W : Stage} {γ : Sec Γ W} (F : Fam p q γ) {W' : Stage} {k k' : W' ⟶ W}
    {a a' : Sec A W'} (hk : k = k') (ha : a = a') {h : p.hom.app (op W') a = res Γ k γ}
    {h' : p.hom.app (op W') a' = res Γ k' γ} : F.val k a h = F.val k' a' h' := by
  subst hk ha
  rfl

/-- Restriction of a family along `m : W₂ ⟶ W`. -/
def Fam.rest {W W₂ : Stage} (m : W₂ ⟶ W) {γ : Sec Γ W} (F : Fam p q γ) :
    Fam p q (res Γ m γ) where
  val _ k a h := F.val (k ≫ m) a (by rw [res_comp]; exact h)
  over _ k a h := F.over _ _ _
  nat _ _ k k' a h h' := by
    have h2 : p.hom.app _ (res A k' a) = res Γ (k' ≫ k ≫ m) γ := by
      rw [h', ← res_comp, Category.assoc]
    exact (F.val_congr (Category.assoc _ _ _) rfl).trans
      (F.nat (k ≫ m) k' a (by rw [res_comp]; exact h) h2)

theorem Fam.rest_val {W W₂ : Stage} (m : W₂ ⟶ W) {γ : Sec Γ W} (F : Fam p q γ) {W' : Stage}
    (k : W' ⟶ W₂) (a : Sec A W') (h : p.hom.app (op W') a = res Γ k (res Γ m γ)) :
    (F.rest m).val k a h = F.val (k ≫ m) a (by rw [res_comp]; exact h) := rfl

/-- Restriction of a value of a family. -/
theorem Fam.res_val {W : Stage} {γ : Sec Γ W} (F : Fam p q γ) {W' W'' : Stage} (k : W' ⟶ W)
    (k' : W'' ⟶ W') (a : Sec A W') (h : p.hom.app (op W') a = res Γ k γ) :
    res B k' (F.val k a h) = F.val (k' ≫ k) (res A k' a) (by rw [res_hom, h, ← res_comp]) :=
  (F.nat k k' a h _).symm

variable (p q) in
/-- Sections of the dependent product at `W`. -/
def PiSec (W : Stage) : Type := Σ γ : Sec Γ W, Fam p q γ

theorem PiSec.ext {W : Stage} {x y : PiSec p q W} (h1 : x.1 = y.1)
    (h2 : ∀ ⦃W' : Stage⦄ (k : W' ⟶ W) (a : Sec A W') (h : p.hom.app (op W') a = res Γ k x.1)
      (h' : p.hom.app (op W') a = res Γ k y.1), x.2.val k a h = y.2.val k a h') : x = y := by
  obtain ⟨γ, F⟩ := x
  obtain ⟨γ', F'⟩ := y
  dsimp only at h1 h2
  subst h1
  obtain ⟨v, o, n⟩ := F
  obtain ⟨v', o', n'⟩ := F'
  have : v = v' := by
    funext W' k a h
    exact h2 k a h h
  subst this
  rfl

theorem PiSec.val_eq {W : Stage} {x y : PiSec p q W} (e : x = y) {W' : Stage} (k : W' ⟶ W)
    (a : Sec A W') {h : p.hom.app (op W') a = res Γ k x.1}
    {h' : p.hom.app (op W') a = res Γ k y.1} : x.2.val k a h = y.2.val k a h' := by
  subst e
  rfl

/-- Restriction of sections of the dependent product. -/
def PiSec.rest {W W₂ : Stage} (m : W₂ ⟶ W) (x : PiSec p q W) : PiSec p q W₂ :=
  ⟨res Γ m x.1, x.2.rest m⟩

theorem PiSec.val_of_rest_eq {W₁ W₂ Z : Stage} {x : PiSec p q W₁} {y : PiSec p q W₂}
    {g₁ : Z ⟶ W₁} {g₂ : Z ⟶ W₂} (e : x.rest g₁ = y.rest g₂) (c : Sec A Z)
    {h₁ : p.hom.app (op Z) c = res Γ g₁ x.1} {h₂ : p.hom.app (op Z) c = res Γ g₂ y.1} :
    x.2.val g₁ c h₁ = y.2.val g₂ c h₂ := by
  have := PiSec.val_eq e (𝟙 Z) c (h := by rw [res_id]; exact h₁) (h' := by rw [res_id]; exact h₂)
  calc x.2.val g₁ c h₁ = x.2.val (𝟙 Z ≫ g₁) c (by rw [Category.id_comp]; exact h₁) :=
        x.2.val_congr (Category.id_comp g₁).symm rfl
    _ = y.2.val (𝟙 Z ≫ g₂) c (by rw [Category.id_comp]; exact h₂) := this
    _ = y.2.val g₂ c h₂ := y.2.val_congr (Category.id_comp g₂) rfl

theorem PiSec.val_of_eq_rest {W W₂ W' : Stage} {x : PiSec p q W} {z : PiSec p q W₂}
    {m : W₂ ⟶ W} (e : x.rest m = z) {k : W' ⟶ W₂} {k' : W' ⟶ W} (hk : k' = k ≫ m)
    (c : Sec A W') {h : p.hom.app (op W') c = res Γ k' x.1}
    {h' : p.hom.app (op W') c = res Γ k z.1} : x.2.val k' c h = z.2.val k c h' := by
  subst hk e
  rfl

theorem PiSec.val_of_eq_rest' {W W₂ W' : Stage} {x : PiSec p q W} {z : PiSec p q W₂}
    {m : W₂ ⟶ W} (e : x.rest m = z) {k : W' ⟶ W₂} {k' : W' ⟶ W} (hk : k' = k ≫ m)
    {c c' : Sec A W'} (hc : c = c') {h : p.hom.app (op W') c = res Γ k' x.1}
    {h' : p.hom.app (op W') c' = res Γ k z.1} : x.2.val k' c h = z.2.val k c' h' := by
  subst hk e hc
  rfl

variable (p q) in
/-- The dependent product, as a presheaf. -/
def piPre : Stageᵒᵖ ⥤ Type where
  obj W := PiSec p q W.unop
  map f := ↾fun x => x.rest f.unop
  map_id W := ConcreteCategory.hom_ext _ _ fun x => by
    refine PiSec.ext (res_id Γ x.1) fun W' k a h h' => ?_
    exact x.2.val_congr (Category.comp_id k) rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    refine PiSec.ext (res_comp Γ g.unop f.unop x.1) fun W' k a h h' => ?_
    exact x.2.val_congr (Category.assoc _ _ _).symm rfl

theorem piPre_map {W W₂ : Stage} (m : W₂ ⟶ W) (x : PiSec p q W) :
    (piPre p q).map m.op x = x.rest m := rfl

variable (p q) in
/-- **The dependent product is a sheaf.** -/
theorem piPre_isSheaf : Presieve.IsSheaf topology (piPre p q) := by
  intro V R hR x hx
  have hx' : ∀ ⦃W₁ W₂ Z : Stage⦄ (g₁ : Z ⟶ W₁) (g₂ : Z ⟶ W₂) ⦃f₁ : W₁ ⟶ V⦄ ⦃f₂ : W₂ ⟶ V⦄
      (h₁ : R f₁) (h₂ : R f₂), g₁ ≫ f₁ = g₂ ≫ f₂ → (x f₁ h₁).rest g₁ = (x f₂ h₂).rest g₂ :=
    fun _ _ _ g₁ g₂ _ _ h₁ h₂ he => hx g₁ g₂ h₁ h₂ he
  -- compatibility, at the level of the families
  have key : ∀ ⦃W₁ W₂ Z : Stage⦄ (g₁ : Z ⟶ W₁) (g₂ : Z ⟶ W₂) ⦃f₁ : W₁ ⟶ V⦄ ⦃f₂ : W₂ ⟶ V⦄
      (h₁ : R f₁) (h₂ : R f₂) {c₁ c₂ : Sec A Z}
      {hh₁ : p.hom.app (op Z) c₁ = res Γ g₁ (x f₁ h₁).1}
      {hh₂ : p.hom.app (op Z) c₂ = res Γ g₂ (x f₂ h₂).1},
      g₁ ≫ f₁ = g₂ ≫ f₂ → c₁ = c₂ → (x f₁ h₁).2.val g₁ c₁ hh₁ = (x f₂ h₂).2.val g₂ c₂ hh₂ := by
    intro W₁ W₂ Z g₁ g₂ f₁ f₂ h₁ h₂ c₁ c₂ hh₁ hh₂ he hc
    subst hc
    exact PiSec.val_of_rest_eq (hx' g₁ g₂ h₁ h₂ he) c₁
  -- glue the base sections
  obtain ⟨γ, hγ⟩ := sec_glue Γ hR (fun W f hf => (x f hf).1)
    fun _ _ _ g₁ g₂ _ _ h₁ h₂ he => congrArg Sigma.fst (hx' g₁ g₂ h₁ h₂ he)
  replace hγ : ∀ ⦃W : Stage⦄ (f : W ⟶ V) (hf : R f), res Γ f γ = (x f hf).1 := hγ
  have hloc : ∀ ⦃W' : Stage⦄ (k : W' ⟶ V) (a : Sec A W'), p.hom.app (op W') a = res Γ k γ →
      ∀ ⦃W'' : Stage⦄ (l : W'' ⟶ W') (hl : R (l ≫ k)),
        p.hom.app (op W'') (res A l a) = res Γ (𝟙 W'') (x (l ≫ k) hl).1 := by
    intro W' k a h W'' l hl
    rw [res_hom, h, ← res_comp, res_id, hγ]
  -- glue the sections of `B` over each point of each fibre
  have hb : ∀ ⦃W' : Stage⦄ (k : W' ⟶ V) (a : Sec A W') (h : p.hom.app (op W') a = res Γ k γ),
      ∃ s : Sec B W', ∀ ⦃W'' : Stage⦄ (l : W'' ⟶ W') (hl : R (l ≫ k)),
        res B l s = (x (l ≫ k) hl).2.val (𝟙 W'') (res A l a) (hloc k a h l hl) := by
    intro W' k a h
    refine sec_glue B (topology.pullback_stable k hR)
      (fun W'' l hl => (x (l ≫ k) hl).2.val (𝟙 W'') (res A l a) (hloc k a h l hl)) ?_
    intro Z₁ Z₂ Z g₁ g₂ l₁ l₂ hl₁ hl₂ he
    rw [Fam.res_val, Fam.res_val]
    refine key _ _ hl₁ hl₂ ?_ ?_
    · simp only [Category.comp_id]
      rw [← Category.assoc, he, Category.assoc]
    · rw [← res_comp, ← res_comp, he]
  choose σ hσ using hb
  have σ_over : ∀ ⦃W' : Stage⦄ (k : W' ⟶ V) (a : Sec A W')
      (h : p.hom.app (op W') a = res Γ k γ), q.hom.app (op W') (σ k a h) = a := by
    intro W' k a h
    refine sec_ext A (topology.pullback_stable k hR) fun W'' l hl => ?_
    rw [← res_hom, hσ k a h l hl]
    exact (x (l ≫ k) hl).2.over _ _ _
  have σ_nat : ∀ ⦃W' W'' : Stage⦄ (k : W' ⟶ V) (k' : W'' ⟶ W') (a : Sec A W')
      (h : p.hom.app (op W') a = res Γ k γ)
      (h' : p.hom.app (op W'') (res A k' a) = res Γ (k' ≫ k) γ),
      σ (k' ≫ k) (res A k' a) h' = res B k' (σ k a h) := by
    intro W' W'' k k' a h h'
    refine sec_ext B (topology.pullback_stable (k' ≫ k) hR) fun W₃ l hl => ?_
    have hl' : R ((l ≫ k') ≫ k) := by rw [Category.assoc]; exact hl
    rw [hσ (k' ≫ k) (res A k' a) h' l hl, ← res_comp B l k' (σ k a h),
      hσ k a h (l ≫ k') hl']
    refine key _ _ hl hl' ?_ ?_
    · simp
    · rw [res_comp]
  let F : Fam p q γ := ⟨σ, σ_over, σ_nat⟩
  refine ⟨⟨γ, F⟩, fun W f hf => ?_, fun y hy => ?_⟩
  · -- the glued section restricts to the given family
    refine PiSec.ext (hγ f hf) fun W' k a h h' => ?_
    change σ (k ≫ f) a _ = _
    refine sec_ext B (topology.pullback_stable (k ≫ f) hR) fun W'' l hl => ?_
    rw [hσ (k ≫ f) a _ l hl, Fam.res_val]
    exact key _ _ hl hf (by simp) rfl
  · -- uniqueness
    have hy' : ∀ ⦃W : Stage⦄ (f : W ⟶ V) (hf : R f), y.rest f = x f hf := fun W f hf => hy f hf
    refine PiSec.ext (sec_ext Γ hR fun W f hf => ?_) fun W' k a h h' => ?_
    · rw [hγ f hf]
      exact congrArg Sigma.fst (hy' f hf)
    · change _ = σ k a _
      refine sec_ext B (topology.pullback_stable k hR) fun W'' l hl => ?_
      rw [hσ k a _ l hl, Fam.res_val]
      exact PiSec.val_of_eq_rest (hy' (l ≫ k) hl) (Category.id_comp _).symm (res A l a)

variable (p q) in
/-- **The dependent product `Π_p B`**, as a sheaf. -/
def PiSh : Sh where
  obj := piPre p q
  property := (isSheaf_iff_isSheaf_of_type topology _).mpr (piPre_isSheaf p q)

variable (p q) in
/-- The projection `Π_p B ⟶ Γ`. -/
def piπ : PiSh p q ⟶ Γ :=
  ObjectProperty.homMk { app := fun _ => ↾fun x => x.1 }

theorem piπ_app {W : Stage} (x : PiSec p q W) : (piπ p q).hom.app (op W) x = x.1 := rfl

theorem res_piSh {W W₂ : Stage} (m : W₂ ⟶ W) (x : PiSec p q W) : res (PiSh p q) m x = x.rest m :=
  rfl

end DepProd

/-! ### Sections of pullbacks -/

section Pullback

variable {Γ A Y P' : Sh} {p : A ⟶ Γ} {y : Y ⟶ Γ} {π₁ : P' ⟶ Y} {π₂ : P' ⟶ A}

theorem pb_cond (hP : IsPullback π₁ π₂ y p) {W : Stage} (s : Sec P' W) :
    y.hom.app (op W) (π₁.hom.app (op W) s) = p.hom.app (op W) (π₂.hom.app (op W) s) :=
  congrArg (fun φ : P' ⟶ Γ => φ.hom.app (op W) s) hP.w

/-- Sections of a pullback are determined by their components. -/
theorem pb_sec_ext (hP : IsPullback π₁ π₂ y p) {W : Stage} {s s' : Sec P' W}
    (h₁ : π₁.hom.app (op W) s = π₁.hom.app (op W) s')
    (h₂ : π₂.hom.app (op W) s = π₂.hom.app (op W) s') : s = s' := by
  apply (secEquiv P' W).symm.injective
  apply hP.hom_ext
  · change secMap s ≫ π₁ = secMap s' ≫ π₁
    rw [secMap_comp, secMap_comp, h₁]
  · change secMap s ≫ π₂ = secMap s' ≫ π₂
    rw [secMap_comp, secMap_comp, h₂]

/-- The section of a pullback with given components. -/
def pbMk (hP : IsPullback π₁ π₂ y p) {W : Stage} (u : Sec Y W) (a : Sec A W)
    (h : y.hom.app (op W) u = p.hom.app (op W) a) : Sec P' W :=
  secEquiv P' W (hP.lift (secMap u) (secMap a) (by rw [secMap_comp, secMap_comp, h]))

theorem pbMk_fst (hP : IsPullback π₁ π₂ y p) {W : Stage} (u : Sec Y W) (a : Sec A W)
    (h : y.hom.app (op W) u = p.hom.app (op W) a) : π₁.hom.app (op W) (pbMk hP u a h) = u := by
  rw [pbMk, ← secEquiv_comp, hP.lift_fst, secEquiv_secMap]

theorem pbMk_snd (hP : IsPullback π₁ π₂ y p) {W : Stage} (u : Sec Y W) (a : Sec A W)
    (h : y.hom.app (op W) u = p.hom.app (op W) a) : π₂.hom.app (op W) (pbMk hP u a h) = a := by
  rw [pbMk, ← secEquiv_comp, hP.lift_snd, secEquiv_secMap]

theorem pbMk_congr (hP : IsPullback π₁ π₂ y p) {W : Stage} {u u' : Sec Y W} {a a' : Sec A W}
    (hu : u = u') (ha : a = a') {h : y.hom.app (op W) u = p.hom.app (op W) a}
    {h' : y.hom.app (op W) u' = p.hom.app (op W) a'} : pbMk hP u a h = pbMk hP u' a' h' := by
  subst hu ha
  rfl

theorem pbMk_eta (hP : IsPullback π₁ π₂ y p) {W : Stage} (s : Sec P' W) :
    pbMk hP (π₁.hom.app (op W) s) (π₂.hom.app (op W) s) (pb_cond hP s) = s :=
  pb_sec_ext hP (pbMk_fst hP _ _ _) (pbMk_snd hP _ _ _)

theorem res_pbMk (hP : IsPullback π₁ π₂ y p) {W W₂ : Stage} (m : W₂ ⟶ W) (u : Sec Y W)
    (a : Sec A W) (h : y.hom.app (op W) u = p.hom.app (op W) a) :
    res P' m (pbMk hP u a h) = pbMk hP (res Y m u) (res A m a) (by rw [res_hom, res_hom, h]) :=
  pb_sec_ext hP (by rw [res_hom, pbMk_fst, pbMk_fst]) (by rw [res_hom, pbMk_snd, pbMk_snd])

end Pullback

/-! ### The universal property of `Π_p` -/

section Universal

variable {Γ A B Y P' : Sh} {p : A ⟶ Γ} {q : B ⟶ A} {y : Y ⟶ Γ} {π₁ : P' ⟶ Y} {π₂ : P' ⟶ A}
  (hP : IsPullback π₁ π₂ y p)

/-- The family of a map `P' ⟶ B` over `A`, at a section `u` of `Y`. -/
def liftFam (h : P' ⟶ B) (hh : h ≫ q = π₂) {W : Stage} (u : Sec Y W) :
    Fam p q (y.hom.app (op W) u) where
  val _ k a hk := h.hom.app _ (pbMk hP (res Y k u) a (by rw [res_hom, hk]))
  over _ k a hk := by
    have := congrArg (fun φ : P' ⟶ A => φ.hom.app _ (pbMk hP (res Y k u) a
      (by rw [res_hom, hk]))) hh
    exact this.trans (pbMk_snd hP _ _ _)
  nat _ _ k k' a hk hk' := by
    rw [← res_hom h k', res_pbMk hP]
    exact congrArg (h.hom.app _) (pbMk_congr hP (res_comp Y k' k u) rfl)

/-- **From maps over `A` to maps over `Γ`.** -/
def piLift (h : P' ⟶ B) (hh : h ≫ q = π₂) : Y ⟶ PiSh p q :=
  ObjectProperty.homMk {
    app := fun W => ↾fun u => (⟨y.hom.app (op W.unop) u, liftFam hP h hh u⟩ : PiSec p q W.unop)
    naturality := fun W W₂ m => ConcreteCategory.hom_ext _ _ fun u => by
      change (⟨y.hom.app _ (res Y m.unop u), liftFam hP h hh (res Y m.unop u)⟩ : PiSec p q _) =
        PiSec.rest m.unop ⟨y.hom.app _ u, liftFam hP h hh u⟩
      refine PiSec.ext (res_hom y m.unop u) fun W' k a hk hk' => ?_
      exact congrArg (h.hom.app _) (pbMk_congr hP (res_comp Y k m.unop u).symm rfl) }

theorem piLift_app (h : P' ⟶ B) (hh : h ≫ q = π₂) {W : Stage} (u : Sec Y W) :
    (piLift hP h hh).hom.app (op W) u = ⟨y.hom.app (op W) u, liftFam hP h hh u⟩ := rfl

theorem piLift_π (h : P' ⟶ B) (hh : h ≫ q = π₂) : piLift hP h hh ≫ piπ p q = y :=
  ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- The value at a section `s` of `P'` of the map `P' ⟶ B` of `g : Y ⟶ Π_p B`. -/
def unliftFun (g : Y ⟶ PiSh p q) (hg : g ≫ piπ p q = y) {W : Stage} (s : Sec P' W) : Sec B W :=
  (g.hom.app (op W) (π₁.hom.app (op W) s)).2.val (𝟙 W) (π₂.hom.app (op W) s) (by
    rw [res_id, ← pb_cond hP s]
    exact (congrArg (fun φ : Y ⟶ Γ => φ.hom.app (op W) (π₁.hom.app (op W) s)) hg).symm)

theorem g_res (g : Y ⟶ PiSh p q) {W W₂ : Stage} (m : W₂ ⟶ W) (u : Sec Y W) :
    g.hom.app (op W₂) (res Y m u) = (g.hom.app (op W) u).rest m :=
  res_hom g m u

theorem g_fst (g : Y ⟶ PiSh p q) (hg : g ≫ piπ p q = y) {W : Stage} (u : Sec Y W) :
    (g.hom.app (op W) u).1 = y.hom.app (op W) u :=
  congrArg (fun φ : Y ⟶ Γ => φ.hom.app (op W) u) hg

theorem unliftFun_res (g : Y ⟶ PiSh p q) (hg : g ≫ piπ p q = y) {W W₂ : Stage} (m : W₂ ⟶ W)
    (s : Sec P' W) : unliftFun hP g hg (res P' m s) = res B m (unliftFun hP g hg s) := by
  unfold unliftFun
  rw [Fam.res_val]
  symm
  refine PiSec.val_of_eq_rest' (m := m) ?_ (by simp) (res_hom π₂ m s).symm
  rw [res_hom π₁ m s, g_res]

/-- **From maps over `Γ` to maps over `A`.** -/
def piUnlift (g : Y ⟶ PiSh p q) (hg : g ≫ piπ p q = y) : P' ⟶ B :=
  ObjectProperty.homMk {
    app := fun W => ↾fun s => unliftFun hP g hg (W := W.unop) s
    naturality := fun _ _ m => ConcreteCategory.hom_ext _ _ fun s =>
      unliftFun_res hP g hg m.unop s }

theorem piUnlift_q (g : Y ⟶ PiSh p q) (hg : g ≫ piπ p q = y) : piUnlift hP g hg ≫ q = π₂ :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun s =>
    (g.hom.app W (π₁.hom.app W s)).2.over _ _ _))

/-- **The universal property of the dependent product**: for every pullback square
`P' = Y ×_Γ A`, maps `Y ⟶ Π_p B` over `Γ` correspond to maps `P' ⟶ B` over `A`. -/
def piHomEquiv : {g : Y ⟶ PiSh p q // g ≫ piπ p q = y} ≃ {h : P' ⟶ B // h ≫ q = π₂} where
  toFun g := ⟨piUnlift hP g.1 g.2, piUnlift_q hP g.1 g.2⟩
  invFun h := ⟨piLift hP h.1 h.2, piLift_π hP h.1 h.2⟩
  left_inv g := by
    obtain ⟨g, hg⟩ := g
    refine Subtype.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W =>
      ConcreteCategory.hom_ext _ _ fun u => ?_)))
    change (⟨y.hom.app (op W.unop) u, liftFam hP (piUnlift hP g hg) (piUnlift_q hP g hg) u⟩ :
      PiSec p q W.unop) = g.hom.app (op W.unop) u
    refine PiSec.ext (g_fst g hg u).symm fun W' k a hk hk' => ?_
    change unliftFun hP g hg _ = _
    unfold unliftFun
    symm
    refine PiSec.val_of_eq_rest' (m := k) ?_ (Category.id_comp k).symm (pbMk_snd hP _ _ _).symm
    rw [pbMk_fst, g_res]
  right_inv h := by
    obtain ⟨h, hh⟩ := h
    refine Subtype.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W =>
      ConcreteCategory.hom_ext _ _ fun s => ?_)))
    change h.hom.app (op W.unop) (pbMk hP (res Y (𝟙 W.unop) (π₁.hom.app _ s))
      (π₂.hom.app _ s) _) = h.hom.app (op W.unop) s
    congr 1
    exact pb_sec_ext hP (by rw [pbMk_fst, res_id]) (by rw [pbMk_snd])

end Universal

/-! ### Naturality of the universal property -/

section Naturality

variable {Γ A B Y Y' P' P'' : Sh} {p : A ⟶ Γ} {q : B ⟶ A} {y : Y ⟶ Γ} {y' : Y' ⟶ Γ}
  {π₁ : P' ⟶ Y} {π₂ : P' ⟶ A} {π₁' : P'' ⟶ Y'} {π₂' : P'' ⟶ A}

theorem PiSec.val_congr' {W W' : Stage} {x x' : PiSec p q W} (e : x = x') {k : W' ⟶ W}
    {c c' : Sec A W'} (hc : c = c') {h : p.hom.app (op W') c = res Γ k x.1}
    {h' : p.hom.app (op W') c' = res Γ k x'.1} : x.2.val k c h = x'.2.val k c' h' := by
  subst e hc
  rfl

/-- **Naturality of the universal property in `Y`.** For `u : Y' ⟶ Y` over `Γ` and the induced
map `u' : Y' ×_Γ A ⟶ Y ×_Γ A`, precomposing `g : Y ⟶ Π_p B` with `u` corresponds to precomposing
its transpose with `u'`. With `piHomEquiv`, this makes `Π_p B` the value at `B` of the right
adjoint of pullback along `p`. -/
theorem piUnlift_natural (hP : IsPullback π₁ π₂ y p) (hP' : IsPullback π₁' π₂' y' p)
    (u : Y' ⟶ Y) (hu : u ≫ y = y') (u' : P'' ⟶ P')
    (h1 : u' ≫ π₁ = π₁' ≫ u) (h2 : u' ≫ π₂ = π₂')
    (g : Y ⟶ PiSh p q) (hg : g ≫ piπ p q = y) :
    piUnlift hP' (u ≫ g) (by rw [Category.assoc, hg, hu]) = u' ≫ piUnlift hP g hg := by
  have hug : (u ≫ g) ≫ piπ p q = y' := by rw [Category.assoc, hg, hu]
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W =>
    ConcreteCategory.hom_ext _ _ fun s => ?_))
  change unliftFun hP' (u ≫ g) hug (W := W.unop) s =
    unliftFun hP g hg (W := W.unop) (u'.hom.app W s)
  unfold unliftFun
  have e1 : π₁.hom.app W (u'.hom.app W s) = u.hom.app W (π₁'.hom.app W s) :=
    congrArg (fun φ : P'' ⟶ Y => φ.hom.app W s) h1
  have e2 : π₂.hom.app W (u'.hom.app W s) = π₂'.hom.app W s :=
    congrArg (fun φ : P'' ⟶ A => φ.hom.app W s) h2
  refine PiSec.val_congr' ?_ e2.symm
  change g.hom.app W (u.hom.app W (π₁'.hom.app W s)) =
    g.hom.app W (π₁.hom.app W (u'.hom.app W s))
  rw [e1]

end Naturality

/-! ### Dependent products of propositions -/

section Props

variable {Γ A : Sh} (p : A ⟶ Γ)

/-- **The dependent product of a family of propositions is universal quantification**: the image
of `Π_p S ⟶ Γ` is `∀_p S`. -/
theorem exists_piπ_arrow (S : Subobject A) :
    (Subobject.exists (piπ p S.arrow)).obj ⊤ = Cuts.forallAlong p S := by
  refine ext_smem fun W γ => ?_
  rw [smem_exists, smem_forall]
  constructor
  · rintro ⟨R, hR, hP⟩ W' f t ht
    refine smem_loc S ⟨R.pullback f, topology.pullback_stable f hR, fun W'' l hl => ?_⟩
    obtain ⟨x, -, hx⟩ := hP (l ≫ f) hl
    refine ⟨x.2.val (𝟙 W'') (res A l t) ?_, x.2.over _ _ _⟩
    change x.1 = res Γ (l ≫ f) γ at hx
    rw [res_id, hx, res_hom, ht, ← res_comp]
  · intro H
    choose v hv using H
    let F : Fam p S.arrow γ :=
      { val := fun _ k a h => v k a h
        over := fun _ k a h => hv k a h
        nat := fun _ _ k k' a h h' => by
          apply arrow_injective S
          rw [hv, res_hom, hv] }
    exact loc_of (restrictClosed_liftPred _ _) ⟨⟨γ, F⟩, smem_top _, rfl⟩

end Props

end ContinuityChoice
