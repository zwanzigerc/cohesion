import PointlessEnd
import Lean.Util.CollectAxioms

/-!
# Sharp choice and dependent products in the pointless-end model

1. **The outer `♯` of the sharp-choice consequent is idle.** The image of `Π_p (♯_A P) ⟶ Γ` is
   already `♯`-closed (`sharpSub_consUnsharp`), so `scCons p q` is that image (`scCons_eq`).
   Thus Shulman's formula (3.2), without the outer `♯`, holds too (`sharpChoiceUnsharp_eq_top`).
2. **`piHomEquiv` is natural in `Y`** (`piUnlift_natural`), so `Π_p B` is the value at `B` of the
   right adjoint of pullback, as the docstring of `PointlessEnd/DepProd.lean` says.

It also checks that the recursion law of `♯`, which `PointlessEnd` states for closed types
(`unit_sharpRec`), holds in every context (`sharpRec_over`).
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory RealContinuity PointlessEnd PointlessEnd.Chart

namespace PointlessEndProbe

section Schema

variable {Γ A P : Sh} (p : A ⟶ Γ) (q : P ⟶ A)

/-- `∥Π x:A, ♯ P x∥`: the image of `Π_p (♯_A P) ⟶ Γ`. -/
def consUnsharp : Subobject Γ := (Subobject.exists (piπ p (sharpOverπ q))).obj ⊤

theorem fibre_pt {W W' : Chart} (γ : Sec Γ W) (k : W' ⟶ W) (a : Sec A W')
    (h : p.hom.app (op W') a = res Γ k γ) (z : pt ⟶ W') :
    p.hom.app (op pt) (res A z a) = res Γ (z ≫ k) γ := by
  rw [res_hom, h, ← res_comp]

/-- Choices at the points of a chart. -/
abbrev PointChoice (P : Sh) {W : Chart} (γ : Sec Γ W) : Type :=
  ∀ (x : pt ⟶ W) (e : Sec A pt), p.hom.app (op pt) e = res Γ x γ → Sec P pt

theorem PointChoice.congr {W : Chart} {γ : Sec Γ W} (c : PointChoice p P γ) {x x' : pt ⟶ W}
    {e e' : Sec A pt} (hx : x = x') (he : e = e') (h : p.hom.app (op pt) e = res Γ x γ)
    (h' : p.hom.app (op pt) e' = res Γ x' γ) : c x e h = c x' e' h' := by
  subst hx he
  rfl

/-- Pointwise choices assemble into a section of `Π_p (♯_A P)`. -/
def pointwiseFam {W : Chart} (γ : Sec Γ W) (c : PointChoice p P γ)
    (hc : ∀ x e h, q.hom.app (op pt) (c x e h) = e) : Fam p (sharpOverπ q) γ where
  val _ k a h := pbMk (isPullback_sharpOver q) a
    (fun z => c (z ≫ k) (res A z a) (fibre_pt p γ k a h z))
    (funext fun _z => (hc _ _ _).symm)
  over _ _ _ _ := pbMk_fst _ _ _ _
  nat _ _ k k' a _ _ :=
    (pbMk_congr _ rfl (funext fun z => PointChoice.congr p c (Category.assoc z k' k).symm
      (res_comp A z k' a).symm _ _)).trans
      (res_pbMk (isPullback_sharpOver q) k' a _ _).symm

/-- Sections of `∥Π x:A, ♯ P x∥`: at every point `x`, every element of `A` above `γ|_x` has an
element of `P` over it. -/
theorem smem_consUnsharp {W : Chart} (γ : Sec Γ W) :
    smem (consUnsharp p q) W γ ↔ ∀ (x : pt ⟶ W) (e : Sec A pt),
      p.hom.app (op pt) e = res Γ x γ → ∃ d : Sec P pt, q.hom.app (op pt) d = e := by
  constructor
  · intro h x e he
    have hx := smem_restrict _ x γ h
    rw [consUnsharp, smem_exists_top_pt] at hx
    obtain ⟨u, hu⟩ := hx
    have hx' : p.hom.app (op pt) e = res Γ (𝟙 pt) u.1 := by
      rw [res_id]
      exact he.trans hu.symm
    have hpb : res A (𝟙 pt) ((sharpOverπ q).hom.app (op pt) (u.2.val (𝟙 pt) e hx')) =
        q.hom.app (op pt) ((sharpOverφ q).hom.app (op pt) (u.2.val (𝟙 pt) e hx') (𝟙 pt)) :=
      congrFun (pb_cond (isPullback_sharpOver q) (u.2.val (𝟙 pt) e hx')) (𝟙 pt)
    refine ⟨(sharpOverφ q).hom.app (op pt) (u.2.val (𝟙 pt) e hx') (𝟙 pt), ?_⟩
    rw [← hpb, u.2.over (𝟙 pt) e hx', res_id]
  · intro H
    choose c hc using H
    rw [consUnsharp, smem_exists]
    exact loc_of (restrictClosed_liftPred _ _) ⟨⟨γ, pointwiseFam p q γ c hc⟩, smem_top _, rfl⟩

/-- **The outer `♯` is idle**: the image is already `♯`-closed. -/
theorem sharpSub_consUnsharp : sharpSub (consUnsharp p q) = consUnsharp p q := by
  refine le_antisymm (le_iff_smem.mpr fun W γ hγ => ?_) (le_sharpSub _)
  rw [smem_sharpSub] at hγ
  rw [smem_consUnsharp]
  intro x e he
  have h1 := hγ x
  rw [smem_consUnsharp] at h1
  exact h1 (𝟙 pt) e (by rw [res_id]; exact he)

theorem scCons_eq : scCons p q = consUnsharp p q := sharpSub_consUnsharp p q

/-- **The rejected form (3.2) of choice holds**: the schema without the outer `♯`. -/
theorem sharpChoiceUnsharp_eq_top :
    ToposPort.ClassifierLogic.implication (scAnte p q) (consUnsharp p q) = ⊤ := by
  rw [← scCons_eq]
  exact sharpChoice_eq_top p q

end Schema

section Naturality

variable {Γ A B Y Y' P' P'' : Sh} {p : A ⟶ Γ} {q : B ⟶ A} {y : Y ⟶ Γ} {y' : Y' ⟶ Γ}
  {π₁ : P' ⟶ Y} {π₂ : P' ⟶ A} {π₁' : P'' ⟶ Y'} {π₂' : P'' ⟶ A}

theorem val_congr' {W W' : Chart} {x x' : PiSec p q W} (e : x = x') {k : W' ⟶ W}
    {c c' : Sec A W'} (hc : c = c') {h : p.hom.app (op W') c = res Γ k x.1}
    {h' : p.hom.app (op W') c' = res Γ k x'.1} : x.2.val k c h = x'.2.val k c' h' := by
  subst e hc
  rfl

/-- **`piHomEquiv` is natural in `Y`.** -/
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
  refine val_congr' ?_ e2.symm
  change g.hom.app W (u.hom.app W (π₁'.hom.app W s)) =
    g.hom.app W (π₁.hom.app W (u'.hom.app W s))
  rw [e1]

end Naturality

section RecOver

variable {Γ A B : Sh} (p : A ⟶ Γ) (r : B ⟶ Γ)

/-- The unit of the dependent `♯` of `p : A ⟶ Γ`. -/
def sharpOverUnit : A ⟶ sharpOver p :=
  pullback.lift p (sharpUnit A) (adjPointsCodisc.unit.naturality p)

theorem sharpOverUnit_π : sharpOverUnit p ≫ sharpOverπ p = p := pullback.lift_fst _ _ _

theorem sharpOverUnit_φ : sharpOverUnit p ≫ sharpOverφ p = sharpUnit A := pullback.lift_snd _ _ _

/-- **Recursion in context `Γ`.** -/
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

end PointlessEndProbe

#print axioms PointlessEndProbe.scCons_eq
#print axioms PointlessEndProbe.sharpChoiceUnsharp_eq_top
#print axioms PointlessEndProbe.piUnlift_natural
#print axioms PointlessEndProbe.sharpRec_over
