import PointlessEnd.Paths
import PointlessEnd.RealObject
import Positive.Codiscrete

/-!
# Full continuity holds in the pointless-end model

For every sheaf `X` and every set `A`, the **existing** comparison
`precohesive.continuityComparison X A : Π(X^{ΔA}) ⟶ (ΠX)^A` of the cohesion package is an
isomorphism (`continuityComparison_bijective`), so the pre-cohesive morphism of the model is
cohesive (`cohesive`).

* A section of `X^{ΔA}` at a chart `W` is an `A`-indexed family of sections of `X` at `W`
  (`expFam`, `expMk`), compatibly with restriction. At the point, the existing comparison
  `Γ(X^{ΔA}) → (ΓX)^A` takes a global point to its family (`pointsExponentialComparison_apply`).
* By `continuity_theta`, `cc(θ u) = θ ∘ (family of u)`. Surjectivity follows from the
  Nullstellensatz and external choice. For injectivity, if two global points have the same
  pieces componentwise, choose one real path for each component (`theta_eq_iff_path`); the
  family of paths is one path in `X^{ΔA}`, so the two points have the same piece.
-/

noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed RealContinuity

namespace PointlessEnd

namespace Chart

section Continuity

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

instance : points.IsRightAdjoint := adjDiscPoints.isRightAdjoint

/-- Evaluation of an element of the exponential `(ihom A).obj B` of types. -/
def evalT {A B : Type} (g : (ihom A).obj B) (a : A) : B := ConcreteCategory.hom (show A ⟶ B from g) a

theorem evalT_ext {A B : Type} {g g' : (ihom A).obj B} (h : ∀ a, evalT g a = evalT g' a) :
    g = g' :=
  ConcreteCategory.hom_ext (show A ⟶ B from g) (show A ⟶ B from g') h

theorem evalT_map {A B C : Type} (f : B ⟶ C) (g : (ihom A).obj B) (a : A) :
    evalT ((ihom A).map f g) a = f (evalT g a) := rfl

variable {X : Sh} {A : Type}

/-- A section of `ΔA ⊗ y W` at `V`: a pair. -/
def dpair {V W : Chart} (a : A) (f : V ⟶ W) : Sec (disc.obj A ⊗ ysh.obj W) V := (a, f)

/-- **The family of a section of `X^{ΔA}`.** -/
def expFam {W : Chart} (s : Sec ((ihom (disc.obj A)).obj X) W) (a : A) : Sec X W :=
  (uncurry (secMap s)).hom.app (op W) (dpair a (𝟙 W))

/-- The value of the uncurried map at any pair is a restriction of the family. -/
theorem uncurry_secMap_app {W V : Chart} (s : Sec ((ihom (disc.obj A)).obj X) W) (a : A)
    (f : V ⟶ W) : (uncurry (secMap s)).hom.app (op V) (dpair a f) = res X f (expFam s a) := by
  rw [expFam, ← res_hom]
  congr 1

theorem uncurry_secMap_app' {W : Chart} {V : Chartᵒᵖ} (s : Sec ((ihom (disc.obj A)).obj X) W)
    (z : (disc.obj A ⊗ ysh.obj W).obj.obj V) :
    (uncurry (secMap s)).hom.app V z = res X z.2 (expFam s z.1) :=
  uncurry_secMap_app (V := V.unop) s z.1 z.2

theorem expFam_injective {W : Chart} : Function.Injective
    (expFam : Sec ((ihom (disc.obj A)).obj X) W → A → Sec X W) := by
  intro s s' h
  apply (secEquiv _ W).symm.injective
  change secMap s = secMap s'
  apply uncurry_injective
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun z => ?_)
  rw [uncurry_secMap_app', uncurry_secMap_app', h]

/-- The map `ΔA ⊗ y W ⟶ X` of a family. -/
def famMap {W : Chart} (x : A → Sec X W) : disc.obj A ⊗ ysh.obj W ⟶ X :=
  ObjectProperty.homMk {
    app := fun V => ↾fun z => res X z.2 (x z.1)
    naturality := fun V V₂ m => ConcreteCategory.hom_ext _ _ fun z => by
      change res X (m.unop ≫ z.2) (x z.1) = res X m.unop (res X z.2 (x z.1))
      rw [res_comp] }

/-- **The section of `X^{ΔA}` with a given family.** -/
def expMk {W : Chart} (x : A → Sec X W) : Sec ((ihom (disc.obj A)).obj X) W :=
  secEquiv _ W (curry (famMap x))

theorem expFam_expMk {W : Chart} (x : A → Sec X W) : expFam (expMk x) = x := by
  funext a
  rw [expFam, expMk, secMap_secEquiv, uncurry_curry]
  exact res_id X (x a)

theorem expFam_res {W W₂ : Chart} (m : W₂ ⟶ W) (s : Sec ((ihom (disc.obj A)).obj X) W)
    (a : A) : expFam (res _ m s) a = res X m (expFam s a) := by
  rw [expFam, secMap_res, uncurry_natural_left, ← uncurry_secMap_app s a m]
  rfl

/-! ### The points exponential comparison -/

theorem inv_prodComparison_points_apply {F G : Sh} (x : Sec F pt) (y : Sec G pt) :
    inv (CartesianMonoidalCategory.prodComparison points F G) ((x, y) : Sec F pt × Sec G pt) =
      ((x, y) : Sec F pt × Sec G pt) :=
  ConcreteCategory.congr_hom
    (IsIso.hom_inv_id (CartesianMonoidalCategory.prodComparison points F G))
    ((x, y) : Sec F pt × Sec G pt)

/-- **At the point, the existing comparison `Γ(X^{ΔA}) → (ΓX)^A` takes a global point to its
family.** -/
theorem pointsExponentialComparison_apply (u : Sec ((ihom (disc.obj A)).obj X) pt) (a : A) :
    evalT (precohesive.pointsExponentialComparison X A u) a = expFam u a := by
  have h := Positive.PrecohesiveMorphism.uncurry_pointsExponentialComparison precohesive A
    (secMap u)
  have h' := ConcreteCategory.congr_hom h ((a, 𝟙 pt) : A × (pt ⟶ pt))
  have hu : points.map (secMap u) (𝟙 pt) = u := by
    change (secMap u).hom.app (op pt) (𝟙 pt) = u
    rw [secMap_app, res_id]
  change evalT (precohesive.pointsExponentialComparison X A (points.map (secMap u) (𝟙 pt))) a =
    _ at h'
  rw [hu] at h'
  rw [h']
  exact congrArg (ConcreteCategory.hom (points.map (uncurry (secMap u))))
    (inv_prodComparison_points_apply (F := disc.obj A) (G := ysh.obj pt) a (𝟙 pt))

/-! ### Full continuity -/

/-- The comparison on pieces of global points: the pieces of the family. -/
theorem continuityComparison_theta (u : Sec ((ihom (disc.obj A)).obj X) pt) (a : A) :
    evalT (precohesive.continuityComparison X A
      (colimit.ι ((ihom (disc.obj A)).obj X).obj (op pt) u)) a =
      colimit.ι X.obj (op pt) (expFam u a) := by
  have h := ConcreteCategory.congr_hom (precohesive.continuity_theta X A) u
  rw [precohesive_theta_app, precohesive_theta_app] at h
  change (precohesive.continuityComparison X A
      (colimit.ι ((ihom (disc.obj A)).obj X).obj (op pt) u)) =
    (ihom A).map (colimit.ι X.obj (op pt)) (precohesive.pointsExponentialComparison X A u) at h
  rw [h]
  exact congrArg (ConcreteCategory.hom (colimit.ι X.obj (op pt)))
    (pointsExponentialComparison_apply u a)

/-- **The existing continuity comparison is bijective.** -/
theorem continuityComparison_bijective (X : Sh) (A : Type) :
    Function.Bijective (precohesive.continuityComparison X A) := by
  constructor
  · -- injectivity: componentwise paths assemble into one path of `X^{ΔA}`
    intro z₁ z₂ hz
    obtain ⟨u₁, rfl⟩ := theta_surjective ((ihom (disc.obj A)).obj X) z₁
    obtain ⟨u₂, rfl⟩ := theta_surjective ((ihom (disc.obj A)).obj X) z₂
    have hcomp : ∀ a, colimit.ι X.obj (op pt) (expFam u₁ a) =
        colimit.ι X.obj (op pt) (expFam u₂ a) := fun a => by
      rw [← continuityComparison_theta, ← continuityComparison_theta, hz]
    choose γ hγ using fun a => exists_path_of_theta_eq X (hcomp a)
    have h0 : res _ (ptAt 0) (expMk γ) = u₁ := expFam_injective (funext fun a => by
      rw [expFam_res, expFam_expMk, (hγ a).1])
    have h1 : res _ (ptAt 1) (expMk γ) = u₂ := expFam_injective (funext fun a => by
      rw [expFam_res, expFam_expMk, (hγ a).2])
    rw [← h0, ← h1]
    exact theta_eq_of_path _ (expMk γ)
  · -- surjectivity: choose representatives componentwise
    intro c
    choose x hx using fun a => theta_surjective X (evalT c a)
    refine ⟨colimit.ι ((ihom (disc.obj A)).obj X).obj (op pt) (expMk x), evalT_ext fun a => ?_⟩
    rw [continuityComparison_theta, expFam_expMk, hx]
    rfl

/-- **Full continuity** for the pre-cohesive morphism of the pointless-end model. -/
theorem fullContinuity : precohesive.Continuity := fun X A =>
  (isIso_iff_bijective _).mpr (continuityComparison_bijective X A)

end Continuity

/-- **The pointless-end model is cohesive.** -/
def cohesive : Cohesion.CohesiveMorphism Sh Type where
  toPrecohesiveMorphism := precohesive
  continuity := fullContinuity

end Chart

end PointlessEnd
