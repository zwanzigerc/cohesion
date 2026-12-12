import InternalHeight.FiniteHeight

/-!
# The comparison with the external quotient, and unbounded depth (note §5)

For a topological space `Z`, `T(Z)` is the sheaf `U ↦ C(U, Z)` (`Tsh`). Let `Q_top` be the
external path-component quotient with the quotient topology (`RealContinuity.Q`) and its
inner-first iterates `Q_top^m` (`RealContinuity.Qiter`). There are natural maps

    κ_m : Q_R^m (T Z) ⟶ T(Q_top^m Z)

compatible with the units: `η^m ≫ κ_m = T(η_top^m)` (`etaIt_kappa`). For `m = 1` this holds
because a section of `T(Z)^(R_D)` over `W` is a continuous `W × ℝ → Z`, whose endpoint maps
agree after `η_top` as maps of sheaves (`evAt_Tmap_eta`). No claim is made that `T` preserves
the quotients.

For the stages `B_n` of the tower, `T(B_n) = yB_n`. Their marked points `b_n, t_n` are separated
by `η_top^(n+1)` (`RealContinuity.sepB`). The comparison then gives the **internal** lower
bounds: `η^m b_n ≠ η^m t_n` in `Γ(Q_R^m (yB_n))` for `m ≤ n + 1` (`tower_sep`), hence
**unbounded depth** (`unboundedDepth`).
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
  RealContinuity RealContinuity.Stage

namespace InternalHeight

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-! ### Sheaves of continuous maps -/

/-- **`T(Z)`**: the sheaf of continuous maps into `Z`. -/
def Tsh (Z : TopCat.{0}) : Sh where
  obj := contPresheaf Z
  property := (isSheaf_iff_isSheaf_of_type topology _).mpr (contPresheaf_isSheaf Z)

/-- `T(f)`: postcomposition. -/
def Tmap {Z Z' : TopCat.{0}} (f : C(Z, Z')) : Tsh Z ⟶ Tsh Z' :=
  ObjectProperty.homMk { app := fun _ => ↾fun g => f.comp g }

theorem Tmap_app {Z Z' : TopCat.{0}} (f : C(Z, Z')) {W : Stage} (g : Sec (Tsh Z) W) :
    (Tmap f).hom.app (op W) g = f.comp g := rfl

theorem Tmap_id (Z : TopCat.{0}) : Tmap (ContinuousMap.id Z) = 𝟙 (Tsh Z) := rfl

theorem Tmap_comp {Z Z' Z'' : TopCat.{0}} (f : C(Z, Z')) (g : C(Z', Z'')) :
    Tmap (g.comp f) = Tmap f ≫ Tmap g := rfl

/-- **`yU = T(U)`**. -/
def yshT (U : Stage) : ysh.obj U ≅ Tsh (TopCat.of U.X) where
  hom := ObjectProperty.homMk { app := fun _ => ↾fun g => g }
  inv := ObjectProperty.homMk { app := fun _ => ↾fun g => g }

/-! ### The comparison at height one -/

/-- Every map `R_D ⊗ yW ⟶ X` is the homotopy map of a section of `X` over `W × ℝ`. -/
theorem exists_section_of_map {X : Sh} {W : Stage} (H : RD ⊗ ysh.obj W ⟶ X) :
    ∃ σ : Sec X (Stage.prod W real), homotopyMap σ = H := by
  refine ⟨secEquiv _ _ (ysh.map (swapR W) ≫ (yprodIso real W).hom ≫
    (rdIso.inv ▷ ysh.obj W) ≫ H), ?_⟩
  have hs : swapR' W ≫ swapR W = 𝟙 _ := hom_ext fun _ => rfl
  have hw : (rdIso.hom ▷ ysh.obj W) ≫ (rdIso.inv ▷ ysh.obj W) = 𝟙 _ :=
    (MonoidalCategory.whiskerRightIso rdIso (ysh.obj W)).hom_inv_id
  rw [homotopyMap, secMap_secEquiv, ← Category.assoc (ysh.map (swapR' W)), ← Functor.map_comp, hs,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc, ← Category.assoc, hw,
    Category.id_comp]

/-- Evaluation of a section of `X^(R_D)` at `t`, as a restriction. -/
theorem secMap_evAt {X : Sh} {W : Stage} (e : Sec ((ihom RD).obj X) W) :
    ∃ σ : Sec X (Stage.prod W real), ∀ t : ℝ,
      secMap e ≫ evAt (realR t) X = ysh.map (incl W t) ≫ secMap σ := by
  obtain ⟨σ, hσ⟩ := exists_section_of_map (uncurry (secMap e))
  refine ⟨σ, fun t => ?_⟩
  rw [← curry_uncurry (secMap e), curry_evAt, ← hσ, lift_realR_homotopyMap]

/-- The value of a map of sheaves at a section, through `secMap`. -/
theorem app_eq_secEquiv {X Y : Sh} (φ : X ⟶ Y) {W : Stage} (s : Sec X W) :
    φ.hom.app (op W) s = secEquiv Y W (secMap s ≫ φ) := by
  rw [secEquiv_comp, secEquiv_secMap]

/-- **The endpoint maps agree after `η_top`, as maps of sheaves.** -/
theorem evAt_Tmap_eta (Z : TopCat.{0}) :
    evAt (realR 0) (Tsh Z) ≫ Tmap (RealContinuity.eta Z) =
      evAt (realR 1) (Tsh Z) ≫ Tmap (RealContinuity.eta Z) := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun e => ?_)
  obtain ⟨σ, hσ⟩ := secMap_evAt (X := Tsh Z) (W := W.unop) e
  change (evAt (realR 0) (Tsh Z) ≫ Tmap (RealContinuity.eta Z)).hom.app (op W.unop) e =
    (evAt (realR 1) (Tsh Z) ≫ Tmap (RealContinuity.eta Z)).hom.app (op W.unop) e
  rw [app_eq_secEquiv, app_eq_secEquiv, ← Category.assoc, ← Category.assoc, hσ 0, hσ 1,
    ← secMap_res, ← secMap_res, secEquiv_comp, secEquiv_comp,
    secEquiv_secMap, secEquiv_secMap, Tmap_app, Tmap_app]
  apply ContinuousMap.ext
  intro w
  let σ' : C((Stage.prod W.unop real).X, Z) := σ
  change RealContinuity.eta Z (σ' (incl W.unop 0 w)) = RealContinuity.eta Z (σ' (incl W.unop 1 w))
  apply eta_eq_of_joined
  let γ : C(unitInterval, Z) := ⟨fun s => σ' ((prodHomeo W.unop real).symm (w, realPt (s : ℝ))), by
    apply σ'.continuous.comp
    apply (prodHomeo W.unop real).symm.continuous.comp
    exact continuous_const.prodMk (realHomeo.symm.continuous.comp continuous_subtype_val)⟩
  exact ⟨⟨γ, rfl, rfl⟩⟩

/-- **The comparison** `κ : Q_R (T Z) ⟶ T(Q_top Z)`. -/
def kappa1 (Z : TopCat.{0}) : Q (Tsh Z) ⟶ Tsh (RealContinuity.Q Z) :=
  coequalizer.desc (Tmap (RealContinuity.eta Z)) (evAt_Tmap_eta Z)

theorem eta_kappa1 (Z : TopCat.{0}) : eta (Tsh Z) ≫ kappa1 Z = Tmap (RealContinuity.eta Z) :=
  coequalizer.π_desc _ _

/-! ### The iterated comparison -/

instance isIso_Qmap {X Y : Sh} (f : X ⟶ Y) [IsIso f] : IsIso (Qmap f) :=
  ⟨⟨Qmap (inv f), by rw [← Qmap_comp, IsIso.hom_inv_id, Qmap_id],
    by rw [← Qmap_comp, IsIso.inv_hom_id, Qmap_id]⟩⟩

instance isIso_shiftIt : ∀ (m : ℕ) (X : Sh), IsIso (shiftIt m X)
  | 0, X => by
    change IsIso (𝟙 _)
    infer_instance
  | m + 1, X => by
    have := isIso_shiftIt m X
    change IsIso (Qmap (shiftIt m X))
    infer_instance

/-- **The iterated comparison** `κ_m : Q_R^m (T Z) ⟶ T(Q_top^m Z)`. -/
def kappa : (m : ℕ) → (Z : TopCat.{0}) → (Qit m (Tsh Z) ⟶ Tsh (Qiter m Z))
  | 0, _ => 𝟙 _
  | m + 1, Z => inv (shiftIt m (Tsh Z)) ≫ QmapIt m (kappa1 Z) ≫ kappa m (RealContinuity.Q Z)

/-- **Compatibility with the units**: `η^m ≫ κ_m = T(η_top^m)`. -/
theorem etaIt_kappa : ∀ (m : ℕ) (Z : TopCat.{0}),
    etaIt m (Tsh Z) ≫ kappa m Z = Tmap (etaIter m Z)
  | 0, Z => by
    change 𝟙 _ ≫ 𝟙 _ = Tmap (ContinuousMap.id Z)
    rw [Category.id_comp, Tmap_id]
  | m + 1, Z => by
    change etaIt (m + 1) (Tsh Z) ≫ inv (shiftIt m (Tsh Z)) ≫ QmapIt m (kappa1 Z) ≫
      kappa m (RealContinuity.Q Z) = Tmap ((etaIter m (RealContinuity.Q Z)).comp
        (RealContinuity.eta Z))
    rw [etaIt_succ', Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
      ← etaIt_natural_assoc, ← Category.assoc, eta_kappa1, etaIt_kappa m, Tmap_comp]

/-! ### Unbounded depth -/

/-- Points of a stage, through `T`. -/
theorem gpt_yshT_Tmap {U : Stage} {Z : TopCat.{0}} (u : U.X) (f : C(TopCat.of U.X, Z)) :
    secEquiv (Tsh Z) point (terminalIso.inv ≫ gpt u ≫ (yshT U).hom ≫ Tmap f) =
      (ContinuousMap.const point.X (f u) : Sec (Tsh Z) point) := by
  simp only [gpt, Category.assoc, Iso.inv_hom_id_assoc]
  rw [secEquiv_comp]
  apply ContinuousMap.ext
  intro z
  rfl

/-- **The internal lower bound transported from the external one.** If two points of a stage
are separated by `η_top^m`, they are separated by the internal `η^m`. -/
theorem etaIt_ne_of_etaIter_ne {U : Stage} {u v : U.X} {m : ℕ}
    (h : etaIter m (TopCat.of U.X) u ≠ etaIter m (TopCat.of U.X) v) :
    gpt u ≫ etaIt m (ysh.obj U) ≠ gpt v ≫ etaIt m (ysh.obj U) := by
  intro he
  apply h
  have key : ∀ w : U.X, gpt w ≫ etaIt m (ysh.obj U) ≫ QmapIt m (yshT U).hom ≫
      kappa m (TopCat.of U.X) = gpt w ≫ (yshT U).hom ≫ Tmap (etaIter m (TopCat.of U.X)) := by
    intro w
    rw [← etaIt_natural_assoc, etaIt_kappa]
  have h2 : gpt u ≫ (yshT U).hom ≫ Tmap (etaIter m (TopCat.of U.X)) =
      gpt v ≫ (yshT U).hom ≫ Tmap (etaIter m (TopCat.of U.X)) := by
    rw [← key, ← key, ← Category.assoc, he, Category.assoc]
  have h3 := congrArg (fun g => secEquiv _ point (terminalIso.inv ≫ g)) h2
  rw [gpt_yshT_Tmap, gpt_yshT_Tmap] at h3
  exact congrArg (fun g : C(point.X, _) => g default) h3

/-- The tower stage `B_n` and its marked points `b_n`, `t_n`, as global points of `yB_n`. -/
abbrev bGl (n : ℕ) : 𝟙_ Sh ⟶ ysh.obj (towerB n) := gpt (bPt n)

abbrev tGl (n : ℕ) : 𝟙_ Sh ⟶ ysh.obj (towerB n) := gpt (tPt n)

/-- **Internal separation of the tower**: `η^m b_n ≠ η^m t_n` for `1 ≤ n` and `m ≤ n + 1`. -/
theorem tower_sep (n : ℕ) (hn : 1 ≤ n) {m : ℕ} (hm : m ≤ n + 1) :
    bGl n ≫ etaIt m (ysh.obj (towerB n)) ≠ tGl n ≫ etaIt m (ysh.obj (towerB n)) :=
  etaIt_ne_of_etaIter_ne (etaIter_ne_of_le hm (sepB n hn))

/-- **Unbounded depth**: for every `k` there is `n` with `η^k b_n ≠ η^k t_n` in
`Γ(Q_R^k (yB_n))`. -/
theorem unboundedDepth (k : ℕ) :
    ∃ n, bGl n ≫ etaIt k (ysh.obj (towerB n)) ≠ tGl n ≫ etaIt k (ysh.obj (towerB n)) :=
  ⟨k + 1, tower_sep (k + 1) (Nat.le_add_left 1 k) (by omega)⟩

end InternalHeight
