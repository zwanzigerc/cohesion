import RealContinuity

/-!
# The internal real-path quotient `Q_R` in the continuity model

In the topos `E = Sh(Stage, topology)` of the ordinary continuity countermodel, with its
internal Dedekind reals `R_D ≅ yℝ` (`RealContinuity.Stage.rdIso`), put

    Q_R X = coeq(ev₀, ev₁ : X^(R_D) ⇉ X),

the coequalizer in `E` of the evaluations at the real points `0` and `1` (`Q`), with quotient
map `η_X` (`eta`). The iterates are `Q_R^0 X = X`, `Q_R^(m+1) X = Q_R (Q_R^m X)`, with
`η^0 = id` and `η^(m+1) = η_(Q_R^m X) ∘ η^m` (`Qit`, `etaIt`). This is Agda's `q[ m ]`.

The basic facts:

* `Q_R` is a functor and `η` is natural (`Qmap`, `eta_Qmap`), and so are the iterates
  (`etaIt_natural`);
* `η^(m+1)_X = η_X ≫ η^m_(Q_R X) ≫ (Q_R^m (Q_R X) ⟶ Q_R^(m+1) X)` (`etaIt_succ'`);
* **real paths are identified**: for a section `σ` of `X` over `W × ℝ`, its restrictions to
  `W × {0}` and `W × {1}` agree after `η_X` (`eta_path`). In particular `η` identifies
  `ℝ`-homotopic maps of stages (`eta_homotopic`).
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
  RealContinuity RealContinuity.Stage

namespace InternalHeight

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-! ### Global points of stages and of `R_D` -/

/-- The global point of the representable `yU` at a point `u` of the stage `U`. -/
def gpt {U : Stage} (u : U.X) : 𝟙_ Sh ⟶ ysh.obj U := terminalIso.hom ≫ ysh.map (pointAt u)

theorem gpt_map {U V : Stage} (u : U.X) (f : U ⟶ V) : gpt u ≫ ysh.map f = gpt (f u) := by
  rw [gpt, Category.assoc, ← Functor.map_comp, pointAt_comp, gpt]

theorem toUnit_terminalIso (W : Stage) :
    CartesianMonoidalCategory.toUnit (ysh.obj W) ≫ terminalIso.hom = ysh.map (toPoint W) :=
  isTerminalYshPoint.hom_ext _ _

/-- The real number `t` as a global point of `R_D`. -/
def realR (t : ℝ) : 𝟙_ Sh ⟶ RD := gpt (realPt t) ≫ rdIso.inv

/-- Sections of a representable sheaf are maps of stages, and their maps are `ysh.map`. -/
theorem secMap_ysh {U V : Stage} (f : U ⟶ V) : secMap (F := ysh.obj V) (V := U) f = ysh.map f := by
  apply (secEquiv _ _).injective
  rw [secEquiv_secMap, secEquiv_apply]
  exact (Category.id_comp f).symm

/-! ### Evaluation -/

/-- Evaluation of `X^(R_D)` at a global point of `R_D`. -/
def evAt (r : 𝟙_ Sh ⟶ RD) (X : Sh) : (ihom RD).obj X ⟶ X :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit _ ≫ r) (𝟙 _) ≫
    (ihom.ev RD).app X

theorem evAt_natural (r : 𝟙_ Sh ⟶ RD) {X Y : Sh} (f : X ⟶ Y) :
    evAt r X ≫ f = (ihom RD).map f ≫ evAt r Y := by
  rw [evAt, evAt, Category.assoc, ← ihom.ev_naturality, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerLeft, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_toUnit_assoc,
    Category.id_comp, Category.comp_id]

theorem curry_evAt (r : 𝟙_ Sh ⟶ RD) {W X : Sh} (H : RD ⊗ W ⟶ X) :
    curry H ≫ evAt r X =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit W ≫ r) (𝟙 W) ≫ H := by
  rw [evAt, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    CartesianMonoidalCategory.comp_toUnit_assoc, Category.comp_id]
  conv_rhs => rw [← uncurry_curry H, uncurry_eq]
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]

/-! ### The quotient -/

/-- **`Q_R X`**: the coequalizer of the evaluations at `0` and `1`. -/
def Q (X : Sh) : Sh := coequalizer (evAt (realR 0) X) (evAt (realR 1) X)

/-- The quotient map `η_X : X ⟶ Q_R X`. -/
def eta (X : Sh) : X ⟶ Q X := coequalizer.π _ _

theorem eta_condition (X : Sh) : evAt (realR 0) X ≫ eta X = evAt (realR 1) X ≫ eta X :=
  coequalizer.condition _ _

instance (X : Sh) : Epi (eta X) := coequalizer.π_epi

/-- Functoriality of `Q_R`. -/
def Qmap {X Y : Sh} (f : X ⟶ Y) : Q X ⟶ Q Y :=
  coequalizer.desc (f ≫ eta Y) (by
    rw [← Category.assoc, evAt_natural, Category.assoc, eta_condition, ← Category.assoc,
      ← evAt_natural, Category.assoc])

@[reassoc]
theorem eta_Qmap {X Y : Sh} (f : X ⟶ Y) : eta X ≫ Qmap f = f ≫ eta Y :=
  coequalizer.π_desc _ _

theorem Qmap_id (X : Sh) : Qmap (𝟙 X) = 𝟙 (Q X) :=
  (cancel_epi (eta X)).mp (by rw [eta_Qmap, Category.id_comp, Category.comp_id])

theorem Qmap_comp {X Y Z : Sh} (f : X ⟶ Y) (g : Y ⟶ Z) : Qmap (f ≫ g) = Qmap f ≫ Qmap g :=
  (cancel_epi (eta X)).mp (by rw [eta_Qmap, eta_Qmap_assoc, eta_Qmap, Category.assoc])

/-! ### Iterates -/

/-- `Q_R^m X`, outer-first: `Q_R^(m+1) X = Q_R (Q_R^m X)`. -/
def Qit : ℕ → Sh → Sh
  | 0, X => X
  | m + 1, X => Q (Qit m X)

/-- `η^m : X ⟶ Q_R^m X`, with `η^(m+1) = η_(Q_R^m X) ∘ η^m`. -/
def etaIt : (m : ℕ) → (X : Sh) → (X ⟶ Qit m X)
  | 0, X => 𝟙 X
  | m + 1, X => etaIt m X ≫ eta (Qit m X)

/-- `Q_R^m f`. -/
def QmapIt : (m : ℕ) → {X Y : Sh} → (X ⟶ Y) → (Qit m X ⟶ Qit m Y)
  | 0, _, _, f => f
  | m + 1, _, _, f => Qmap (QmapIt m f)

theorem etaIt_zero (X : Sh) : etaIt 0 X = 𝟙 X := rfl

theorem etaIt_succ (m : ℕ) (X : Sh) : etaIt (m + 1) X = etaIt m X ≫ eta (Qit m X) := rfl

/-- **Naturality of `η^m`.** -/
@[reassoc]
theorem etaIt_natural : ∀ (m : ℕ) {X Y : Sh} (f : X ⟶ Y),
    f ≫ etaIt m Y = etaIt m X ≫ QmapIt m f
  | 0, _, _, f => by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    rw [Category.comp_id, Category.id_comp]
  | m + 1, X, Y, f => by
    change f ≫ etaIt m Y ≫ eta (Qit m Y) = (etaIt m X ≫ eta (Qit m X)) ≫ Qmap (QmapIt m f)
    rw [← Category.assoc, etaIt_natural m f, Category.assoc, Category.assoc, eta_Qmap]

/-- The comparison `Q_R^m (Q_R X) ⟶ Q_R^(m+1) X`. -/
def shiftIt : (m : ℕ) → (X : Sh) → (Qit m (Q X) ⟶ Qit (m + 1) X)
  | 0, X => 𝟙 (Q X)
  | m + 1, X => Qmap (shiftIt m X)

/-- `η^(m+1)_X = η_X ≫ η^m_(Q_R X) ≫ shift`. -/
theorem etaIt_succ' : ∀ (m : ℕ) (X : Sh),
    etaIt (m + 1) X = eta X ≫ etaIt m (Q X) ≫ shiftIt m X
  | 0, X => by
    change 𝟙 X ≫ eta X = eta X ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
  | m + 1, X => by
    rw [etaIt_succ, etaIt_succ' m X]
    change (eta X ≫ etaIt m (Q X) ≫ shiftIt m X) ≫ eta (Qit (m + 1) X) =
      eta X ≫ (etaIt m (Q X) ≫ eta (Qit m (Q X))) ≫ Qmap (shiftIt m X)
    simp only [Category.assoc, eta_Qmap]

/-! ### Real paths are identified -/

/-- The map `R_D ⊗ yW ⟶ X` of a section of `X` over `W × ℝ`. -/
def homotopyMap {X : Sh} {W : Stage} (σ : Sec X (Stage.prod W real)) : RD ⊗ ysh.obj W ⟶ X :=
  (rdIso.hom ▷ ysh.obj W) ≫ (yprodIso real W).inv ≫ ysh.map (swapR' W) ≫ secMap σ

theorem lift_ysh_yprodIso_inv {W U V : Stage} (a : W ⟶ U) (b : W ⟶ V) :
    CartesianMonoidalCategory.lift (ysh.map a) (ysh.map b) ≫ (yprodIso U V).inv =
      ysh.map (lift a b) := by
  rw [Iso.comp_inv_eq]
  change _ = ysh.map (lift a b) ≫
    CartesianMonoidalCategory.lift (ysh.map (fst U V)) (ysh.map (snd U V))
  rw [CartesianMonoidalCategory.comp_lift, ← Functor.map_comp, ← Functor.map_comp, fst_lift,
    snd_lift]

theorem lift_realR_homotopyMap {X : Sh} {W : Stage} (σ : Sec X (Stage.prod W real)) (t : ℝ) :
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit (ysh.obj W) ≫ realR t)
        (𝟙 _) ≫ homotopyMap σ = ysh.map (incl W t) ≫ secMap σ := by
  have h1 : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.toUnit (ysh.obj W) ≫ realR t) (𝟙 _) ≫ (rdIso.hom ▷ ysh.obj W) =
        CartesianMonoidalCategory.lift (ysh.map (constReal W t)) (ysh.map (𝟙 W)) := by
    erw [CartesianMonoidalCategory.lift_whiskerRight]
    rw [realR, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, gpt, ← Category.assoc, toUnit_terminalIso,
      ← Functor.map_comp, CategoryTheory.Functor.map_id]
    rfl
  have h2 : lift (constReal W t) (𝟙 W) ≫ swapR' W = incl W t := hom_ext fun _ => rfl
  rw [homotopyMap, ← Category.assoc, h1, ← Category.assoc, lift_ysh_yprodIso_inv,
    ← Category.assoc, ← Functor.map_comp, h2]

/-- **Real paths are identified by `η`.** -/
theorem eta_path {X : Sh} {W : Stage} (σ : Sec X (Stage.prod W real)) :
    ysh.map (incl W 0) ≫ secMap σ ≫ eta X = ysh.map (incl W 1) ≫ secMap σ ≫ eta X := by
  rw [← Category.assoc, ← Category.assoc, ← lift_realR_homotopyMap, ← lift_realR_homotopyMap,
    ← curry_evAt, ← curry_evAt, Category.assoc, Category.assoc, eta_condition]

/-- **`η` identifies `ℝ`-homotopic maps of stages.** -/
theorem eta_homotopic {W V : Stage} {f g : W ⟶ V} (H : C(W.X × ℝ, V.X))
    (h₀ : ∀ w, H (w, 0) = f w) (h₁ : ∀ w, H (w, 1) = g w) :
    ysh.map f ≫ eta (ysh.obj V) = ysh.map g ≫ eta (ysh.obj V) := by
  have e₀ : incl W 0 ≫ homOfReal H = f := hom_ext fun w => (incl_homOfReal H 0 w).trans (h₀ w)
  have e₁ : incl W 1 ≫ homOfReal H = g := hom_ext fun w => (incl_homOfReal H 1 w).trans (h₁ w)
  have := eta_path (X := ysh.obj V) (W := W) (homOfReal H)
  rw [secMap_ysh, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    e₀, e₁] at this
  exact this

end InternalHeight
