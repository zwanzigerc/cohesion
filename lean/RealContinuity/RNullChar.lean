import RealContinuity.StageInduction
import RealContinuity.RealObject

/-!
# Real-null sheaves are exactly the constant sheaves

`F` is `R`-null when the constant-path map `F ⟶ F^R`, the transpose of the projection
`R × F ⟶ F`, is invertible. For `R = yℝ` this map is, at a stage `V`, the restriction
`F(V) → F(ℝ × V)` along the projection (after `y(ℝ × V) ≅ yℝ × yV`), so `yℝ`-null means
`ℝ`-invariant. By stage triviality, `ℝ`-invariant sheaves have all restrictions
`F(*) → F(U)` bijective, so the counit `Δ Γ F ⟶ F` is invertible. Conversely constant
sheaves are `ℝ`-invariant. The statement transfers to the internal Dedekind reals along
`R_D ≅ yℝ`.
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed

namespace RealContinuity

namespace Stage

/-! ### Isomorphisms of sheaves are detected on sections -/

theorem isIso_iff_bijective_app {F G : Sh} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ V : Stage, Function.Bijective (φ.hom.app (op V)) := by
  constructor
  · intro _ V
    have : IsIso ((sheafToPresheaf topology Type).map φ) := Functor.map_isIso _ φ
    have : IsIso (((sheafToPresheaf topology Type).map φ).app (op V)) := inferInstance
    exact (isIso_iff_bijective _).mp this
  · intro h
    have : ∀ V : Stageᵒᵖ, IsIso (((sheafToPresheaf topology Type).map φ).app V) :=
      fun V => (isIso_iff_bijective _).mpr (h V.unop)
    have : IsIso ((sheafToPresheaf topology Type).map φ) := NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso φ (sheafToPresheaf topology Type)

/-! ### `ℝ`-invariant sheaves are constant -/

/-- The counit `Δ Γ F ⟶ F` of an `ℝ`-invariant sheaf is invertible: its components are
the restrictions along `U ⟶ *`, injective always and surjective by stage triviality. -/
theorem isIso_counit_of_rinv {F : Sh} (hF : RInv F) : IsIso (adjDiscPoints.counit.app F) :=
  (isIso_iff_bijective_app _).mpr fun V => ⟨res_toPoint_injective F V, triv_all V F hF⟩

/-- **Classification of `ℝ`-invariant sheaves.** -/
theorem rinv_iff_constant (F : Sh) : RInv F ↔ ∃ K : Type, Nonempty (F ≅ disc.obj K) := by
  constructor
  · intro hF
    have := isIso_counit_of_rinv hF
    exact ⟨points.obj F, ⟨(asIso (adjDiscPoints.counit.app F)).symm⟩⟩
  · rintro ⟨K, ⟨e⟩⟩
    exact rinv_of_iso e.symm (rinv_disc K)

/-! ### The constant-path map -/

/-- The constant-path map `F ⟶ F^R`: the transpose of the projection `R × F ⟶ F`. -/
def constPath (R F : Sh) : F ⟶ (ihom R).obj F :=
  curry (SemiCartesianMonoidalCategory.snd R F)

theorem secMap_constPath (R F : Sh) {V : Stage} (s : Sec F V) :
    secMap s ≫ constPath R F =
      curry (SemiCartesianMonoidalCategory.snd R (ysh.obj V) ≫ secMap s) := by
  rw [constPath, ← curry_natural_left]
  exact congrArg curry (CartesianMonoidalCategory.whiskerLeft_snd _ _)

/-- The constant-path map is invertible iff, at every stage, sections correspond
bijectively to maps `R × yV ⟶ F` by precomposition with the projection. -/
theorem isIso_constPath_iff (R F : Sh) : IsIso (constPath R F) ↔
    ∀ V : Stage, Function.Bijective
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

/-! ### Representable products -/

/-- `y(U × V) ≅ yU × yV`. -/
def yprodIso (U V : Stage) : ysh.obj (prod U V) ≅ ysh.obj U ⊗ ysh.obj V :=
  have : IsIso (CartesianMonoidalCategory.lift (ysh.map (fst U V)) (ysh.map (snd U V))) := by
    rw [isIso_iff_bijective_app]
    intro W
    refine ⟨fun f g h => ?_, fun p => ⟨lift p.1 p.2, ?_⟩⟩
    · exact prod_hom_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    · exact Prod.ext (fst_lift _ _) (snd_lift _ _)
  asIso (CartesianMonoidalCategory.lift (ysh.map (fst U V)) (ysh.map (snd U V)))

theorem yprodIso_hom_snd (U V : Stage) :
    (yprodIso U V).hom ≫ SemiCartesianMonoidalCategory.snd (ysh.obj U) (ysh.obj V) =
      ysh.map (snd U V) :=
  CartesianMonoidalCategory.lift_snd _ _

/-- Precomposition with the projection `yU × yV ⟶ yV` is restriction along `U × V ⟶ V`. -/
theorem bijective_snd_iff (F : Sh) (U V : Stage) :
    Function.Bijective
        (fun s : Sec F V => SemiCartesianMonoidalCategory.snd (ysh.obj U) (ysh.obj V) ≫ secMap s) ↔
      Function.Bijective (res F (snd U V)) := by
  have hb : Function.Bijective fun ψ : ysh.obj U ⊗ ysh.obj V ⟶ F =>
      secEquiv F (prod U V) ((yprodIso U V).hom ≫ ψ) := by
    refine (secEquiv F _).bijective.comp ⟨fun a b h => (cancel_epi _).mp h, fun c =>
      ⟨(yprodIso U V).inv ≫ c, Iso.hom_inv_id_assoc _ _⟩⟩
  have e : ((fun ψ : ysh.obj U ⊗ ysh.obj V ⟶ F => secEquiv F (prod U V) ((yprodIso U V).hom ≫ ψ)) ∘
      fun s : Sec F V => SemiCartesianMonoidalCategory.snd (ysh.obj U) (ysh.obj V) ≫ secMap s) =
        res F (snd U V) := by
    funext s
    change secEquiv F (prod U V) ((yprodIso U V).hom ≫
      SemiCartesianMonoidalCategory.snd (ysh.obj U) (ysh.obj V) ≫ secMap s) = res F (snd U V) s
    rw [← Category.assoc, yprodIso_hom_snd, ← secMap_res, secEquiv_secMap]
  rw [← e, Function.Bijective.of_comp_iff' hb]

/-! ### `yℝ`-null means `ℝ`-invariant -/

/-- The swap `W × ℝ ⟶ ℝ × W`. -/
def swapR (W : Stage) : prod W real ⟶ prod real W := lift (snd W real) (fst W real)

/-- Its inverse. -/
def swapR' (W : Stage) : prod real W ⟶ prod W real := lift (snd real W) (fst real W)

theorem bijective_res_swapR (F : Sh) (W : Stage) : Function.Bijective (res F (swapR W)) := by
  have h1 : swapR W ≫ swapR' W = 𝟙 _ := hom_ext fun _ => rfl
  have h2 : swapR' W ≫ swapR W = 𝟙 _ := hom_ext fun _ => rfl
  refine ⟨fun a b h => ?_, fun a => ⟨res F (swapR' W) a, ?_⟩⟩
  · have := congrArg (res F (swapR' W)) h
    rwa [← res_comp, ← res_comp, h2, res_id, res_id] at this
  · rw [← res_comp, h1, res_id]

theorem injective_res_fst (F : Sh) (W : Stage) : Function.Injective (res F (fst W real)) := by
  intro a b h
  have := congrArg (res F (i₀ W)) h
  rwa [← res_comp, ← res_comp, incl_fst, res_id, res_id] at this

/-- **`yℝ`-null sheaves are the `ℝ`-invariant ones.** -/
theorem isNull_real_iff_rinv (F : Sh) : IsIso (constPath (ysh.obj real) F) ↔ RInv F := by
  rw [isIso_constPath_iff]
  simp_rw [bijective_snd_iff]
  have key : ∀ W : Stage, Function.Bijective (res F (snd real W)) ↔
      Function.Surjective (res F (fst W real)) := by
    intro W
    have e : res F (fst W real) = res F (swapR W) ∘ res F (snd real W) := by
      funext s
      rw [Function.comp_apply, ← res_comp]
      rfl
    rw [← Function.Bijective.of_comp_iff' (bijective_res_swapR F W), ← e]
    exact ⟨fun h => h.2, fun h => ⟨injective_res_fst F W, h⟩⟩
  exact forall_congr' key

/-- **Classification of `yℝ`-null sheaves.** -/
theorem isNull_real_iff_constant (F : Sh) :
    IsIso (constPath (ysh.obj real) F) ↔ ∃ K : Type, Nonempty (F ≅ disc.obj K) :=
  (isNull_real_iff_rinv F).trans (rinv_iff_constant F)

/-- **Classification of `ℝ_D`-null sheaves.** For every sheaf `F`, the constant-path map
`F ⟶ F^(ℝ_D)` into the exponential by the internal Dedekind reals is invertible iff `F`
is constant. -/
theorem rdNull_iff_constant (F : Sh) :
    IsIso (constPath RD F) ↔ ∃ K : Type, Nonempty (F ≅ disc.obj K) :=
  (isIso_constPath_congr rdIso F).trans (isNull_real_iff_constant F)

end Stage

end RealContinuity
