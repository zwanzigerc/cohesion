import PointlessEnd.RealObject

/-!
# The contraction of `L_e`, as a map of sheaves

The minimal site has no locale products, so the homotopy that pushes the pointless end into
the collar is a map of SHEAVES

  `H : yℝ × yL_e ⟶ yL_e`,   `H(s, z) = max(z, φ(s))`,

with `φ(s) = max 0 (min (1/2) (s/2))`, so `φ 0 = 0`, `φ 1 = 1/2` and `0 ≤ φ ≤ 1/2`.
At a chart `W`, a section is a pair `(g, f)` of locale maps `g : W → ℝ`, `f : W → L_e`, and
`H(g, f) : W → L_e` is the frame homomorphism glued (`GlueData`) from

* the coordinate `max(t ∘ f, φ ∘ g)`, the maximum of the two frame-valued cuts, and
* the end part `d ↦ f^*(D d) ⊔ (φ ∘ g > 0)`.

`H` is natural in `W` (`comp_contr`), because gluing and the maximum of cuts commute with
frame homomorphisms. At time `0` it is the identity (`contr_zero`). At time `1` it lands in
the collar interval `((1/4, 1), ⊥)` (`contr_one_collar`), which is the image of an open
embedding of `ℝ`.
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory RealContinuity TopologicalSpace

namespace PointlessEnd

namespace Chart

/-! ### The time reparametrization -/

/-- `φ(s) = max 0 (min (1/2) (s/2))`. -/
def phiFun : C(ℝ, ℝ) := ⟨fun s => max 0 (min (1 / 2) (s / 2)), by fun_prop⟩

theorem phiFun_apply (s : ℝ) : phiFun s = max 0 (min (1 / 2) (s / 2)) := rfl

theorem phiFun_zero : phiFun 0 = 0 := by simp [phiFun_apply]

theorem phiFun_one : phiFun 1 = 1 / 2 := by norm_num [phiFun_apply]

theorem phiFun_le (s : ℝ) : phiFun s ≤ 1 / 2 := max_le (by norm_num) (min_le_left _ _)

/-- `φ` as a chart map `ℝ ⟶ ℝ`. -/
def phiMap : real ⟶ real := ofFrameHom (Opens.comap phiFun)

/-- The coordinate `t : L_e ⟶ ℝ`. -/
def tMap {e : P} (he : e ≠ ⊥) : endc e he ⟶ real := ofFrameHom (tHom e)

@[simp] theorem tMap_apply {e : P} (he : e ≠ ⊥) (W : Opens ℝ) : tMap he W = tHom e W := rfl

/-- Values of the constant time `x` after `φ`: the truth value of `φ x ∈ V`. -/
theorem const_phi_apply (W : Chart) (x : ℝ) (V : Opens ℝ) :
    ((toPt W ≫ ptAt x) ≫ phiMap) V = ⨆ (_ : phiFun x ∈ V), (⊤ : O W) := rfl

theorem cutOf_map {V W : Chart} (k : W ⟶ V) (h : V ⟶ real) :
    (cutOf h).map (toFrameHom k) = cutOf (k ≫ h) := by
  rw [CutModel.map, cutOf, CutModel.toHom_ofHom]
  rfl

theorem cutOf_toHom {V : Chart} (h : V ⟶ real) : (cutOf h).toHom = toFrameHom h :=
  CutModel.toHom_ofHom _

/-! ### The glue data of the contraction -/

variable {e : P} {he : e ≠ ⊥}

theorem GlueData.ext' {A : Type*} [Order.Frame A] {D D' : GlueData e A} (hσ : D.σ = D'.σ)
    (hδ : ∀ d, D.δ d = D'.δ d) : D = D' := by
  cases D
  cases D'
  cases hσ
  have : (fun d => _) = _ := funext hδ
  simp only at this
  subst this
  rfl

/-- The coordinate of the contraction: `max(t ∘ f, φ ∘ g)`. -/
def contrσ {W : Chart} (g : W ⟶ real) (f : W ⟶ endc e he) : CutModel (O W) :=
  (cutOf (f ≫ tMap he)).max (cutOf (g ≫ phiMap))

theorem phiMap_oIio_one {W : Chart} (g : W ⟶ real) : (g ≫ phiMap) (oIio 1) = ⊤ := by
  have : phiMap (oIio 1) = ⊤ := Opens.ext (eq_univ_of_forall fun s =>
    lt_of_le_of_lt (phiFun_le s) (by norm_num : (1 / 2 : ℝ) < 1))
  rw [comp_apply, this, map_top]

theorem tMap_oIio_one {W : Chart} (f : W ⟶ endc e he) : (f ≫ tMap he) (oIio 1) = ⊤ := by
  rw [comp_apply, tMap_apply, tHom_Iio_one, map_top]

/-- **The glue data of the contraction** at `(g, f)`. -/
def contrData {W : Chart} (g : W ⟶ real) (f : W ⟶ endc e he) : GlueData e (O W) where
  σ := (contrσ g f).toHom
  δ d := f (Dopen e d) ⊔ (g ≫ phiMap) (oIoi 0)
  δ_inf a b := by rw [Dopen_inf, map_inf, sup_inf_right]
  δ_sSup S := by
    have h1 : f (Dopen e (sSup S)) ≤ (f ≫ tMap he) (oIoi 0) ⊔ ⨆ a ∈ S, f (Dopen e a) := by
      have := hom_mono f (Dopen_sSup_le e S)
      rw [map_sup, map_iSup₂, ← tHom_Ioi_zero] at this
      exact this
    have h2 : (contrσ g f).toHom (oIoi 0) =
        (f ≫ tMap he) (oIoi 0) ⊔ (g ≫ phiMap) (oIoi 0) := by
      have := CutModel.toHom_oIoi (contrσ g f) 0
      simp only [Rat.cast_zero] at this
      rw [this]
      change (f ≫ tMap he) (oIoi ((0 : ℚ) : ℝ)) ⊔ (g ≫ phiMap) (oIoi ((0 : ℚ) : ℝ)) = _
      rw [Rat.cast_zero]
    rw [h2]
    calc f (Dopen e (sSup S)) ⊔ (g ≫ phiMap) (oIoi 0)
        ≤ ((f ≫ tMap he) (oIoi 0) ⊔ ⨆ a ∈ S, f (Dopen e a)) ⊔ (g ≫ phiMap) (oIoi 0) :=
          sup_le_sup_right h1 _
      _ ≤ ((f ≫ tMap he) (oIoi 0) ⊔ (g ≫ phiMap) (oIoi 0)) ⊔
            ⨆ a ∈ S, (f (Dopen e a) ⊔ (g ≫ phiMap) (oIoi 0)) := by
          refine sup_le (sup_le (le_sup_of_le_left le_sup_left) ?_)
            (le_sup_of_le_left le_sup_right)
          exact le_sup_of_le_right (iSup₂_mono fun a _ => le_sup_left)
  δ_e := by rw [Dopen_self, map_top, top_sup_eq]
  σ_Iio_one := by
    have := CutModel.toHom_oIio (contrσ g f) 1
    simp only [Rat.cast_one] at this
    rw [this]
    change (f ≫ tMap he) (oIio ((1 : ℚ) : ℝ)) ⊓ (g ≫ phiMap) (oIio ((1 : ℚ) : ℝ)) = ⊤
    simp only [Rat.cast_one]
    rw [tMap_oIio_one, phiMap_oIio_one, inf_top_eq]

/-- **The contraction** at a chart `W`. -/
def contr {W : Chart} (g : W ⟶ real) (f : W ⟶ endc e he) : W ⟶ endc e he :=
  ofFrameHom (contrData g f).toHom

/-- **Naturality of the contraction.** -/
theorem comp_contr {W W' : Chart} (k : W' ⟶ W) (g : W ⟶ real) (f : W ⟶ endc e he) :
    k ≫ contr g f = contr (k ≫ g) (k ≫ f) := by
  change (toFrameHom k).comp (contrData g f).toHom = (contrData (k ≫ g) (k ≫ f)).toHom
  rw [GlueData.comp_toHom]
  congr 1
  apply GlueData.ext'
  · change (toFrameHom k).comp (contrσ g f).toHom = (contrσ (k ≫ g) (k ≫ f)).toHom
    rw [← CutModel.toHom_map, contrσ, contrσ, CutModel.max_map, cutOf_map, cutOf_map]
    rfl
  · intro d
    change k (f (Dopen e d) ⊔ (g ≫ phiMap) (oIoi 0)) = _
    rw [map_sup]
    rfl

/-- **The contraction as a map of sheaves** `yℝ × yL_e ⟶ yL_e`. -/
def contrSh (e : P) (he : e ≠ ⊥) : ysh.obj real ⊗ ysh.obj (endc e he) ⟶ ysh.obj (endc e he) :=
  ObjectProperty.homMk {
    app := fun W => ↾fun p => contr (secHom p.1) (secHom p.2)
    naturality := fun W W' k => by
      ext p
      exact (comp_contr k.unop (secHom p.1) (secHom p.2)).symm }

theorem contrSh_app {W : Chart} (g : W ⟶ real) (f : W ⟶ endc e he) :
    (contrSh e he).hom.app (op W) ((g, f) : (W ⟶ real) × (W ⟶ endc e he)) = contr g f := rfl

/-! ### The two ends of the contraction -/

/-- **At time `0` the contraction is the identity.** -/
theorem contr_zero {W : Chart} (f : W ⟶ endc e he) : contr (toPt W ≫ ptAt 0) f = f := by
  have hσ : contrσ (toPt W ≫ ptAt 0) f = cutOf (f ≫ tMap he) := by
    ext q : 2
    · change (f ≫ tMap he) (oIoi q) ⊔ ((toPt W ≫ ptAt 0) ≫ phiMap) (oIoi q) = (f ≫ tMap he) (oIoi q)
      rw [const_phi_apply, phiFun_zero]
      by_cases hq : (q : ℝ) < 0
      · have : (f ≫ tMap he) (oIoi q) = ⊤ := by
          rw [comp_apply, tMap_apply]
          have e1 : tHom e (oIoi q) = ⊤ := by
            apply G.ext
            · exact Opens.ext (by
                ext s
                exact ⟨fun h => h.2, fun h => ⟨lt_trans hq h.1, h⟩⟩)
            · exact endVal_of_mem (show (0 : ℝ) ∈ oIoi q from hq)
          rw [e1, map_top]
        rw [this, top_sup_eq]
      · rw [iSup_neg (show ¬ (0 : ℝ) ∈ oIoi q from hq), sup_bot_eq]
    · change (f ≫ tMap he) (oIio q) ⊓ ((toPt W ≫ ptAt 0) ≫ phiMap) (oIio q) = (f ≫ tMap he) (oIio q)
      rw [const_phi_apply, phiFun_zero]
      by_cases hq : (0 : ℝ) < q
      · rw [iSup_pos (show (0 : ℝ) ∈ oIio q from hq), inf_top_eq]
      · have : (f ≫ tMap he) (oIio q) = ⊥ := by
          rw [comp_apply, tMap_apply]
          have e1 : tHom e (oIio q) = ⊥ := by
            apply G.eq_bot_iff_V.mpr
            ext s
            simp only [tHom_V, coe_oIio, mem_inter_iff, mem_Iio, mem_Ioo, mem_empty_iff_false,
              iff_false]
            intro h
            exact hq (lt_trans h.2.1 h.1)
          rw [e1, map_bot]
        rw [this, bot_inf_eq]
  have hD : contrData (toPt W ≫ ptAt 0) f = GlueData.ofHom (toFrameHom f) := by
    apply GlueData.ext'
    · change (contrσ (toPt W ≫ ptAt 0) f).toHom = (toFrameHom f).comp (tHom e)
      rw [hσ, cutOf_toHom]
      rfl
    · intro d
      change f (Dopen e d) ⊔ ((toPt W ≫ ptAt 0) ≫ phiMap) (oIoi 0) = f (Dopen e d)
      rw [const_phi_apply, phiFun_zero,
        iSup_neg (show ¬ (0 : ℝ) ∈ oIoi 0 from fun h => lt_irrefl (0 : ℝ) h), sup_bot_eq]
  change ofFrameHom (contrData (toPt W ≫ ptAt 0) f).toHom = f
  rw [hD, GlueData.toHom_ofHom]
  rfl

/-- The collar interval `((1/4, 1), ⊥)`. -/
abbrev collarQ (e : P) : G e := collarIvl e (1 / 4) 1 (by norm_num) le_rfl

/-- The open embedding `ℝ ⟶ L_e` onto `((1/4, 1), ⊥)`. -/
def collarQEmb (he : e ≠ ⊥) : real ⟶ endc e he :=
  collarEmb he (1 / 4) 1 (by norm_num) (by norm_num) le_rfl

theorem isOpenEmb_collarQEmb (he : e ≠ ⊥) : IsOpenEmb (collarQEmb he) (collarQ e) :=
  isOpenEmb_collarEmb he _ _ _

/-- **At time `1` the contraction lands in the collar interval `((1/4, 1), ⊥)`.** -/
theorem contr_one_collar {W : Chart} (f : W ⟶ endc e he) :
    contr (toPt W ≫ ptAt 1) f (collarQ e) = ⊤ := by
  apply top_unique
  refine le_trans ?_ ((contrData (toPt W ≫ ptAt 1) f).le_toFun_σ (collarQ e))
  have hV : (collarQ e).V = oIoi ((1 / 4 : ℚ) : ℝ) ⊓ oIio ((1 : ℚ) : ℝ) := by
    apply Opens.ext
    ext s
    simp only [collarQ, collarIvl, coe_oIoo, Opens.coe_inf, coe_oIoi, coe_oIio, mem_Ioo,
      mem_inter_iff, mem_Ioi, mem_Iio]
    push_cast
    rfl
  change ⊤ ≤ (contrσ (toPt W ≫ ptAt 1) f).toHom (collarQ e).V
  rw [hV, map_inf, CutModel.toHom_oIoi, CutModel.toHom_oIio]
  change ⊤ ≤ ((f ≫ tMap he) (oIoi ((1 / 4 : ℚ) : ℝ)) ⊔
      ((toPt W ≫ ptAt 1) ≫ phiMap) (oIoi ((1 / 4 : ℚ) : ℝ))) ⊓
    ((f ≫ tMap he) (oIio ((1 : ℚ) : ℝ)) ⊓ ((toPt W ≫ ptAt 1) ≫ phiMap) (oIio ((1 : ℚ) : ℝ)))
  rw [const_phi_apply, const_phi_apply, phiFun_one]
  simp only [Rat.cast_one]
  rw [tMap_oIio_one, iSup_pos (show (1 / 2 : ℝ) ∈ oIoi ((1 / 4 : ℚ) : ℝ) by
    change ((1 / 4 : ℚ) : ℝ) < 1 / 2; norm_num),
    iSup_pos (show (1 / 2 : ℝ) ∈ oIio 1 by change (1 / 2 : ℝ) < 1; norm_num)]
  simp

/-- At time `1` the contraction factors through `ℝ`. -/
theorem contr_one_factor {W : Chart} (f : W ⟶ endc e he) :
    ∃ ℓ : W ⟶ real, contr (toPt W ≫ ptAt 1) f = ℓ ≫ collarQEmb he :=
  ⟨(isOpenEmb_collarQEmb he).lift _ (contr_one_collar f),
    ((isOpenEmb_collarQEmb he).lift_comp _ _).symm⟩

end Chart

end PointlessEnd
