import PointlessEnd.Logic
import PointlessEnd.Adjoints
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Pieces are path components

For every sheaf `X` on the chart site, two global points of `X` have the same image under
`θ : Γ X → Π X` iff they are joined by **one** real path, a section `γ` of `X` at the chart `ℝ`
with `γ(0) = x` and `γ(1) = y` (`theta_eq_iff_path`). So `Π X ≅ Γ X / (joined by a real path)`.

* Colimit relations become finite chains of paths, because any two points of a chart are joined
  by a path (`exists_path`).
* Chains concatenate into one path by gluing over the open cover of `ℝ` by `(-∞, 2/3)` and
  `(1/3, ∞)`, with reparametrizations that are constant on the overlap (`concat`). This works for
  arbitrary sheaves.
-/

noncomputable section

open Set CategoryTheory Limits Opposite TopologicalSpace RealContinuity

namespace PointlessEnd

namespace Chart

/-! ### Chart maps of continuous functions -/

/-- The chart map `ℝ ⟶ ℝ` of a continuous function. -/
def cmap (c : C(ℝ, ℝ)) : real ⟶ real := ofFrameHom (Opens.comap c)

theorem cmap_apply (c : C(ℝ, ℝ)) (W : Opens ℝ) : cmap c W = Opens.comap c W := rfl

theorem ptAt_cmap (t : ℝ) (c : C(ℝ, ℝ)) : ptAt t ≫ cmap c = ptAt (c t) := by
  ext W
  exact Iff.rfl

/-- A map into `ℝ` landing in an open on which `c` is constant `v` composes with `c` to the
constant map at `v`. -/
theorem comp_cmap_const {V : Chart} (h : V ⟶ real) {U : Opens ℝ} (hU : h U = ⊤) (c : C(ℝ, ℝ))
    {v : ℝ} (hc : ∀ t ∈ U, c t = v) : h ≫ cmap c = toPt V ≫ ptAt v := by
  ext W
  rw [comp_apply, comp_apply, cmap_apply]
  by_cases hv : v ∈ W
  · have h1 : U ≤ Opens.comap c W := fun t ht => by
      change c t ∈ W
      rw [hc t ht]
      exact hv
    have : h (Opens.comap c W) = ⊤ := top_unique (hU.symm.le.trans (hom_mono h h1))
    rw [this]
    change ⊤ = ⨆ (_ : v ∈ W), (⊤ : O V)
    rw [iSup_pos hv]
  · have h1 : Opens.comap c W ⊓ U = ⊥ := by
      refine eq_bot_iff.mpr fun t ⟨ht1, ht2⟩ => ?_
      change c t ∈ W at ht1
      rw [hc t ht2] at ht1
      exact hv ht1
    have : h (Opens.comap c W) = ⊥ := by
      calc h (Opens.comap c W) = h (Opens.comap c W) ⊓ h U := by rw [hU, inf_top_eq]
        _ = h (Opens.comap c W ⊓ U) := (map_inf h _ _).symm
        _ = ⊥ := by rw [h1, map_bot]
    rw [this]
    change ⊥ = ⨆ (_ : v ∈ W), (⊤ : O V)
    rw [iSup_neg hv]

/-! ### Reversal -/

/-- `t ↦ 1 - t`. -/
def revC : C(ℝ, ℝ) := ⟨fun t => 1 - t, by fun_prop⟩

theorem ptAt_zero_rev : ptAt 0 ≫ cmap revC = ptAt 1 := by
  rw [ptAt_cmap]
  congr 1
  change (1 : ℝ) - 0 = 1
  norm_num

theorem ptAt_one_rev : ptAt 1 ≫ cmap revC = ptAt 0 := by
  rw [ptAt_cmap]
  congr 1
  change (1 : ℝ) - 1 = 0
  norm_num

/-! ### The cover of `ℝ` by two rays -/

theorem isOpenEmbedding_lo : Topology.IsOpenEmbedding (fun t : ℝ => 2 / 3 - Real.exp t) :=
  (Homeomorph.subLeft (2 / 3 : ℝ)).isOpenEmbedding.comp Real.isOpenEmbedding_exp

theorem isOpenEmbedding_hi : Topology.IsOpenEmbedding (fun t : ℝ => 1 / 3 + Real.exp t) :=
  (Homeomorph.addLeft (1 / 3 : ℝ)).isOpenEmbedding.comp Real.isOpenEmbedding_exp

theorem range_lo : range (fun t : ℝ => 2 / 3 - Real.exp t) = Iio (2 / 3) := by
  rw [show (fun t : ℝ => 2 / 3 - Real.exp t) = (fun x => 2 / 3 - x) ∘ Real.exp from rfl,
    range_comp, Real.range_exp, image_const_sub_Ioi, sub_zero]

theorem range_hi : range (fun t : ℝ => 1 / 3 + Real.exp t) = Ioi (1 / 3) := by
  rw [show (fun t : ℝ => 1 / 3 + Real.exp t) = (fun x => 1 / 3 + x) ∘ Real.exp from rfl,
    range_comp, Real.range_exp, image_const_add_Ioi, add_zero]

/-- The open embedding of `ℝ` onto `(-∞, 2/3)`. -/
def eLo : real ⟶ real := ofFrameHom (Opens.comap ⟨_, isOpenEmbedding_lo.continuous⟩)

/-- The open embedding of `ℝ` onto `(1/3, ∞)`. -/
def eHi : real ⟶ real := ofFrameHom (Opens.comap ⟨_, isOpenEmbedding_hi.continuous⟩)

theorem isOpenEmb_eLo : IsOpenEmb eLo (oIio (2 / 3)) := by
  have h := isOpenEmb_comap isOpenEmbedding_lo
  have e : (⟨range (fun t : ℝ => 2 / 3 - Real.exp t), isOpenEmbedding_lo.isOpen_range⟩ :
      Opens ℝ) = oIio (2 / 3) := Opens.ext range_lo
  rw [e] at h
  exact h

theorem isOpenEmb_eHi : IsOpenEmb eHi (oIoi (1 / 3)) := by
  have h := isOpenEmb_comap isOpenEmbedding_hi
  have e : (⟨range (fun t : ℝ => 1 / 3 + Real.exp t), isOpenEmbedding_hi.isOpen_range⟩ :
      Opens ℝ) = oIoi (1 / 3) := Opens.ext range_hi
  rw [e] at h
  exact h

/-- The two arrows of the cover. -/
def rayArrow (i : Bool) : real ⟶ real := cond i eHi eLo

theorem rays_cover : Sieve.generate (Presieve.ofArrows (fun _ : Bool => real) rayArrow) ∈
    topology real := by
  rw [mem_topology_iff]
  refine top_unique ?_
  have h1 : oIio (2 / 3) ≤ imgSup (Sieve.generate
      (Presieve.ofArrows (fun _ : Bool => real) rayArrow)).arrows :=
    le_imgSup ⟨real, 𝟙 real, eLo, Presieve.ofArrows.mk false, Category.id_comp _⟩ isOpenEmb_eLo
  have h2 : oIoi (1 / 3) ≤ imgSup (Sieve.generate
      (Presieve.ofArrows (fun _ : Bool => real) rayArrow)).arrows :=
    le_imgSup ⟨real, 𝟙 real, eHi, Presieve.ofArrows.mk true, Category.id_comp _⟩ isOpenEmb_eHi
  refine le_trans ?_ (sup_le h1 h2)
  intro t _
  by_cases ht : t < 2 / 3
  · exact Or.inl ht
  · exact Or.inr (show (1 / 3 : ℝ) < t by linarith [not_lt.mp ht])

/-! ### Concatenation of paths -/

/-- `t ↦ min (3t) 1`: `0` at `0`, constant `1` on `(1/3, ∞)`. -/
def c₁ : C(ℝ, ℝ) := ⟨fun t => min (3 * t) 1, by fun_prop⟩

/-- `t ↦ max (3t - 2) 0`: constant `0` on `(-∞, 2/3)`, `1` at `1`. -/
def c₂ : C(ℝ, ℝ) := ⟨fun t => max (3 * t - 2) 0, by fun_prop⟩

theorem c₁_overlap : ∀ t ∈ oIoo (1 / 3) (2 / 3), c₁ t = 1 := by
  rintro t ⟨h1, -⟩
  change min (3 * t) 1 = 1
  exact min_eq_right (by linarith)

theorem c₂_overlap : ∀ t ∈ oIoo (1 / 3) (2 / 3), c₂ t = 0 := by
  rintro t ⟨-, h2⟩
  change max (3 * t - 2) 0 = 0
  exact max_eq_right (by linarith)

theorem overlap_top {Z : Chart} (k : Z ⟶ real) (h1 : k (oIio (2 / 3)) = ⊤)
    (h2 : k (oIoi (1 / 3)) = ⊤) : k (oIoo (1 / 3) (2 / 3)) = ⊤ := by
  have : oIoo (1 / 3) (2 / 3) = oIoi (1 / 3) ⊓ oIio (2 / 3) := Opens.ext (Ioi_inter_Iio).symm
  rw [this, map_inf, h1, h2, inf_top_eq]

/-- **Concatenation of paths** in an arbitrary sheaf. -/
theorem concat (X : Sh) (α β : Sec X real) (h : res X (ptAt 1) α = res X (ptAt 0) β) :
    ∃ δ : Sec X real, res X (ptAt 0) δ = res X (ptAt 0) α ∧
      res X (ptAt 1) δ = res X (ptAt 1) β := by
  let x : (i : Bool) → X.obj.obj (op real) :=
    fun i => cond i (res X (eHi ≫ cmap c₂) β) (res X (eLo ≫ cmap c₁) α)
  have hsh : Presieve.IsSheafFor X.obj (Presieve.ofArrows (fun _ : Bool => real) rayArrow) :=
    (Presieve.isSheafFor_iff_generate _).mpr (sheaf_isSheaf X _ rays_cover)
  rw [Presieve.isSheafFor_arrows_iff] at hsh
  -- the overlap: both sides are the constant section at the common endpoint
  have hlo : ∀ {Z : Chart} (k : Z ⟶ real), k (oIio (2 / 3)) = ⊤ → k (oIoi (1 / 3)) = ⊤ →
      res X (k ≫ cmap c₁) α = res X (k ≫ cmap c₂) β := by
    intro Z k h1 h2
    have hk := overlap_top k h1 h2
    rw [comp_cmap_const k hk c₁ c₁_overlap, comp_cmap_const k hk c₂ c₂_overlap, res_comp,
      res_comp, h]
  have hcompat : Presieve.Arrows.Compatible X.obj rayArrow x := by
    intro i j Z gi gj he
    change res X gi (x i) = res X gj (x j)
    cases i <;> cases j
    · change res X gi (res X (eLo ≫ cmap c₁) α) = res X gj (res X (eLo ≫ cmap c₁) α)
      rw [← res_comp, ← res_comp, ← Category.assoc, ← Category.assoc]
      change gi ≫ eLo = gj ≫ eLo at he
      rw [he]
    · change res X gi (res X (eLo ≫ cmap c₁) α) = res X gj (res X (eHi ≫ cmap c₂) β)
      change gi ≫ eLo = gj ≫ eHi at he
      rw [← res_comp, ← res_comp, ← Category.assoc, ← Category.assoc, he]
      refine hlo _ ?_ ?_
      · rw [← he]; exact isOpenEmb_eLo.comp_map_img
      · exact isOpenEmb_eHi.comp_map_img
    · change res X gi (res X (eHi ≫ cmap c₂) β) = res X gj (res X (eLo ≫ cmap c₁) α)
      change gi ≫ eHi = gj ≫ eLo at he
      rw [← res_comp, ← res_comp, ← Category.assoc, ← Category.assoc, he]
      refine (hlo _ ?_ ?_).symm
      · exact isOpenEmb_eLo.comp_map_img
      · rw [← he]; exact isOpenEmb_eHi.comp_map_img
    · change res X gi (res X (eHi ≫ cmap c₂) β) = res X gj (res X (eHi ≫ cmap c₂) β)
      rw [← res_comp, ← res_comp, ← Category.assoc, ← Category.assoc]
      change gi ≫ eHi = gj ≫ eHi at he
      rw [he]
  obtain ⟨δ, hδ, -⟩ := hsh x hcompat
  have hδlo : res X eLo δ = res X (eLo ≫ cmap c₁) α := hδ false
  have hδhi : res X eHi δ = res X (eHi ≫ cmap c₂) β := hδ true
  refine ⟨δ, ?_, ?_⟩
  · have h0 : (ptAt 0 : pt ⟶ real) (oIio (2 / 3)) = ⊤ := eq_true (show (0 : ℝ) < 2 / 3 by norm_num)
    have hfac := isOpenEmb_eLo.lift_comp (ptAt 0) h0
    rw [← hfac, res_comp, hδlo, ← res_comp, ← Category.assoc, hfac, ptAt_cmap]
    congr 2
    change min (3 * (0 : ℝ)) 1 = 0
    norm_num
  · have h1 : (ptAt 1 : pt ⟶ real) (oIoi (1 / 3)) = ⊤ := eq_true (show (1 / 3 : ℝ) < 1 by norm_num)
    have hfac := isOpenEmb_eHi.lift_comp (ptAt 1) h1
    rw [← hfac, res_comp, hδhi, ← res_comp, ← Category.assoc, hfac, ptAt_cmap]
    congr 2
    change max (3 * (1 : ℝ) - 2) 0 = 1
    norm_num

/-! ### Chains of paths -/

/-- Two elements of the diagram of `X` are **joined** if every point of the one is joined by a
real path to every point of the other. -/
def Joined (X : Sh) (u v : Σ j : Chartᵒᵖ, X.obj.obj j) : Prop :=
  ∀ (p : pt ⟶ u.1.unop) (p' : pt ⟶ v.1.unop),
    ∃ γ : Sec X real, res X (ptAt 0) γ = res X p u.2 ∧ res X (ptAt 1) γ = res X p' v.2

theorem joined_refl (X : Sh) (u : Σ j : Chartᵒᵖ, X.obj.obj j) : Joined X u u := by
  intro p p'
  obtain ⟨γ, h0, h1⟩ := exists_path u.1.unop p p'
  exact ⟨res X γ u.2, by rw [← res_comp, h0], by rw [← res_comp, h1]⟩

theorem joined_symm (X : Sh) {u v : Σ j : Chartᵒᵖ, X.obj.obj j} (h : Joined X u v) :
    Joined X v u := by
  intro p p'
  obtain ⟨γ, h0, h1⟩ := h p' p
  exact ⟨res X (cmap revC) γ, by rw [← res_comp, ptAt_zero_rev, h1],
    by rw [← res_comp, ptAt_one_rev, h0]⟩

theorem joined_trans (X : Sh) {u v w : Σ j : Chartᵒᵖ, X.obj.obj j} (h : Joined X u v)
    (h' : Joined X v w) : Joined X u w := by
  intro p p''
  obtain ⟨q⟩ := nonempty_point v.1.unop
  obtain ⟨γ₁, h₁0, h₁1⟩ := h p q
  obtain ⟨γ₂, h₂0, h₂1⟩ := h' q p''
  obtain ⟨δ, hδ0, hδ1⟩ := concat X γ₁ γ₂ (h₁1.trans h₂0.symm)
  exact ⟨δ, hδ0.trans h₁0, hδ1.trans h₂1⟩

theorem joined_of_rel (X : Sh) {u v : Σ j : Chartᵒᵖ, X.obj.obj j}
    (h : X.obj.ColimitTypeRel u v) : Joined X u v := by
  obtain ⟨f, hf⟩ := h
  intro p p'
  obtain ⟨γ, h0, h1⟩ := exists_path u.1.unop p (p' ≫ f.unop)
  refine ⟨res X γ u.2, by rw [← res_comp, h0], ?_⟩
  rw [← res_comp, h1, res_comp, hf]
  rfl

theorem joined_of_eqvGen (X : Sh) {u v : Σ j : Chartᵒᵖ, X.obj.obj j}
    (h : Relation.EqvGen X.obj.ColimitTypeRel u v) : Joined X u v := by
  induction h with
  | rel _ _ h => exact joined_of_rel X h
  | refl u => exact joined_refl X u
  | symm _ _ _ ih => exact joined_symm X ih
  | trans _ _ _ _ _ ih ih' => exact joined_trans X ih ih'

/-! ### Pieces are path components -/

/-- The two ends of a path have the same piece. -/
theorem theta_eq_of_path (X : Sh) (γ : Sec X real) :
    colimit.ι X.obj (op pt) (res X (ptAt 0) γ) = colimit.ι X.obj (op pt) (res X (ptAt 1) γ) :=
  (ConcreteCategory.congr_hom (colimit.w X.obj (ptAt 0).op) γ).trans
    (ConcreteCategory.congr_hom (colimit.w X.obj (ptAt 1).op) γ).symm

/-- Points with the same piece are joined by one path. -/
theorem exists_path_of_theta_eq (X : Sh) {x y : Sec X pt}
    (h : colimit.ι X.obj (op pt) x = colimit.ι X.obj (op pt) y) :
    ∃ γ : Sec X real, res X (ptAt 0) γ = x ∧ res X (ptAt 1) γ = y := by
  obtain ⟨γ, h0, h1⟩ := joined_of_eqvGen X (Types.colimit_eq h) (𝟙 pt) (𝟙 pt)
  exact ⟨γ, h0.trans (res_id X x), h1.trans (res_id X y)⟩

/-- **`Π X = Γ X / (joined by a real path)`.** -/
theorem theta_eq_iff_path (X : Sh) (x y : Sec X pt) :
    colimit.ι X.obj (op pt) x = colimit.ι X.obj (op pt) y ↔
      ∃ γ : Sec X real, res X (ptAt 0) γ = x ∧ res X (ptAt 1) γ = y := by
  refine ⟨exists_path_of_theta_eq X, ?_⟩
  rintro ⟨γ, rfl, rfl⟩
  exact theta_eq_of_path X γ

end Chart

end PointlessEnd
