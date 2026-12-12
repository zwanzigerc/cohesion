import PointlessEnd.Logic
import Mathlib.CategoryTheory.Adjunction.Quadruple
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Cohesion.Continuity

/-!
# The pre-cohesive adjoints of the chart topos

On `E = Sh(Chart, topology; Type)`:

* `Δ K` is the constant presheaf `K`: a sheaf, since charts are connected;
* `Γ F = F(pt)`;
* `Π F = colim_(Chartᵒᵖ) F`;
* `∇ K (U) = (points of U → K)`: a sheaf, since every point factors through a member of an
  open cover.

The units and counits are explicit, so `Π ⊣ Δ ⊣ Γ ⊣ ∇` holds by the triangle identities.
`Δ` is fully faithful (evaluation at the point), hence so is `∇`; `Δ` is a right adjoint,
so it preserves all limits.

**Siftedness without products.** The minimal site has no binary products of charts.
`Chartᵒᵖ` is still sifted: for charts `U, V`, the category of cospans `U ← W → V` is
connected. Every cospan maps to one from the point (restrict along a point of `W`), and two
cospans from the point are joined through a cospan from `ℝ`, built from paths in `U` and
`V` (`exists_path`). Hence `Π` preserves finite products.

The canonical `θ : Γ ⟶ Π` is the colimit coprojection at the point. It is surjective:
restrict a representative along a point of its chart.
-/

noncomputable section

open Set CategoryTheory Limits Opposite

namespace PointlessEnd

namespace Chart

/-! ### Siftedness -/

instance : Nonempty Chartᵒᵖ := ⟨op pt⟩

/-- Two cospans from the point are joined through a cospan from `ℝ`. -/
theorem zigzag_points {c₁ c₂ : Chartᵒᵖ}
    (h₁ h₂ : (c₁, c₂) ⟶ (Functor.diag Chartᵒᵖ).obj (op pt)) :
    Zigzag (StructuredArrow.mk h₁) (StructuredArrow.mk h₂) := by
  obtain ⟨γ, hγ0, hγ1⟩ := exists_path c₁.unop h₁.1.unop h₂.1.unop
  obtain ⟨δ, hδ0, hδ1⟩ := exists_path c₂.unop h₁.2.unop h₂.2.unop
  let Q : StructuredArrow (c₁, c₂) (Functor.diag Chartᵒᵖ) :=
    StructuredArrow.mk (Y := op real) ((γ.op, δ.op) : (c₁, c₂) ⟶ (op real, op real))
  have w₁ : Q.hom ≫ (Functor.diag Chartᵒᵖ).map (ptAt 0).op = h₁ := by
    refine Prod.ext ?_ ?_
    · change γ.op ≫ (ptAt 0).op = h₁.1
      rw [← op_comp, hγ0]
      rfl
    · change δ.op ≫ (ptAt 0).op = h₁.2
      rw [← op_comp, hδ0]
      rfl
  have w₂ : Q.hom ≫ (Functor.diag Chartᵒᵖ).map (ptAt 1).op = h₂ := by
    refine Prod.ext ?_ ?_
    · change γ.op ≫ (ptAt 1).op = h₂.1
      rw [← op_comp, hγ1]
      rfl
    · change δ.op ≫ (ptAt 1).op = h₂.2
      rw [← op_comp, hδ1]
      rfl
  exact Zigzag.of_inv_hom (StructuredArrow.homMk (f := Q) (f' := StructuredArrow.mk h₁) (ptAt 0).op w₁)
    (StructuredArrow.homMk (f := Q) (f' := StructuredArrow.mk h₂) (ptAt 1).op w₂)

/-- Every cospan maps to a cospan from the point. -/
theorem zigzag_to_point {c₁ c₂ : Chartᵒᵖ} (X : StructuredArrow (c₁, c₂) (Functor.diag Chartᵒᵖ)) :
    ∃ h : (c₁, c₂) ⟶ (Functor.diag Chartᵒᵖ).obj (op pt), Zigzag X (StructuredArrow.mk h) := by
  obtain ⟨w⟩ := nonempty_point X.right.unop
  exact ⟨X.hom ≫ (Functor.diag Chartᵒᵖ).map w.op, Zigzag.of_hom (StructuredArrow.homMk' X w.op)⟩

/-- **`Chartᵒᵖ` is sifted.** -/
theorem isSiftedOrEmpty : IsSiftedOrEmpty Chartᵒᵖ := by
  constructor
  rintro ⟨c₁, c₂⟩
  have : Nonempty (StructuredArrow (c₁, c₂) (Functor.diag Chartᵒᵖ)) := by
    obtain ⟨p⟩ := nonempty_point c₁.unop
    obtain ⟨q⟩ := nonempty_point c₂.unop
    exact ⟨StructuredArrow.mk (Y := op pt) ((p.op, q.op) : (c₁, c₂) ⟶ (op pt, op pt))⟩
  apply zigzag_isConnected
  intro X X'
  obtain ⟨h, hX⟩ := zigzag_to_point X
  obtain ⟨h', hX'⟩ := zigzag_to_point X'
  exact (hX.trans (zigzag_points h h')).trans hX'.symm

instance : IsSiftedOrEmpty Chartᵒᵖ := isSiftedOrEmpty

instance : IsSifted Chartᵒᵖ where

/-! ### The four functors -/

/-- `Δ`: constant sheaves. -/
def disc : Type ⥤ Sh :=
  ObjectProperty.lift _ (Functor.const Chartᵒᵖ) fun K =>
    (isSheaf_iff_isSheaf_of_type topology _).mpr (const_isSheaf K)

/-- The codiscrete presheaves, functorially. -/
def codiscFunctor : Type ⥤ (Chartᵒᵖ ⥤ Type) where
  obj K := codiscPresheaf K
  map φ := { app := fun _ => ↾fun g => φ ∘ g }

/-- `∇`: codiscrete sheaves. -/
def codisc : Type ⥤ Sh :=
  ObjectProperty.lift _ codiscFunctor fun K =>
    (isSheaf_iff_isSheaf_of_type topology _).mpr (codisc_isSheaf K)

/-- `Γ`: global sections, evaluation at the point. -/
def points : Sh ⥤ Type :=
  sheafToPresheaf topology Type ⋙ (evaluation Chartᵒᵖ Type).obj (op pt)

/-- `Π`: the colimit over `Chartᵒᵖ`. -/
def pieces : Sh ⥤ Type := sheafToPresheaf topology Type ⋙ colim

@[simp] theorem disc_obj_obj (K : Type) (U : Chartᵒᵖ) : (disc.obj K).obj.obj U = K := rfl

@[simp] theorem points_obj (F : Sh) : points.obj F = F.obj.obj (op pt) := rfl

@[simp] theorem pieces_obj (F : Sh) : pieces.obj F = colimit F.obj := rfl

/-! ### The adjunctions -/

/-- `Δ ⊣ Γ`. -/
def adjDiscPoints : disc ⊣ points where
  unit := { app := fun K => 𝟙 K }
  counit := {
    app := fun F => ObjectProperty.homMk {
      app := fun U => F.obj.map (toPt U.unop).op
      naturality := fun U U' g => by
        change 𝟙 _ ≫ F.obj.map (toPt U'.unop).op = F.obj.map (toPt U.unop).op ≫ F.obj.map g
        rw [Category.id_comp, ← F.obj.map_comp]
        congr 1
        change _ = (g.unop ≫ toPt U.unop).op
        rw [toPt_eq (g.unop ≫ toPt U.unop)] }
    naturality := fun F G α => by
      apply ObjectProperty.hom_ext
      ext U : 2
      change α.hom.app (op pt) ≫ G.obj.map (toPt U.unop).op =
        F.obj.map (toPt U.unop).op ≫ α.hom.app U
      exact (α.hom.naturality _).symm }
  left_triangle_components K := by
    apply ObjectProperty.hom_ext
    ext U : 2
    exact Category.id_comp _
  right_triangle_components F := by
    change 𝟙 _ ≫ F.obj.map (toPt pt).op = 𝟙 _
    rw [toPt_pt, op_id, F.obj.map_id, Category.id_comp]

/-- `Γ ⊣ ∇`. -/
def adjPointsCodisc : points ⊣ codisc where
  unit := {
    app := fun F => ObjectProperty.homMk {
      app := fun U => ↾fun s => fun p => F.obj.map p.op s
      naturality := fun U U' g => by
        ext s
        funext p'
        change F.obj.map p'.op (F.obj.map g s) = F.obj.map (p' ≫ g.unop).op s
        rw [← Functor.map_comp_apply]
        rfl }
    naturality := fun F G α => by
      apply ObjectProperty.hom_ext
      ext U s
      funext p
      change G.obj.map p.op (α.hom.app U s) = α.hom.app (op pt) (F.obj.map p.op s)
      exact (NatTrans.naturality_apply α.hom _ s).symm }
  counit := { app := fun K => ↾fun g => g (𝟙 pt) }
  left_triangle_components F := by
    ext s
    change F.obj.map (𝟙 pt).op s = s
    rw [op_id, F.obj.map_id]
    rfl
  right_triangle_components K := by
    apply ObjectProperty.hom_ext
    ext U g
    funext p
    change g (𝟙 pt ≫ p) = g p
    rw [Category.id_comp]

/-- The cocone of a constant functor with its own value. -/
def constCocone (K : Type) : Cocone ((Functor.const Chartᵒᵖ).obj K) where
  pt := K
  ι := { app := fun _ => 𝟙 K }

/-- `Π ⊣ Δ`. -/
def adjPiecesDisc : pieces ⊣ disc where
  unit := {
    app := fun F => ObjectProperty.homMk {
      app := fun U => colimit.ι F.obj U
      naturality := fun U U' g => by
        change F.obj.map g ≫ colimit.ι F.obj U' = colimit.ι F.obj U ≫ 𝟙 _
        rw [colimit.w, Category.comp_id] }
    naturality := fun F G α => by
      apply ObjectProperty.hom_ext
      ext U : 2
      change α.hom.app U ≫ colimit.ι G.obj U = colimit.ι F.obj U ≫ colim.map α.hom
      rw [colimit.ι_map] }
  counit := {
    app := fun K => colimit.desc _ (constCocone K)
    naturality := fun K K' φ => (colimConstAdj (J := Chartᵒᵖ) (C := Type)).counit.naturality φ }
  left_triangle_components F :=
    (colimConstAdj (J := Chartᵒᵖ) (C := Type)).left_triangle_components F.obj
  right_triangle_components K := by
    apply ObjectProperty.hom_ext
    exact (colimConstAdj (J := Chartᵒᵖ) (C := Type)).right_triangle_components K

/-- The adjoint quadruple `Π ⊣ Δ ⊣ Γ ⊣ ∇`. -/
def quadruple : Adjunction.Quadruple pieces disc points codisc :=
  ⟨adjPiecesDisc, adjDiscPoints, adjPointsCodisc⟩

/-! ### The pre-cohesive morphism -/

/-- `Δ` is fully faithful: maps of constant sheaves are determined at the point. -/
def discFullyFaithful : disc.FullyFaithful where
  preimage {K K'} α := α.hom.app (op pt)
  map_preimage {K K'} α := by
    apply ObjectProperty.hom_ext
    ext U : 2
    change α.hom.app (op pt) = α.hom.app U
    exact (α.hom.naturality (toPt U.unop).op).symm
  preimage_map _ := rfl

/-- `∇` is fully faithful. -/
def codiscFullyFaithful : codisc.FullyFaithful :=
  quadruple.rightTriple.fullyFaithfulEquiv discFullyFaithful

instance : PreservesFiniteLimits disc := by
  have := adjPiecesDisc.rightAdjoint_preservesLimits
  infer_instance

instance : PreservesFiniteProducts pieces := by
  unfold pieces
  infer_instance

/-- The canonical `θ : Γ ⟶ Π` is the colimit coprojection at the point. -/
theorem theta_app (X : Sh) :
    letI : disc.Full := discFullyFaithful.full
    letI : disc.Faithful := discFullyFaithful.faithful
    quadruple.leftTriple.rightToLeft.app X = colimit.ι X.obj (op pt) := by
  let _ : disc.Full := discFullyFaithful.full
  let _ : disc.Faithful := discFullyFaithful.faithful
  have h := quadruple.leftTriple.map_rightToLeft_app X
  have h' := congrArg (fun m => m.hom.app (op pt)) h
  change quadruple.leftTriple.rightToLeft.app X =
    X.obj.map (toPt pt).op ≫ colimit.ι X.obj (op pt) at h'
  rw [h', toPt_pt, op_id, X.obj.map_id, Category.id_comp]

/-- **Nullstellensatz**: `θ` is surjective. -/
theorem theta_surjective (X : Sh) :
    Function.Surjective (colimit.ι X.obj (op pt)) := by
  intro c
  obtain ⟨U, s, rfl⟩ := Types.jointly_surjective' c
  obtain ⟨p⟩ := nonempty_point U.unop
  refine ⟨X.obj.map p.op s, ?_⟩
  exact ConcreteCategory.congr_hom (colimit.w X.obj p.op) s

/-- **The pre-cohesive morphism** of the pointless-end model. -/
def precohesive : Cohesion.PrecohesiveMorphism Sh Type where
  pieces := pieces
  discrete := disc
  points := points
  codiscrete := codisc
  adjunctions := quadruple
  discreteFullyFaithful := discFullyFaithful
  codiscreteFullyFaithful := codiscFullyFaithful
  discretePreservesFiniteLimits := inferInstance
  piecesPreservesFiniteProducts := inferInstance
  nullstellensatz X := by
    let _ : disc.Full := discFullyFaithful.full
    let _ : disc.Faithful := discFullyFaithful.faithful
    rw [theta_app]
    exact (epi_iff_surjective _).mpr (theta_surjective X)

theorem precohesive_theta_app (X : Sh) :
    precohesive.theta.app X = colimit.ι X.obj (op pt) := by
  let _ : disc.Full := discFullyFaithful.full
  let _ : disc.Faithful := discFullyFaithful.faithful
  exact theta_app X

end Chart

end PointlessEnd
