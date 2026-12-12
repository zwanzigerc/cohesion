import RealContinuity.Coverage
import RealContinuity.Instances
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The pre-cohesive adjoints

On `E = Sh(Stage, topology; Type)`:

* `Δ K` is the constant presheaf `K`: a sheaf, since stages are connected and
  covering families are jointly surjective families of open maps;
* `Γ F = F(*)`;
* `Π F = colim_(Stageᵒᵖ) F`;
* `∇ K (U) = (points of U → K)`: a sheaf, since covering families are point-surjective.

The units and counits are explicit, so `Π ⊣ Δ ⊣ Γ ⊣ ∇` holds by the triangle
identities. `Δ` is fully faithful (evaluation at the point), hence so is `∇`.
`Δ` is a right adjoint, so it preserves all limits. Stages have binary products,
so `Stageᵒᵖ` is sifted and `Π` preserves finite products. The canonical
`θ : Γ ⟶ Π` is the colimit coprojection at the point, and it is surjective:
restricting a representative along a point of its (nonempty) stage.
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite

namespace RealContinuity

namespace Stage

/-- The sheaf topos of the countermodel. -/
abbrev Sh := Sheaf topology Type

/-! ### The point -/

/-- The unique map to the point. -/
def toPoint (U : Stage) : U ⟶ point := ofHom (ContinuousMap.const _ default)

theorem toPoint_eq {U : Stage} (f : U ⟶ point) : f = toPoint U :=
  hom_ext fun _ => Subsingleton.elim _ _

theorem toPoint_point : toPoint point = 𝟙 point := (toPoint_eq _).symm

theorem pointAt_default : pointAt (default : point.X) = 𝟙 point :=
  hom_ext fun _ => Subsingleton.elim _ _

theorem pointAt_comp {U V : Stage} (u : U.X) (f : U ⟶ V) : pointAt u ≫ f = pointAt (f u) :=
  hom_ext fun _ => rfl

/-- The point is terminal. -/
def isTerminalPoint : IsTerminal point :=
  IsTerminal.ofUniqueHom (fun U => toPoint U) (fun _ f => toPoint_eq f)

/-! ### Binary products of stages -/

/-- The first projection. -/
def fst (U V : Stage) : prod U V ⟶ U :=
  ofHom ((ContinuousMap.fst).comp (prodHomeo U V : C((prod U V).X, U.X × V.X)))

/-- The second projection. -/
def snd (U V : Stage) : prod U V ⟶ V :=
  ofHom ((ContinuousMap.snd).comp (prodHomeo U V : C((prod U V).X, U.X × V.X)))

/-- The pairing. -/
def lift {W U V : Stage} (f : W ⟶ U) (g : W ⟶ V) : W ⟶ prod U V :=
  ofHom (((prodHomeo U V).symm : C(U.X × V.X, (prod U V).X)).comp
    ((toCont f).prodMk (toCont g)))

@[simp] theorem fst_lift {W U V : Stage} (f : W ⟶ U) (g : W ⟶ V) : lift f g ≫ fst U V = f :=
  hom_ext fun _ => rfl

@[simp] theorem snd_lift {W U V : Stage} (f : W ⟶ U) (g : W ⟶ V) : lift f g ≫ snd U V = g :=
  hom_ext fun _ => rfl

theorem prod_hom_ext {W U V : Stage} {a b : W ⟶ prod U V} (h₁ : a ≫ fst U V = b ≫ fst U V)
    (h₂ : a ≫ snd U V = b ≫ snd U V) : a = b := by
  apply hom_ext
  intro w
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (congrArg (fun m : W ⟶ U => m w) h₁)
  · exact congrArg Subtype.val (congrArg (fun m : W ⟶ V => m w) h₂)

/-- The product stage is a categorical product. -/
def prodIsLimit (U V : Stage) : IsLimit (BinaryFan.mk (fst U V) (snd U V)) :=
  BinaryFan.IsLimit.mk _ (fun f g => lift f g) (fun f g => fst_lift f g)
    (fun f g => snd_lift f g) (fun f g _ h₁ h₂ => prod_hom_ext (h₁.trans (fst_lift f g).symm)
      (h₂.trans (snd_lift f g).symm))

instance (U V : Stage) : HasLimit (pair U V) := HasLimit.mk ⟨_, prodIsLimit U V⟩

instance : HasBinaryProducts Stage := hasBinaryProducts_of_hasLimit_pair Stage

instance : HasTerminal Stage := isTerminalPoint.hasTerminal

instance : HasFiniteProducts Stage := hasFiniteProducts_of_has_binary_and_terminal

instance : Nonempty Stageᵒᵖ := ⟨op point⟩

instance : IsSifted Stageᵒᵖ := IsSifted.isSifted_of_hasBinaryCoproducts_and_nonempty

/-! ### Constant and codiscrete presheaves are sheaves -/

/-- Arrows of a covering sieve whose images meet carry agreeing labels. -/
theorem const_isSheaf (K : Type) : Presieve.IsSheaf topology ((Functor.const Stageᵒᵖ).obj K) := by
  intro U S hS x hx
  have hS' : Covers S := hS
  have key : ∀ {V₁ V₂ : Stage} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) (h₁ : S f₁) (h₂ : S f₂)
      (v₁ : V₁.X) (v₂ : V₂.X), f₁ v₁ = f₂ v₂ → x f₁ h₁ = x f₂ h₂ := by
    intro V₁ V₂ f₁ f₂ h₁ h₂ v₁ v₂ he
    exact hx (pointAt v₁) (pointAt v₂) h₁ h₂ (hom_ext fun _ => he)
  choose V h hSh hH v hv using hS'
  let ℓ : U.X → K := fun u => x (h u) (hSh u)
  have hℓ : ∀ {V' : Stage} (f : V' ⟶ U) (hf : S f) (y : V'.X), ℓ (f y) = x f hf :=
    fun f hf y => key _ _ _ _ (v (f y)) y (hv (f y))
  have hloc : IsLocallyConstant ℓ := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro k
    have e : ℓ ⁻¹' {k} = ⋃ (u : U.X) (_ : ℓ u = k), range (h u) := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_range]
      constructor
      · intro hy; exact ⟨y, hy, v y, hv y⟩
      · rintro ⟨u, hu, z, rfl⟩
        rw [hℓ (h u) (hSh u) z]; exact hu
    rw [e]
    exact isOpen_iUnion fun u => isOpen_iUnion fun _ => (hH u).isOpenMap.isOpen_range
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U.X)
  refine ⟨ℓ u₀, fun V' f hf => ?_, fun t ht => ?_⟩
  · obtain ⟨y⟩ := (inferInstance : Nonempty V'.X)
    change ℓ u₀ = x f hf
    rw [← hℓ f hf y]
    exact hloc.apply_eq_of_preconnectedSpace _ _
  · have := ht (h u₀) (hSh u₀)
    exact this

/-- The codiscrete presheaf `U ↦ (U → K)`. -/
abbrev codiscPresheaf (K : Type) : Stageᵒᵖ ⥤ Type where
  obj U := U.unop.X → K
  map f := ↾fun g => g ∘ f.unop
  map_id _ := rfl
  map_comp _ _ := rfl

theorem codisc_isSheaf (K : Type) : Presieve.IsSheaf topology (codiscPresheaf K) := by
  intro U S hS x hx
  have hS' : Covers S := hS
  have key : ∀ {V₁ V₂ : Stage} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) (h₁ : S f₁) (h₂ : S f₂)
      (v₁ : V₁.X) (v₂ : V₂.X), f₁ v₁ = f₂ v₂ → x f₁ h₁ v₁ = x f₂ h₂ v₂ := by
    intro V₁ V₂ f₁ f₂ h₁ h₂ v₁ v₂ he
    have := hx (pointAt v₁) (pointAt v₂) h₁ h₂ (hom_ext fun _ => he)
    exact congrFun this default
  choose V h hSh hH v hv using hS'
  let t : U.X → K := fun u => x (h u) (hSh u) (v u)
  have ht : ∀ {V' : Stage} (f : V' ⟶ U) (hf : S f) (y : V'.X), t (f y) = x f hf y :=
    fun f hf y => key _ _ _ _ _ _ (hv (f y))
  refine ⟨t, fun V' f hf => funext fun y => ht f hf y, fun t' ht' => funext fun u => ?_⟩
  have h1 : (codiscPresheaf K).map (h u).op t' = x (h u) (hSh u) := ht' (h u) (hSh u)
  calc t' u = t' (h u (v u)) := congrArg t' (hv u).symm
    _ = t u := congrFun h1 (v u)

/-! ### The four functors -/

/-- `Δ`: constant sheaves. -/
def disc : Type ⥤ Sh :=
  ObjectProperty.lift _ (Functor.const Stageᵒᵖ) fun K =>
    (isSheaf_iff_isSheaf_of_type topology _).mpr (const_isSheaf K)

/-- The codiscrete presheaves, functorially. -/
def codiscFunctor : Type ⥤ (Stageᵒᵖ ⥤ Type) where
  obj K := codiscPresheaf K
  map φ := { app := fun _ => ↾fun g => φ ∘ g }

/-- `∇`: codiscrete sheaves. -/
def codisc : Type ⥤ Sh :=
  ObjectProperty.lift _ codiscFunctor fun K =>
    (isSheaf_iff_isSheaf_of_type topology _).mpr (codisc_isSheaf K)

/-- `Γ`: global sections, evaluation at the point. -/
def points : Sh ⥤ Type :=
  sheafToPresheaf topology Type ⋙ (evaluation Stageᵒᵖ Type).obj (op point)

/-- `Π`: the colimit over `Stageᵒᵖ`. -/
def pieces : Sh ⥤ Type := sheafToPresheaf topology Type ⋙ colim

@[simp] theorem disc_obj_obj (K : Type) (U : Stageᵒᵖ) : (disc.obj K).obj.obj U = K := rfl

@[simp] theorem points_obj (F : Sh) : points.obj F = F.obj.obj (op point) := rfl

@[simp] theorem pieces_obj (F : Sh) : pieces.obj F = colimit F.obj := rfl

/-! ### The adjunctions -/

/-- `Δ ⊣ Γ`. -/
def adjDiscPoints : disc ⊣ points where
  unit := { app := fun K => 𝟙 K }
  counit := {
    app := fun F => ObjectProperty.homMk {
      app := fun U => F.obj.map (toPoint U.unop).op
      naturality := fun U U' g => by
        change 𝟙 _ ≫ F.obj.map (toPoint U'.unop).op = F.obj.map (toPoint U.unop).op ≫ F.obj.map g
        rw [Category.id_comp, ← F.obj.map_comp]
        congr 1 }
    naturality := fun F G α => by
      apply ObjectProperty.hom_ext
      ext U : 2
      change α.hom.app (op point) ≫ G.obj.map (toPoint U.unop).op =
        F.obj.map (toPoint U.unop).op ≫ α.hom.app U
      exact (α.hom.naturality _).symm }
  left_triangle_components K := by
    apply ObjectProperty.hom_ext
    ext U : 2
    exact Category.id_comp _
  right_triangle_components F := by
    change 𝟙 _ ≫ F.obj.map (toPoint point).op = 𝟙 _
    rw [toPoint_point, op_id, F.obj.map_id, Category.id_comp]

/-- `Γ ⊣ ∇`. -/
def adjPointsCodisc : points ⊣ codisc where
  unit := {
    app := fun F => ObjectProperty.homMk {
      app := fun U => ↾fun s => fun x => F.obj.map (pointAt x).op s
      naturality := fun U U' g => by
        ext s
        funext x'
        change F.obj.map (pointAt x').op (F.obj.map g s) = F.obj.map (pointAt (g.unop x')).op s
        rw [← Functor.map_comp_apply]
        congr 2 }
    naturality := fun F G α => by
      apply ObjectProperty.hom_ext
      ext U s
      funext x
      change G.obj.map (pointAt x).op (α.hom.app U s) = α.hom.app (op point) (F.obj.map (pointAt x).op s)
      exact (NatTrans.naturality_apply α.hom _ s).symm }
  counit := { app := fun K => ↾fun g => g default }
  left_triangle_components F := by
    ext s
    change F.obj.map (pointAt default).op s = s
    rw [pointAt_default, op_id, F.obj.map_id]; rfl
  right_triangle_components K := by
    apply ObjectProperty.hom_ext
    ext U g
    rfl

/-- The cocone of a constant functor with its own value. -/
def constCocone (K : Type) : Cocone ((Functor.const Stageᵒᵖ).obj K) where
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
    naturality := fun K K' φ => (colimConstAdj (J := Stageᵒᵖ) (C := Type)).counit.naturality φ }
  left_triangle_components F :=
    (colimConstAdj (J := Stageᵒᵖ) (C := Type)).left_triangle_components F.obj
  right_triangle_components K := by
    apply ObjectProperty.hom_ext
    exact (colimConstAdj (J := Stageᵒᵖ) (C := Type)).right_triangle_components K

/-- The adjoint quadruple `Π ⊣ Δ ⊣ Γ ⊣ ∇`. -/
def quadruple : Adjunction.Quadruple pieces disc points codisc :=
  ⟨adjPiecesDisc, adjDiscPoints, adjPointsCodisc⟩

end Stage

end RealContinuity
