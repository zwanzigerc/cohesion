import RealContinuity.Precohesive
import RealContinuity.ConnectedPower
import RealContinuity.Separator

/-!
# The separating map to a constant sheaf, and the failure of Continuity

For a tower of stages `B n` with points `b n`, `t n` of unbounded depth, put
`F = ∏ₙ yB_n` (the actual product of sheaves). A section of `F` at a stage `U` is,
through the product projections, a family of continuous maps `U → B n`, that is a
continuous map `U → T = ∏ₙ B n` into the EXTERNAL product. Every stage has pairwise
finite height, so all points of `U` give the same class in the quotient SET
`D_* = T / FiniteHeight`. This is a natural transformation, hence a map of sheaves

  `F ⟶ Δ D_*`.

The global tuples `b`, `t` go to different classes (the separator), so under
`Π ⊣ Δ` the set `Π F` has two distinct elements. Each `Π (yB_n)` is a singleton
(a representable has a one-point colimit). The connected-power criterion then
refutes the canonical countable-power comparison at the wedge of the `(yB_n, b_n)`.
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite MonoidalCategory

namespace RealContinuity

namespace Stage

/-- The Yoneda embedding into sheaves (the topology is subcanonical). -/
abbrev ysh : Stage ⥤ Sh := topology.yoneda

/-- Sections of a representable sheaf are maps of stages. -/
def secHom {U V : Stage} (s : (ysh.obj V).obj.obj (op U)) : U ⟶ V := s

@[simp] theorem secHom_map {U U' V : Stage} (f : U' ⟶ U) (s : (ysh.obj V).obj.obj (op U)) :
    secHom ((ysh.obj V).obj.map f.op s) = f ≫ secHom s := rfl

theorem ysh_map_app {U V W : Stage} (g : V ⟶ W) (s : (ysh.obj V).obj.obj (op U)) :
    secHom ((ysh.map g).hom.app (op U) s) = secHom s ≫ g := rfl

/-- **`Π` of a representable is a singleton.** -/
theorem pieces_ysh_subsingleton (U : Stage) : Subsingleton (pieces.obj (ysh.obj U)) := by
  constructor
  have h : ∀ c : pieces.obj (ysh.obj U), c = colimit.ι (ysh.obj U).obj (op U) (𝟙 U) := by
    intro c
    obtain ⟨V, f, rfl⟩ := Types.jointly_surjective' c
    have := ConcreteCategory.congr_hom (colimit.w (ysh.obj U).obj (secHom f).op) (𝟙 U)
    exact this
  intro a b
  rw [h a, h b]

/-- The representable at the point is terminal. -/
def isTerminalYshPoint : IsTerminal (ysh.obj point) :=
  IsTerminal.ofUniqueHom
    (fun G => ObjectProperty.homMk {
      app := fun U => ↾fun _ => toPoint U.unop
      naturality := fun U V f => by
        ext s
        exact (toPoint_eq _).symm })
    (fun G m => by
      apply ObjectProperty.hom_ext
      ext U s
      exact toPoint_eq _)

/-- The chosen terminal sheaf is the representable at the point. -/
def terminalIso : 𝟙_ Sh ≅ ysh.obj point :=
  CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso isTerminalYshPoint

section Tower

variable (B : ℕ → Stage)

/-- The tower as topological spaces. -/
abbrev towerTop : ℕ → TopCat := fun n => TopCat.of (B n).X

/-- The quotient set `D_*` of the external product by finite height. -/
abbrev DStar : Type := FHQuot (towerProduct (towerTop B))

/-- `F = ∏ₙ yB_n`. -/
abbrev towerSheaf : Sh := ∏ᶜ fun n => ysh.obj (B n)

/-- The `n`-th component of a section of `F`. -/
def comp {U : Stage} (s : (towerSheaf B).obj.obj (op U)) (n : ℕ) : U ⟶ B n :=
  secHom ((Pi.π (fun n => ysh.obj (B n)) n).hom.app (op U) s)

theorem comp_map {U U' : Stage} (f : U' ⟶ U) (s : (towerSheaf B).obj.obj (op U)) (n : ℕ) :
    comp B ((towerSheaf B).obj.map f.op s) n = f ≫ comp B s n := by
  unfold comp
  rw [NatTrans.naturality_apply]
  rfl

/-- The tuple map `U → ∏ₙ B n` of a section of `F`. -/
def tupleMap {U : Stage} (s : (towerSheaf B).obj.obj (op U)) :
    C(TopCat.of U.X, towerProduct (towerTop B)) :=
  ⟨fun u n => comp B s n u, continuous_pi fun n => hom_continuous (comp B s n)⟩

theorem tupleMap_map {U U' : Stage} (f : U' ⟶ U) (s : (towerSheaf B).obj.obj (op U)) :
    tupleMap B ((towerSheaf B).obj.map f.op s) =
      (tupleMap B s).comp (toCont f : C(TopCat.of U'.X, TopCat.of U.X)) := by
  refine ContinuousMap.ext fun u => funext fun n => ?_
  change comp B ((towerSheaf B).obj.map f.op s) n u = comp B s n (f u)
  rw [comp_map]
  rfl

/-- The class of a section: the finite-height class of its tuple at any point. -/
def classOf {U : Stage} (s : (towerSheaf B).obj.obj (op U)) : DStar B :=
  sectionClass (U := TopCat.of U.X) (Classical.arbitrary U.X) (tupleMap B s)

theorem classOf_eq {U : Stage} (s : (towerSheaf B).obj.obj (op U)) (u : U.X) :
    classOf B s = fhClass (X := towerProduct (towerTop B)) (tupleMap B s u) :=
  sectionClass_eq U.pairwise _ u _

theorem classOf_map {U U' : Stage} (f : U' ⟶ U) (s : (towerSheaf B).obj.obj (op U)) :
    classOf B ((towerSheaf B).obj.map f.op s) = classOf B s := by
  obtain ⟨u'⟩ := (inferInstance : Nonempty U'.X)
  rw [classOf_eq B _ u', classOf_eq B s (f u'), tupleMap_map]
  rfl

/-- **The separating map `∏ₙ yB_n ⟶ Δ D_*`.** -/
def classMap : towerSheaf B ⟶ disc.obj (DStar B) :=
  ObjectProperty.homMk {
    app := fun U => ↾fun s => classOf B s
    naturality := fun U V f => by
      ext s
      exact classOf_map B f.unop s }

/-- The global tuple of points `b`, as a section of `F` at the point. -/
def tupleElt (b : ∀ n, (B n).X) : (towerSheaf B).obj.obj (op point) :=
  (Pi.lift fun n => ysh.map (pointAt (b n))).hom.app (op point) (𝟙 point)

theorem comp_tupleElt (b : ∀ n, (B n).X) (n : ℕ) : comp B (tupleElt B b) n = pointAt (b n) := by
  unfold comp tupleElt
  rw [← types_comp_apply ((Pi.lift fun n => ysh.map (pointAt (b n))).hom.app (op point))
    ((Pi.π (fun n => ysh.obj (B n)) n).hom.app (op point)), ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, Limits.Pi.lift_comp_π]
  rfl

theorem classOf_tupleElt (b : ∀ n, (B n).X) :
    classOf B (tupleElt B b) = fhClass (X := towerProduct (towerTop B)) b := by
  rw [classOf_eq B _ default]
  congr 1
  funext n
  change comp B (tupleElt B b) n default = b n
  rw [comp_tupleElt]
  rfl

/-- The element of `Π F` represented by a global tuple. -/
def piecesElt (b : ∀ n, (B n).X) : pieces.obj (towerSheaf B) :=
  colimit.ι (towerSheaf B).obj (op point) (tupleElt B b)

/-- The map `Π F → D_*` adjoint to the separating map. -/
def piecesClass : pieces.obj (towerSheaf B) ⟶ DStar B :=
  pieces.map (classMap B) ≫ adjPiecesDisc.counit.app (DStar B)

theorem ι_piecesClass :
    colimit.ι (towerSheaf B).obj (op point) ≫ piecesClass B = (classMap B).hom.app (op point) := by
  unfold piecesClass
  change colimit.ι _ _ ≫ colim.map (classMap B).hom ≫ colimit.desc _ (constCocone (DStar B)) = _
  erw [colimit.ι_map_assoc, colimit.ι_desc]
  exact Category.comp_id _

theorem piecesClass_piecesElt (b : ∀ n, (B n).X) :
    piecesClass B (piecesElt B b) = fhClass (X := towerProduct (towerTop B)) b := by
  rw [← classOf_tupleElt]
  exact ConcreteCategory.congr_hom (ι_piecesClass B) (tupleElt B b)

/-- **Two distinct elements of `Π (∏ₙ yB_n)`.** -/
theorem piecesElt_ne (b t : ∀ n, (B n).X) (hud : UnboundedDepth (towerTop B) b t) :
    piecesElt B b ≠ piecesElt B t := by
  intro h
  apply fhClass_ne_of_unboundedDepth (towerTop B) b t hud
  rw [← piecesClass_piecesElt, ← piecesClass_piecesElt, h]

/-- The base points of the wedge. -/
def wedgePts (b : ∀ n, (B n).X) (n : ℕ) : 𝟙_ Sh ⟶ ysh.obj (B n) :=
  terminalIso.hom ≫ ysh.map (pointAt (b n))

/-- **Failure of monic Continuity for a tower of unbounded depth**: the canonical
countable-power comparison of the pre-cohesive morphism is not monic at the wedge
`A` of the pointed representables `(yB_n, b_n)`. -/
theorem not_mono_of_tower (b t : ∀ n, (B n).X) (hud : UnboundedDepth (towerTop B) b t) :
    ¬ Mono (precohesive.continuityComparison
      (wedge (fun n => ysh.obj (B n)) (wedgePts B b)) ℕ) :=
  not_mono_continuityComparison_wedge (fun n => ysh.obj (B n)) (wedgePts B b) precohesive
    (fun n => pieces_ysh_subsingleton (B n)) (piecesElt_ne B b t hud)

end Tower

end Stage

end RealContinuity
