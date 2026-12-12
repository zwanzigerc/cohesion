import RealContinuity.StageTriv

/-!
# Every stage is trivial for ℝ-invariant sheaves: the induction

The designated maps admit bases of domains over which kernel pairs are homotopic:

* for `q`-type maps (`q_T` and the bounded restrictions), the order-convex open
  sets. Two maps into such a set with the same `q`-values are joined, after a
  covering by the designated pullback of `r_L`, by clamped paths;
* for `r`-type maps (`r_T` and the chart-ball restrictions), the uniform chart balls
  and the tail path spaces. Two maps with the same endpoints are joined globally by
  the min/max relative homotopy, which preserves these sets.

The primitive spaces `L`, `K` and `P` are themselves designated pullbacks:
`L ≅ S ×_S L` along `q_L`, `K ≅ L ×_S L` along `q_L`, and `P ≅ K ×_K P` along `r_L`.
So only `*`, `ℝ` and `S` need a direct argument: there every point has small
contractible neighbourhoods. Induction on the generation of stages then shows
that every stage is locally trivial, hence trivial.
-/

noncomputable section

open Set Topology Filter CategoryTheory Limits Opposite unitInterval

namespace RealContinuity

namespace Stage

/-! ### Clamped paths -/

/-- `u` clamped between `a` and `b`. -/
def clampBetween (u a b : L) : L := max (min u (max a b)) (min a b)

theorem clampBetween_left (a b : L) : clampBetween a a b = a := by
  unfold clampBetween
  rw [min_eq_left (le_max_left a b), max_eq_left (min_le_left a b)]

theorem clampBetween_right (a b : L) : clampBetween b a b = b := by
  unfold clampBetween
  rw [min_eq_left (le_max_right a b), max_eq_left (min_le_right a b)]

theorem min_le_clampBetween (u a b : L) : min a b ≤ clampBetween u a b := le_max_right _ _

theorem clampBetween_le_max (u a b : L) : clampBetween u a b ≤ max a b :=
  max_le (min_le_right _ _) min_le_max

/-- **Clamped paths.** Two maps into `L` with the same `q`-values are joined, locally
on the source, by a homotopy staying between them. The local paths come from the
designated pullback of `r_L`. -/
theorem locAt_clamp {Z : Stage} (x y : C(Z.X, L)) (hxy : ∀ z, x z = ⊤ ↔ y z = ⊤) :
    LocAt Z fun Y k => ∃ H : C(Y.X × ℝ, L), (∀ w, H (w, 0) = x (k w)) ∧
      (∀ w, H (w, 1) = y (k w)) ∧
      ∀ w t, min (x (k w)) (y (k w)) ≤ H (w, t) ∧ H (w, t) ≤ max (x (k w)) (y (k w)) := by
  let κ : C(Z.X, (GIdx.r none).Base) :=
    ⟨fun z => ⟨⟨(x z, y z), hxy z⟩, mem_univ _, mem_univ _⟩, by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact x.continuous.prodMk y.continuous⟩
  let φ := pbHomeo Z (.r none) κ
  have hsurj : Function.Surjective (pbProj Z (.r none) κ) := by
    intro z
    obtain ⟨γ, hγ⟩ := (GIdx.r none).goodMap.surj (κ z)
    refine ⟨φ.symm ⟨(z, γ), hγ.symm⟩, ?_⟩
    rw [pbProj_apply]
    change (φ (φ.symm _)).1.1 = z
    rw [φ.apply_symm_apply]
  refine locAt_of_generate (generate_mem_of_isH (isH_pbProj _ _ _) hsurj) fun Y k' => ?_
  let δ : Y.X → C(I, L) := fun w => ((φ (k' w)).1.2 : PT (tailOf none))
  have hδc : Continuous δ :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (φ.continuous.comp (hom_continuous k'))))
  have hend : ∀ w, δ w 0 = x (pbProj _ _ _ (k' w)) ∧ δ w 1 = y (pbProj _ _ _ (k' w)) := by
    intro w
    have h := congrArg (fun p : (GIdx.r none).Base => ((p : Kset) : L × L)) (φ (k' w)).2
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  let a : Y.X → L := fun w => x (pbProj _ _ _ (k' w))
  let b : Y.X → L := fun w => y (pbProj _ _ _ (k' w))
  have hac : Continuous a :=
    x.continuous.comp ((hom_continuous (pbProj Z (.r none) κ)).comp (hom_continuous k'))
  have hbc : Continuous b :=
    y.continuous.comp ((hom_continuous (pbProj Z (.r none) κ)).comp (hom_continuous k'))
  refine ⟨⟨fun p => clampBetween (δ p.1 (OrderHomotopy.clampR p.2)) (a p.1) (b p.1), ?_⟩,
    fun w => ?_, fun w => ?_, fun w t => ⟨?_, ?_⟩⟩
  · have h1 : Continuous fun p : Y.X × ℝ => δ p.1 (OrderHomotopy.clampR p.2) :=
      (hδc.comp continuous_fst).eval (OrderHomotopy.clampR.continuous.comp continuous_snd)
    have h2 : Continuous fun p : Y.X × ℝ => a p.1 := hac.comp continuous_fst
    have h3 : Continuous fun p : Y.X × ℝ => b p.1 := hbc.comp continuous_fst
    exact (h1.min (h2.max h3)).max (h2.min h3)
  · change clampBetween (δ w (OrderHomotopy.clampR 0)) (a w) (b w) = a w
    rw [OrderHomotopy.clampR_of_nonpos le_rfl, (hend w).1]
    exact clampBetween_left _ _
  · change clampBetween (δ w (OrderHomotopy.clampR 1)) (a w) (b w) = b w
    rw [OrderHomotopy.clampR_of_one_le le_rfl, (hend w).2]
    exact clampBetween_right _ _
  · exact min_le_clampBetween _ _ _
  · exact clampBetween_le_max _ _ _

theorem OrdConnected.mem_of_between {S : Set L} (hS : S.OrdConnected) {a b u : L} (ha : a ∈ S)
    (hb : b ∈ S) (h1 : min a b ≤ u) (h2 : u ≤ max a b) : u ∈ S := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2; exact hS.out ha hb ⟨h1, h2⟩
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2; exact hS.out hb ha ⟨h1, h2⟩

/-! ### Kernel homotopies for `q`-type maps -/

/-- Kernel pairs of a map on a set of points of `L` that only sees whether a point is
finite are homotopic over it inside any order-convex subset. -/
theorem kerHom_q {T : Set L} {B : Type} [TopologicalSpace B] (m : C(↥T, B))
    (hm : ∀ x y : ↥T, m x = m y ↔ ((x : L) = ⊤ ↔ (y : L) = ⊤)) {S : Set L}
    (hS : S.OrdConnected) (hST : S ⊆ T) {Z : Stage}
    (v v' : C(Z.X, ↥(Subtype.val ⁻¹' S : Set ↥T))) (hvv : ∀ z, m (v z) = m (v' z)) :
    LocAt Z fun Y k => ∃ H : C(Y.X × ℝ, ↥(Subtype.val ⁻¹' S : Set ↥T)),
      (∀ w, H (w, 0) = v (k w)) ∧ (∀ w, H (w, 1) = v' (k w)) ∧
      ∀ w t, m (H (w, t)) = m (v (k w)) := by
  let x : C(Z.X, L) := ⟨fun z => ((v z : ↥T) : L), by fun_prop⟩
  let y : C(Z.X, L) := ⟨fun z => ((v' z : ↥T) : L), by fun_prop⟩
  have hxy : ∀ z, x z = ⊤ ↔ y z = ⊤ := fun z => (hm _ _).mp (hvv z)
  obtain ⟨R, hR, hH⟩ := locAt_clamp x y hxy
  refine ⟨R, hR, fun Y k hk => ?_⟩
  obtain ⟨H, h0, h1, hb⟩ := hH k hk
  have hmemS : ∀ p : Y.X × ℝ, H p ∈ S := fun p =>
    OrdConnected.mem_of_between hS (v (k p.1)).2 (v' (k p.1)).2 (hb p.1 p.2).1 (hb p.1 p.2).2
  refine ⟨⟨fun p => ⟨⟨H p, hST (hmemS p)⟩, hmemS p⟩, ?_⟩, fun w => ?_, fun w => ?_,
    fun w t => ?_⟩
  · exact (H.continuous.subtype_mk _).subtype_mk _
  · exact Subtype.ext (Subtype.ext (h0 w))
  · exact Subtype.ext (Subtype.ext (h1 w))
  · refine (hm _ _).mpr ⟨fun hH => ?_, fun hx => ?_⟩
    · have hmax : max (x (k w)) (y (k w)) = ⊤ := top_le_iff.mp (hH ▸ (hb w t).2)
      rcases max_choice (x (k w)) (y (k w)) with h | h
      · rw [h] at hmax; exact hmax
      · rw [h] at hmax; exact (hxy (k w)).mpr hmax
    · have hmin : min (x (k w)) (y (k w)) = ⊤ := by
        rw [show x (k w) = ⊤ from hx, (hxy (k w)).mp hx, min_self]
      exact top_le_iff.mp (hmin ▸ (hb w t).1)

/-- Order-convex open neighbourhoods inside a given neighbourhood, in an open subset of `L`. -/
theorem exists_ordConnected_sub {T : Set L} (hTo : IsOpen T) (d : ↥T) {E : Set ↥T}
    (hE : E ∈ 𝓝 d) :
    ∃ S : Set L, IsOpen S ∧ S.OrdConnected ∧ (d : L) ∈ S ∧ S ⊆ Subtype.val '' E := by
  have hE' : Subtype.val '' E ∈ 𝓝 (d : L) := by
    rw [← hTo.isOpenEmbedding_subtypeVal.map_nhds_eq d]; exact image_mem_map hE
  obtain ⟨S, hSo, hdS, hSE, hSc⟩ := exists_ordConnected_open hE'
  exact ⟨S, hSo, hSc, hdS, hSE⟩

/-! ### Kernel homotopies for `r`-type maps -/

/-- Sets of paths preserved by the min/max relative homotopy of pairs with common endpoints. -/
def RelClosed (S : Set C(I, L)) : Prop :=
  ∀ q : OrderHomotopy.SameStart (T := L), q.1.1 1 = q.1.2 1 → q.1.1 ∈ S → q.1.2 ∈ S →
    ∀ u, OrderHomotopy.relHomotopy (q, u) ∈ S

theorem relClosed_PT {T : Set L} (hT : T.OrdConnected) : RelClosed (PT T) :=
  fun q _ h₀ h₁ u τ => OrderHomotopy.relHomotopy_mem_of_ordConnected hT q u τ (h₀ τ) (h₁ τ)

theorem relClosed_V (b : W) (p : C(I, L)) {ε : ℝ} (hε : 0 < ε) :
    RelClosed ((Chart.chart b).V p ε) :=
  fun q _ h₀ h₁ u => BottomChart.relHomotopy_mem_V (Chart.chart_mono b) hε q h₀ h₁ u

/-- Kernel pairs of an endpoint-type map are homotopic over it, globally, inside any
set of paths preserved by the relative homotopy. -/
theorem kerHom_r {T : Set C(I, L)} {B : Type} [TopologicalSpace B] (m : C(↥T, B))
    (hm : ∀ x y : ↥T, m x = m y ↔
      ((x : C(I, L)) 0 = (y : C(I, L)) 0 ∧ (x : C(I, L)) 1 = (y : C(I, L)) 1))
    (hT : RelClosed T) {S : Set C(I, L)} (hS : RelClosed S) {Z : Stage}
    (v v' : C(Z.X, ↥(Subtype.val ⁻¹' S : Set ↥T))) (hvv : ∀ z, m (v z) = m (v' z)) :
    LocAt Z fun Y k => ∃ H : C(Y.X × ℝ, ↥(Subtype.val ⁻¹' S : Set ↥T)),
      (∀ w, H (w, 0) = v (k w)) ∧ (∀ w, H (w, 1) = v' (k w)) ∧
      ∀ w t, m (H (w, t)) = m (v (k w)) := by
  refine ⟨⊤, topology.top_mem Z, fun Y k _ => ?_⟩
  have hend : ∀ z, ((v z : ↥T) : C(I, L)) 0 = ((v' z : ↥T) : C(I, L)) 0 ∧
      ((v z : ↥T) : C(I, L)) 1 = ((v' z : ↥T) : C(I, L)) 1 := fun z => (hm _ _).mp (hvv z)
  let q : Y.X → OrderHomotopy.SameStart (T := L) := fun w =>
    ⟨(((v (k w) : ↥T) : C(I, L)), ((v' (k w) : ↥T) : C(I, L))), (hend (k w)).1⟩
  have hq : Continuous q := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp (continuous_subtype_val.comp
      (v.continuous.comp (hom_continuous k))))).prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (v'.continuous.comp (hom_continuous k))))
  let H₀ : Y.X × ℝ → C(I, L) := fun p => OrderHomotopy.relRHomotopy (q p.1, p.2)
  have hH₀ : Continuous H₀ :=
    OrderHomotopy.relRHomotopy.continuous.comp ((hq.comp continuous_fst).prodMk continuous_snd)
  have hmem : ∀ p, H₀ p ∈ T ∧ H₀ p ∈ S := fun p =>
    ⟨hT (q p.1) (hend (k p.1)).2 (v (k p.1)).1.2 (v' (k p.1)).1.2 _,
      hS (q p.1) (hend (k p.1)).2 (v (k p.1)).2 (v' (k p.1)).2 _⟩
  refine ⟨⟨fun p => ⟨⟨H₀ p, (hmem p).1⟩, (hmem p).2⟩, (hH₀.subtype_mk _).subtype_mk _⟩,
    fun w => ?_, fun w => ?_, fun w t => ?_⟩
  · exact Subtype.ext (Subtype.ext (OrderHomotopy.relRHomotopy_zero (q w)))
  · exact Subtype.ext (Subtype.ext (OrderHomotopy.relRHomotopy_one (q w)))
  · refine (hm _ _).mpr ?_
    have := BottomChart.endpointMap_relHomotopy (q w) (hend (k w)).2 (OrderHomotopy.clampR t)
    simp only [endpointMap_apply, Prod.mk.injEq] at this
    exact this

/-! ### Bases of the designated maps -/

theorem GIdx.kerHom_basis : ∀ (g : GIdx) (d : g.dom) (E : Set g.dom), E ∈ 𝓝 d →
    ∃ V : Set g.dom, IsOpen V ∧ d ∈ V ∧ V ⊆ E ∧ KerHom g V
  | .q o, d, E, hE => by
    obtain ⟨S, hSo, hSc, hdS, hSE⟩ := exists_ordConnected_sub (isOpen_tailOf o) d hE
    have hST : S ⊆ tailOf o := fun s hs => by obtain ⟨e, -, rfl⟩ := hSE hs; exact e.2
    refine ⟨Subtype.val ⁻¹' S, hSo.preimage continuous_subtype_val, hdS, fun v hv => ?_,
      fun Z v v' h => kerHom_q (qT o) (fun x y => ?_) hSc hST v v' h⟩
    · obtain ⟨e, he, hev⟩ := hSE hv
      rwa [Subtype.val_injective hev] at he
    · change ((x : L) ≠ ⊤) = ((y : L) ≠ ⊤) ↔ _
      constructor
      · intro h; exact not_iff_not.mp (Iff.of_eq h)
      · intro h; exact propext (not_congr h)
  | .qBox B, d, E, hE => by
    obtain ⟨S, hSo, hSc, hdS, hSE⟩ := exists_ordConnected_sub B.isOpen d hE
    have hST : S ⊆ B.J := fun s hs => by obtain ⟨e, -, rfl⟩ := hSE hs; exact e.2
    refine ⟨Subtype.val ⁻¹' S, hSo.preimage continuous_subtype_val, hdS, fun v hv => ?_,
      fun Z v v' h => kerHom_q B.map (fun x y => ?_) hSc hST v v' h⟩
    · obtain ⟨e, he, hev⟩ := hSE hv
      rwa [Subtype.val_injective hev] at he
    · exact ⟨fun _ => ⟨fun h => absurd h (B.isFin x.2), fun h => absurd h (B.isFin y.2)⟩,
        fun _ => Subsingleton.elim _ _⟩
  | .r o, d, E, hE => by
    have hTo : IsOpen (PT (tailOf o)) := isOpen_PT (isOpen_tailOf o)
    have hE' : Subtype.val '' E ∈ 𝓝 (d : C(I, L)) := by
      rw [← hTo.isOpenEmbedding_subtypeVal.map_nhds_eq d]; exact image_mem_map hE
    have hT : RelClosed (PT (tailOf o)) := by
      cases o with
      | none => exact relClosed_PT ordConnected_univ
      | some a => exact relClosed_PT ordConnected_Ioi
    have hm : ∀ x y : ↥(PT (tailOf o)), rT o x = rT o y ↔
        ((x : C(I, L)) 0 = (y : C(I, L)) 0 ∧ (x : C(I, L)) 1 = (y : C(I, L)) 1) := by
      intro x y
      constructor
      · intro h
        have h' := congrArg (fun p : KT (tailOf o) => ((p : Kset) : L × L)) h
        exact Prod.mk.inj h'
      · intro h
        exact Subtype.ext (Subtype.ext (Prod.ext h.1 h.2))
    -- a basic set of paths inside `E` around `d`
    have key : ∃ S : Set C(I, L), IsOpen S ∧ (d : C(I, L)) ∈ S ∧ S ⊆ Subtype.val '' E ∧
        RelClosed S := by
      rcases path_const_top_or_bounded (d : C(I, L)) with htop | ⟨b, hb⟩
      · have hd : (d : C(I, L)) = constTop := ContinuousMap.ext htop
        rw [hd] at hE'
        obtain ⟨a, ha, haE⟩ := exists_tail_subset hE'
        exact ⟨PT (Ioi a), isOpen_PT isOpen_Ioi, fun t => by rw [htop t]; exact ha, haE,
          relClosed_PT ordConnected_Ioi⟩
      · obtain ⟨ε, hadm, hεE⟩ := exists_chartBall_subset hb hE'
        refine ⟨_, (Chart.chart b).isOpen_V _ ε, ?_, hεE, relClosed_V b _ hadm.pos⟩
        change dist _ _ < ε
        rw [dist_self]; exact hadm.pos
    obtain ⟨S, hSo, hdS, hSE, hS⟩ := key
    refine ⟨Subtype.val ⁻¹' S, hSo.preimage continuous_subtype_val, hdS, fun v hv => ?_,
      fun Z v v' h => kerHom_r (rT o) hm hT hS v v' h⟩
    obtain ⟨e, he, hev⟩ := hSE hv
    rwa [Subtype.val_injective hev] at he
  | .rBall B, d, E, hE => by
    have hTo : IsOpen B.V := B.c.isOpen_V _ _
    have hE' : Subtype.val '' E ∈ 𝓝 (d : C(I, L)) := by
      rw [← hTo.isOpenEmbedding_subtypeVal.map_nhds_eq d]; exact image_mem_map hE
    have hm : ∀ x y : ↥B.V, B.map x = B.map y ↔
        ((x : C(I, L)) 0 = (y : C(I, L)) 0 ∧ (x : C(I, L)) 1 = (y : C(I, L)) 1) := by
      intro x y
      constructor
      · intro h
        have h' := congrArg (fun p : B.Img => ((p : Kset) : L × L)) h
        exact Prod.mk.inj h'
      · intro h
        exact Subtype.ext (Subtype.ext (Prod.ext h.1 h.2))
    obtain ⟨ε', hadm, hεE⟩ := exists_chartBall_subset (B.lt_ordPt_of_mem d.2) hE'
    have hdS : (d : C(I, L)) ∈ (Chart.chart B.b).V d ε' := by
      change dist _ _ < ε'
      rw [dist_self]; exact hadm.pos
    refine ⟨Subtype.val ⁻¹' (Chart.chart B.b).V d ε',
      ((Chart.chart B.b).isOpen_V _ ε').preimage continuous_subtype_val, hdS, fun v hv => ?_,
      fun Z v v' h => kerHom_r B.map hm (relClosed_V B.b B.p B.adm.pos)
        (relClosed_V B.b _ hadm.pos) v v' h⟩
    obtain ⟨e, he, hev⟩ := hεE hv
    rwa [Subtype.val_injective hev] at he

theorem locTriv_pb' (A : Stage) (hA : LocTriv A) (g : GIdx) (f : C(A.X, g.Base)) :
    LocTriv (pb A g f) :=
  locTriv_pb A hA g (GIdx.kerHom_basis g) f

/-! ### The primitive spaces `*`, `ℝ` and `S` -/

theorem locTriv_point : LocTriv (prim .point) := by
  intro x N hN
  have hss : ∀ y z : (prim .point).X, y = z := fun y z =>
    Subtype.ext (Subsingleton.elim (α := PUnit) _ _)
  obtain ⟨hc, hT⟩ := exists_triv_of_contraction (X := prim .point) isOpen_univ ⟨x, trivial⟩
    ⟨fun _ => ⟨x, trivial⟩, continuous_const⟩ (fun _ => rfl) (fun o => Subtype.ext (hss _ _))
  exact ⟨univ, isOpen_univ, hc, trivial, fun y _ => hss x y ▸ mem_of_mem_nhds hN, hT⟩

/-- A primitive stage is its primitive space. -/
def primHomeo (p : Prim) : (prim p).X ≃ₜ p.space := Homeomorph.Set.univ p.space

/-- A point of a primitive space as a point of its stage. -/
def primMk {p : Prim} (y : p.space) : (prim p).X := (primHomeo p).symm y

theorem locTriv_real : LocTriv (prim .real) := by
  intro x N hN
  let e := primHomeo .real
  have hN' : e '' N ∈ 𝓝 (e x) := by
    rw [← e.isOpenEmbedding.map_nhds_eq x]; exact image_mem_map hN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN'
  let O : Set (prim .real).X := e ⁻¹' Metric.ball (e x) r
  have hO : IsOpen O := Metric.isOpen_ball.preimage e.continuous
  have hxO : x ∈ O := Metric.mem_ball_self hr
  have hmem : ∀ (o : O) (t : ℝ), e x + (OrderHomotopy.clampR t : ℝ) *
      (e (o : (prim .real).X) - e x) ∈ Metric.ball (e x) r := by
    intro o t
    have ho : dist (e (o : (prim .real).X)) (e x) < r := o.2
    have hc0 : 0 ≤ (OrderHomotopy.clampR t : ℝ) := (OrderHomotopy.clampR t).2.1
    have hc1 : (OrderHomotopy.clampR t : ℝ) ≤ 1 := (OrderHomotopy.clampR t).2.2
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hc0]
    rw [Real.dist_eq] at ho
    calc (OrderHomotopy.clampR t : ℝ) * |e (o : (prim .real).X) - e x| ≤
        1 * |e (o : (prim .real).X) - e x| := by gcongr
      _ < r := by rw [one_mul]; exact ho
  let H : C(O × ℝ, O) := ⟨fun p => ⟨e.symm (e x + (OrderHomotopy.clampR p.2 : ℝ) *
      (e (p.1 : (prim .real).X) - e x)), by
        change e (e.symm _) ∈ Metric.ball (e x) r
        rw [e.apply_symm_apply]; exact hmem p.1 p.2⟩, by
    apply Continuous.subtype_mk
    apply e.symm.continuous.comp
    have h1 : Continuous fun p : O × ℝ => ((OrderHomotopy.clampR p.2 : I) : ℝ) :=
      continuous_subtype_val.comp (OrderHomotopy.clampR.continuous.comp continuous_snd)
    have h2 : Continuous fun p : O × ℝ => e (p.1 : (prim .real).X) :=
      e.continuous.comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_const.add (h1.mul (h2.sub continuous_const))⟩
  obtain ⟨hc, hT⟩ := exists_triv_of_contraction hO ⟨x, hxO⟩ H
    (fun o => Subtype.ext (by
      change e.symm (e x + (OrderHomotopy.clampR 0 : ℝ) * _) = x
      rw [OrderHomotopy.clampR_of_nonpos le_rfl]; simp))
    (fun o => Subtype.ext (by
      change e.symm (e x + (OrderHomotopy.clampR 1 : ℝ) * _) = _
      rw [OrderHomotopy.clampR_of_one_le le_rfl]; simp))
  refine ⟨O, hO, hc, hxO, fun y hy => ?_, hT⟩
  obtain ⟨z, hz, hzy⟩ := hball hy
  rwa [e.injective hzy] at hz

theorem locTriv_sierp : LocTriv (prim .sierp) := by
  intro x N hN
  let e := primHomeo .sierp
  rcases Classical.em (e x) with hx | hx
  · -- the open point
    let O : Set (prim .sierp).X := e ⁻¹' {True}
    have hO : IsOpen O := isOpen_singleton_true.preimage e.continuous
    have hxO : x ∈ O := eq_true hx
    have hsub : ∀ y ∈ O, y = x := fun y hy => by
      apply e.injective
      change e y = True at hy
      rw [hy]; exact (eq_true hx).symm
    obtain ⟨hc, hT⟩ := exists_triv_of_contraction hO ⟨x, hxO⟩
      ⟨fun _ => ⟨x, hxO⟩, continuous_const⟩ (fun _ => rfl)
      (fun o => Subtype.ext (hsub o o.2).symm)
    exact ⟨O, hO, hc, hxO, fun y hy => (hsub y hy) ▸ mem_of_mem_nhds hN, hT⟩
  · -- the closed point: its only neighbourhood is the whole space
    have hNu : N = univ := by
      obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.mp hN
      have hF : False ∈ e '' U := ⟨x, hxU, eq_false hx⟩
      have hU : e '' U = univ := sierpinski_eq_univ (e.isOpenMap U hUo) hF
      refine eq_univ_of_forall fun y => hUN ?_
      obtain ⟨u, hu, huy⟩ := hU.symm ▸ mem_univ (e y)
      rwa [e.injective huy] at hu
    have hop : IsOpen {p : ↥(univ : Set (prim .sierp).X) × ℝ |
        e (p.1 : (prim .sierp).X) ∧ 1 / 2 < p.2} :=
      (continuous_Prop.mp (e.continuous.comp (continuous_subtype_val.comp continuous_fst))).inter
        (isOpen_lt continuous_const continuous_snd)
    let H : C(↥(univ : Set (prim .sierp).X) × ℝ, ↥(univ : Set (prim .sierp).X)) :=
      ⟨fun p => ⟨e.symm (e (p.1 : (prim .sierp).X) ∧ 1 / 2 < p.2), mem_univ _⟩,
        (e.symm.continuous.comp (continuous_Prop.mpr hop)).subtype_mk _⟩
    obtain ⟨hc, hT⟩ := exists_triv_of_contraction (X := prim .sierp) isOpen_univ
      ⟨e.symm False, mem_univ _⟩ H
      (fun o => Subtype.ext (congrArg e.symm (eq_false fun h => absurd h.2 (by norm_num))))
      (fun o => Subtype.ext (by
        change e.symm (e (o : (prim .sierp).X) ∧ (1 / 2 : ℝ) < 1) = o
        rw [show (e (o : (prim .sierp).X) ∧ (1 / 2 : ℝ) < 1) = e (o : (prim .sierp).X) from
          propext ⟨And.left, fun h => ⟨h, by norm_num⟩⟩]
        exact e.symm_apply_apply _))
    exact ⟨univ, isOpen_univ, hc, trivial, hNu ▸ subset_rfl, hT⟩

/-! ### `L`, `K` and `P` as designated pullbacks -/

/-- The map `S → S` (the identity) along which `q_L` is pulled back. -/
def fSierp : C((prim .sierp).X, (GIdx.q none).Base) := (primHomeo .sierp : C(_, Prop))

/-- `L ≅ S ×_S L`. -/
def rayPullback : L ≃ₜ TopPullback fSierp (GIdx.q none).map where
  toFun x := ⟨(primMk (p := .sierp) (qMap x), ⟨x, mem_univ _⟩), rfl⟩
  invFun p := (p.1.2 : L)
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext ((primHomeo .sierp).injective p.2.symm) rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((primHomeo .sierp).symm.continuous.comp qMap.continuous).prodMk
      (continuous_id.subtype_mk _)
  continuous_invFun := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

/-- The map `L → S` (`q_L`) along which `q_L` is pulled back. -/
def fRay : C((prim .ray).X, (GIdx.q none).Base) := qMap.comp (primHomeo .ray : C(_, L))

/-- `K ≅ L ×_S L`. -/
def kpairPullback : Kset ≃ₜ TopPullback fRay (GIdx.q none).map where
  toFun k := ⟨(primMk (p := .ray) (k : L × L).1, ⟨(k : L × L).2, mem_univ _⟩),
    propext (not_congr k.2)⟩
  invFun p := ⟨(primHomeo .ray p.1.1, (p.1.2 : L)), not_iff_not.mp (Iff.of_eq p.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((primHomeo .ray).symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((primHomeo .ray).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))

/-- The map `K → K_L` (the identity) along which `r_L` is pulled back. -/
def fKpair : C((prim .kpair).X, (GIdx.r none).Base) :=
  ⟨fun k => ⟨primHomeo .kpair k, mem_univ _, mem_univ _⟩,
    (primHomeo .kpair).continuous.subtype_mk _⟩

/-- The endpoint map into `K`. -/
def endpointK : C(C(I, L), Kset) :=
  ⟨fun γ => ⟨endpointMap L γ, endpointMap_mem_Kset γ⟩, (endpointMap L).continuous.subtype_mk _⟩

/-- `P ≅ K ×_K P`. -/
def pathsPullback : C(I, L) ≃ₜ TopPullback fKpair (GIdx.r none).map where
  toFun γ := ⟨(primMk (p := .kpair) (endpointK γ), ⟨γ, fun _ => mem_univ _⟩), rfl⟩
  invFun p := (p.1.2 : C(I, L))
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext ((primHomeo .kpair).injective
    (congrArg Subtype.val p.2).symm) rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((primHomeo .kpair).symm.continuous.comp endpointK.continuous).prodMk
      (continuous_id.subtype_mk _)
  continuous_invFun := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

theorem locTriv_ray : LocTriv (prim .ray) :=
  locTriv_of_homeo ((primHomeo .ray).trans (rayPullback.trans (pbHomeo _ _ _).symm))
    (locTriv_pb' (prim .sierp) locTriv_sierp (.q none) fSierp)

theorem locTriv_kpair : LocTriv (prim .kpair) :=
  locTriv_of_homeo ((primHomeo .kpair).trans (kpairPullback.trans (pbHomeo _ _ _).symm))
    (locTriv_pb' (prim .ray) locTriv_ray (.q none) fRay)

theorem locTriv_paths : LocTriv (prim .paths) :=
  locTriv_of_homeo ((primHomeo .paths).trans (pathsPullback.trans (pbHomeo _ _ _).symm))
    (locTriv_pb' (prim .kpair) locTriv_kpair (.r none) fKpair)

theorem locTriv_prim : ∀ p : Prim, LocTriv (prim p)
  | .point => locTriv_point
  | .real => locTriv_real
  | .ray => locTriv_ray
  | .sierp => locTriv_sierp
  | .kpair => locTriv_kpair
  | .paths => locTriv_paths

/-! ### The induction -/

theorem IsStage.locTriv {s : Shape} {A : Set s.Carrier} (h : IsStage s A) :
    LocTriv ⟨s, A, h⟩ := by
  induction h with
  | prim p => exact locTriv_prim p
  | @prod a b A B hA hB ihA ihB => exact locTriv_prod (A := ⟨a, A, hA⟩) (B := ⟨b, B, hB⟩) ihA ihB
  | @opn a A U hA hUA hUo hUc ih =>
    exact locTriv_of_openEmbedding (X := ⟨a, U, .opn hA hUA hUo hUc⟩) (Y := ⟨a, A, hA⟩)
      (ofHom ⟨Set.inclusion hUA, continuous_inclusion hUA⟩)
      (IsOpenEmbedding.inclusion hUA hUo) ih
  | @pb a A g f hA ih => exact locTriv_pb' ⟨a, A, hA⟩ ih g f

/-- **Every stage is trivial for every `ℝ`-invariant sheaf.** -/
theorem triv_all (U : Stage) : Triv U :=
  triv_of_locTriv (IsStage.locTriv U.isStage)

end Stage

end RealContinuity
