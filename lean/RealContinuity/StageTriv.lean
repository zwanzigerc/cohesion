import RealContinuity.RNull

/-!
# Every stage is trivial for ℝ-invariant sheaves

`LocTriv X`: every point of `X` has arbitrarily small connected open neighbourhoods that
are trivial for every ℝ-invariant sheaf. By gluing, `LocTriv X` implies that `X` is
trivial. The invariant is proved by induction on the generation of stages:

* **primitive spaces**:
  * bounded intervals, boxes and chart balls are contractible;
  * tails of `L` descend along `q` to the contractible `S`;
  * path spaces of tails retract onto constant paths;
  * the tails `K_T` descend along `r`;
* **products**: rectangles of trivial neighbourhoods, through the exponential sheaf;
* **open subspaces**: neighbourhoods transfer along open embeddings;
* **designated pullbacks**: the good subpullbacks `W ×_{g(V)} V` descend to trivial
  neighbourhoods `W` of the earlier stage. The kernel pairs of the restricted designated
  maps are `ℝ`-homotopic inside `V`:
  * the min/max homotopy for chart balls and tail path spaces;
  * linear chart interpolation for bounded intervals;
  * for tails, after the covering by `r`.
-/

noncomputable section

open Set Topology Filter CategoryTheory Limits Opposite unitInterval

namespace RealContinuity

namespace Stage

/-! ### The invariant -/

/-- Every point has arbitrarily small trivial connected open neighbourhoods. -/
def LocTriv (X : Stage) : Prop :=
  ∀ (x : X.X) (N : Set X.X), N ∈ 𝓝 x → ∃ (O : Set X.X) (hO : IsOpen O) (hc : IsConnected O),
    x ∈ O ∧ O ⊆ N ∧ Triv (opn X O hO hc)

theorem triv_of_locTriv {X : Stage} (h : LocTriv X) : Triv X :=
  triv_of_local X fun x => by
    obtain ⟨O, hO, hc, hx, -, hT⟩ := h x univ univ_mem
    exact ⟨O, hO, hc, hx, hT⟩

/-- Restriction of a homeomorphism to corresponding subsets. -/
def homeoRestrict {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (O : Set X) (O' : Set Y) (h : ∀ x, x ∈ O ↔ e x ∈ O') : ↥O ≃ₜ ↥O' where
  toFun x := ⟨e x, (h x).mp x.2⟩
  invFun y := ⟨e.symm y, (h _).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The open subspace stage of an open subspace stage. -/
def opnOpnHomeo {X : Stage} {O : Set X.X} (hO : IsOpen O) (hc : IsConnected O)
    (O' : Set (opn X O hO hc).X) (hO' : IsOpen O') (hc' : IsConnected O')
    (O'' : Set X.X) (hO'' : IsOpen O'') (hc'' : IsConnected O'')
    (h : ∀ y, y ∈ O' ↔ opnIncl X O hO hc y ∈ O'') (hsub : O'' ⊆ O) :
    (opn (opn X O hO hc) O' hO' hc').X ≃ₜ (opn X O'' hO'' hc'').X :=
  (opnHomeo _ O' hO' hc').trans ((homeoRestrict (opnHomeo X O hO hc) O'
    (Subtype.val ⁻¹' O'') (fun y => (h y))).trans
      ((preimageValHomeo hsub).trans (opnHomeo X O'' hO'' hc'').symm))

/-- **Transfer along open embeddings.** -/
theorem locTriv_of_openEmbedding {X Y : Stage} (e : X ⟶ Y) (he : IsOpenEmbedding e)
    (hY : LocTriv Y) : LocTriv X := by
  intro x N hN
  have hN' : e '' N ∈ 𝓝 (e x) := by
    rw [← he.map_nhds_eq x]; exact image_mem_map hN
  obtain ⟨O, hO, hc, hx, hON, hT⟩ := hY (e x) _ hN'
  have hsub : O ⊆ range e := fun y hy => by
    obtain ⟨z, -, rfl⟩ := hON hy; exact ⟨z, rfl⟩
  -- the corresponding subset of `X`
  let O' : Set X.X := e ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (hom_continuous e)
  let ψ := he.isEmbedding.toHomeomorph
  have hψ : ∀ z, (ψ z).1 = e z := fun z => rfl
  have hψ' : ∀ (y : Y.X) (hy : y ∈ range e), e (ψ.symm ⟨y, hy⟩) = y := fun y hy => by
    rw [← hψ, ψ.apply_symm_apply]
  let φ : ↥O' ≃ₜ ↥O := {
    toFun := fun z => ⟨e z, z.2⟩
    invFun := fun y => ⟨ψ.symm ⟨y, hsub y.2⟩, by
      change e _ ∈ O
      rw [hψ']; exact y.2⟩
    left_inv := fun z => Subtype.ext (ψ.symm_apply_eq.mpr (Subtype.ext (hψ z.1).symm))
    right_inv := fun y => Subtype.ext (hψ' y.1 (hsub y.2))
    continuous_toFun := ((hom_continuous e).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact ψ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _) }
  have hc' : IsConnected O' := by
    have := isConnected_iff_connectedSpace.mp hc
    have : ConnectedSpace ↥O' := connectedSpace_of_homeomorph φ.symm
    exact isConnected_iff_connectedSpace.mpr this
  refine ⟨O', hO', hc', hx, fun z hz => ?_, ?_⟩
  · obtain ⟨w, hw, hwz⟩ := hON hz
    rwa [he.injective hwz] at hw
  · exact triv_of_homeo ((opnHomeo X O' hO' hc').trans (φ.trans (opnHomeo Y O hO hc).symm)) hT

theorem locTriv_of_homeo {X Y : Stage} (e : X.X ≃ₜ Y.X) (hY : LocTriv Y) : LocTriv X :=
  locTriv_of_openEmbedding (ofHom (e : C(X.X, Y.X))) e.isOpenEmbedding hY

/-- **Products.** -/
theorem locTriv_prod {A B : Stage} (hA : LocTriv A) (hB : LocTriv B) : LocTriv (prod A B) := by
  intro x N hN
  have hN' : prodHomeo A B '' N ∈ 𝓝 (prodHomeo A B x) := by
    rw [← (prodHomeo A B).isOpenEmbedding.map_nhds_eq x]; exact image_mem_map hN
  obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := mem_nhds_prod_iff.mp hN'
  obtain ⟨O₁, hO₁, hc₁, hx₁, hO₁N, hT₁⟩ := hA _ N₁ hN₁
  obtain ⟨O₂, hO₂, hc₂, hx₂, hO₂N, hT₂⟩ := hB _ N₂ hN₂
  let O : Set (prod A B).X := prodHomeo A B ⁻¹' (O₁ ×ˢ O₂)
  have hO : IsOpen O := (hO₁.prod hO₂).preimage (prodHomeo A B).continuous
  let φ : ↥O ≃ₜ ↥O₁ × ↥O₂ :=
    (homeoRestrict (prodHomeo A B) O (O₁ ×ˢ O₂) fun _ => Iff.rfl).trans (Homeomorph.Set.prod _ _)
  have hc : IsConnected O := by
    have := isConnected_iff_connectedSpace.mp hc₁
    have := isConnected_iff_connectedSpace.mp hc₂
    exact isConnected_iff_connectedSpace.mpr (connectedSpace_of_homeomorph φ.symm)
  refine ⟨O, hO, hc, ⟨hx₁, hx₂⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, hzy⟩ := hsub ⟨hO₁N hy.1, hO₂N hy.2⟩
    rwa [(prodHomeo A B).injective hzy] at hz
  · refine triv_of_homeo ((opnHomeo _ O hO hc).trans (φ.trans ?_)) (triv_prod hT₁ hT₂)
    exact ((opnHomeo A O₁ hO₁ hc₁).prodCongr (opnHomeo B O₂ hO₂ hc₂)).symm.trans
      (prodHomeo _ _).symm

/-! ### Contractions -/

/-- A contraction makes a subset connected and its stage trivial. -/
theorem exists_triv_of_contraction {X : Stage} {O : Set X.X} (hO : IsOpen O) (o₀ : ↥O)
    (H : C(↥O × ℝ, ↥O)) (h₀ : ∀ o, H (o, 0) = o₀) (h₁ : ∀ o, H (o, 1) = o) :
    ∃ hc : IsConnected O, Triv (opn X O hO hc) := by
  have hpc : IsPathConnected O := by
    refine ⟨o₀, o₀.2, fun {y} hy => ?_⟩
    let γ : C(I, X.X) := ⟨fun t => (H (⟨y, hy⟩, (t : ℝ))).1, by fun_prop⟩
    refine ⟨⟨γ, by simp [γ, h₀], by simp [γ, h₁]⟩, fun t => (H (⟨y, hy⟩, (t : ℝ))).2⟩
  have hc : IsConnected O := hpc.isConnected
  refine ⟨hc, ?_⟩
  let e := opnHomeo X O hO hc
  refine triv_of_contraction (e.symm o₀)
    ⟨fun p => e.symm (H (e p.1, p.2)), by fun_prop⟩ (fun u => by simp [h₀]) (fun u => by simp [h₁])


/-! ### Designated pullbacks -/

/-- Kernel pairs of the restriction of `g` to `V` are, locally on the source, homotopic
over `g` inside `V`. -/
def KerHom (g : GIdx) (V : Set g.dom) : Prop :=
  ∀ ⦃Z : Stage⦄ (v v' : C(Z.X, V)), (∀ z, g.map (v z) = g.map (v' z)) →
    LocAt Z fun Y k => ∃ H : C(Y.X × ℝ, V), (∀ w, H (w, 0) = v (k w)) ∧
      (∀ w, H (w, 1) = v' (k w)) ∧ ∀ w t, g.map (H (w, t)) = g.map (v (k w))

/-- Homotopies over `g` give path-connected fibres. -/
theorem KerHom.joinedIn {g : GIdx} {V : Set g.dom} (h : KerHom g V) {v v' : V}
    (hvv : g.map v = g.map v') : JoinedIn {e : V | g.map e = g.map v} v v' := by
  obtain ⟨R, hR, hH⟩ := h (Z := point) (ContinuousMap.const _ v) (ContinuousMap.const _ v')
    fun _ => hvv
  obtain ⟨H, h0, h1, hf⟩ := hH (𝟙 point) (point_cover hR)
  let p₀ : point.X := default
  refine ⟨⟨⟨fun t => H (p₀, (t : ℝ)), by fun_prop⟩, ?_, ?_⟩, fun t => ?_⟩
  · exact h0 p₀
  · exact h1 p₀
  · exact hf p₀ t

/-- **Homotopic kernels of base changes.** If `Ψ` identifies `N` with a pullback of `g`
along `f`, and `c` is the first projection (up to an injection), homotopies over `g`
give homotopies of the kernel pairs of `c`. -/
theorem homotopicKernel_of_pullback {N W' : Stage} {U D B : Type} [TopologicalSpace U]
    [TopologicalSpace D] [TopologicalSpace B] (f : C(U, B)) (g : C(D, B))
    (Ψ : N.X ≃ₜ TopPullback f g) (c : N ⟶ W') (e : U → W'.X) (he : Function.Injective e)
    (hc : ∀ n, c n = e (Ψ n).1.1)
    (hker : ∀ ⦃Z : Stage⦄ (v v' : C(Z.X, D)), (∀ z, g (v z) = g (v' z)) →
      LocAt Z fun Y k => ∃ H : C(Y.X × ℝ, D), (∀ w, H (w, 0) = v (k w)) ∧
        (∀ w, H (w, 1) = v' (k w)) ∧ ∀ w t, g (H (w, t)) = g (v (k w))) :
    HomotopicKernel c := by
  intro Z a b hab
  have hfst : ∀ z, (Ψ (a z)).1.1 = (Ψ (b z)).1.1 := fun z => by
    apply he
    rw [← hc, ← hc]
    exact congrArg (fun m : Z ⟶ W' => m z) hab
  have hΨc : Continuous fun n : N.X => (Ψ n : U × D) := continuous_subtype_val.comp Ψ.continuous
  let v : C(Z.X, D) := ⟨fun z => (Ψ (a z)).1.2, continuous_snd.comp (hΨc.comp (hom_continuous a))⟩
  let v' : C(Z.X, D) := ⟨fun z => (Ψ (b z)).1.2, continuous_snd.comp (hΨc.comp (hom_continuous b))⟩
  have hvv : ∀ z, g (v z) = g (v' z) := fun z => by
    change g (Ψ (a z)).1.2 = g (Ψ (b z)).1.2
    rw [← (Ψ (a z)).2, ← (Ψ (b z)).2, hfst]
  obtain ⟨R, hR, hH⟩ := hker v v' hvv
  refine ⟨R, hR, fun Y k hk => ?_⟩
  obtain ⟨H, h0, h1, hfib⟩ := hH k hk
  have hmem : ∀ p : Y.X × ℝ, f (Ψ (a (k p.1))).1.1 = g (H p) := fun p => by
    rw [hfib p.1 p.2]; exact (Ψ (a (k p.1))).2
  let H' : C(Y.X × ℝ, N.X) :=
    ⟨fun p => Ψ.symm ⟨((Ψ (a (k p.1))).1.1, H p), hmem p⟩, by
      apply Ψ.symm.continuous.comp
      apply Continuous.subtype_mk
      exact (continuous_fst.comp (hΨc.comp ((hom_continuous a).comp
        ((hom_continuous k).comp continuous_fst)))).prodMk H.continuous⟩
  refine ⟨H', fun y => ?_, fun y => ?_⟩
  · apply Ψ.injective
    change Ψ (Ψ.symm _) = _
    rw [Ψ.apply_symm_apply]
    exact Subtype.ext (Prod.ext rfl (h0 y))
  · apply Ψ.injective
    change Ψ (Ψ.symm _) = _
    rw [Ψ.apply_symm_apply]
    exact Subtype.ext (Prod.ext (hfst (k y)) (h1 y))

/-- **Designated pullbacks.** Given a basis of the domain of `g` by sets over which kernel
pairs are homotopic, local triviality passes from `A` to the pullback of `g` along any
map `f`. The trivial neighbourhoods are the subpullbacks `W ×_{g(V)} V`, which descend
to trivial neighbourhoods `W` of `A`. -/
theorem locTriv_pb (A : Stage) (hA : LocTriv A) (g : GIdx)
    (hg : ∀ (d : g.dom) (E : Set g.dom), E ∈ 𝓝 d →
      ∃ V : Set g.dom, IsOpen V ∧ d ∈ V ∧ V ⊆ E ∧ KerHom g V)
    (f : C(A.X, g.Base)) : LocTriv (pb A g f) := by
  intro n M hM
  let φ := pbHomeo A g f
  have hM' : φ '' M ∈ 𝓝 (φ n) := by
    rw [← φ.isOpenEmbedding.map_nhds_eq n]; exact image_mem_map hM
  obtain ⟨M₀, hM₀, hM₀M⟩ := (mem_nhds_induced Subtype.val (φ n) _).mp hM'
  obtain ⟨A₀, hA₀, E, hE, hAE⟩ := mem_nhds_prod_iff.mp hM₀
  obtain ⟨V, hVo, hdV, hVE, hker⟩ := hg _ E hE
  have hgV : IsOpen (g.map '' V) := g.goodMap.isOpenMap V hVo
  have hA' : A₀ ∩ f ⁻¹' (g.map '' V) ∈ 𝓝 (φ n).1.1 :=
    inter_mem hA₀ ((hgV.preimage f.continuous).mem_nhds ⟨_, hdV, (φ n).2.symm⟩)
  obtain ⟨W, hWo, hWc, hxW, hWA, hWT⟩ := hA _ _ hA'
  let O : Set (pb A g f).X := φ ⁻¹' (Subtype.val ⁻¹' (W ×ˢ V))
  have hOo : IsOpen O :=
    ((hWo.prod hVo).preimage continuous_subtype_val).preimage φ.continuous
  let fW : C(W, g.Base) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  let gV : C(V, g.Base) := g.map.comp ⟨Subtype.val, continuous_subtype_val⟩
  let Ψ₀ : ↥O ≃ₜ TopPullback fW gV :=
    (homeoRestrict φ O _ fun _ => Iff.rfl).trans (subPullbackHomeo f g.map W V)
  have hcov : ∀ w : W, ∃ v : V, gV v = fW w := fun w => by
    obtain ⟨v, hv, hvw⟩ := (hWA w.2).2
    exact ⟨⟨v, hv⟩, hvw⟩
  have hfib : ∀ ⦃v v' : V⦄, gV v = gV v' → JoinedIn {e | gV e = gV v} v v' :=
    fun _ _ h => hker.joinedIn h
  have hOc : IsConnected O := by
    have := isConnected_iff_connectedSpace.mp hWc
    have := connectedSpace_pullback (f := fW) (g := gV)
      (g.goodMap.isOpenMap.comp hVo.isOpenMap_subtype_val) hcov hfib
    exact isConnected_iff_connectedSpace.mpr (connectedSpace_of_homeomorph Ψ₀.symm)
  refine ⟨O, hOo, hOc, ⟨hxW, hdV⟩, fun o ho => ?_, ?_⟩
  · obtain ⟨m, hm, hmo⟩ := hM₀M (hAE ⟨(hWA ho.1).1, hVE ho.2⟩)
    rwa [φ.injective hmo] at hm
  · let Ψ : (opn (pb A g f) O hOo hOc).X ≃ₜ TopPullback fW gV :=
      (opnHomeo _ O hOo hOc).trans Ψ₀
    let e := (opnHomeo A W hWo hWc).symm
    have hΨc : Continuous fun o : (opn (pb A g f) O hOo hOc).X => ((Ψ o).1.1 : W) :=
      continuous_fst.comp (continuous_subtype_val.comp Ψ.continuous)
    let c : opn (pb A g f) O hOo hOc ⟶ opn A W hWo hWc :=
      ofHom ⟨fun o => e (Ψ o).1.1, e.continuous.comp hΨc⟩
    have hk : HomotopicKernel c :=
      homotopicKernel_of_pullback fW gV Ψ c e e.injective (fun _ => rfl)
        (fun _ v v' h => hker v v' h)
    have hcomm : c ≫ opnIncl A W hWo hWc = opnIncl _ O hOo hOc ≫ pbProj A g f :=
      hom_ext fun _ => rfl
    have hrange : range (opnIncl A W hWo hWc) ⊆ range (opnIncl _ O hOo hOc ≫ pbProj A g f) := by
      rintro _ ⟨w', rfl⟩
      obtain ⟨v, hv⟩ := hcov (opnHomeo A W hWo hWc w')
      refine ⟨Ψ.symm ⟨(opnHomeo A W hWo hWc w', v), hv.symm⟩, ?_⟩
      rw [← hcomm, comp_apply]
      congr 1
    have hπ := isH_corestriction (IsH.comp _ _ (isH_opnIncl _ _ _ _) (isH_pbProj A g f))
      (opnIncl A W hWo hWc) (isOpenEmbedding_opnIncl A W hWo hWc).injective hrange c hcomm
    exact triv_of_homotopicKernel c hπ hk hWT

end Stage

end RealContinuity
