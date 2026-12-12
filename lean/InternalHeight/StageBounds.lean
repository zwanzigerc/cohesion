import InternalHeight.Quotient

/-!
# Internal finite-height bounds for stage points (note §2–3)

Two global points `x, y : 1 ⟶ X` have **finite height** (`FH`) if `η^m ∘ x = η^m ∘ y` for some
`m`. A stage `U` has **pairwise finite height** (`SFH U`) if this holds for every two of its
points, as global points of `yU`. Every stage has it (`sfh_all`).

The proof follows the internal argument of the note, by induction on the generation of stages,
with the same invariant and the same geometric inputs as the real-null induction of
`RealContinuity.StageTriv` and `RealContinuity.StageInduction`:

* **contractible stages** have height one, because `η` identifies `ℝ`-homotopic maps
  (`sfh_of_contraction`);
* **the factorization lemma** (note §2): for a covering map `π : N ⟶ W` whose kernel pair is
  locally `ℝ`-homotopic, `η_(yN)` factors through `yπ`, by descent; so heights rise by at most
  one from `W` to `N` (`sfh_of_homotopicKernel`);
* **products**, one coordinate at a time (`sfh_prod`);
* **gluing** over connected stages: finite height is an equivalence relation whose classes are
  open, hence everything (`sfh_of_local`).

The induction itself (`IsStage.locFH`) runs over primitives, products, open subspaces and the
designated pullbacks, with the kernel-homotopy bases `GIdx.kerHom_basis` of the real-null
induction.
-/

noncomputable section

open Set Topology Filter CategoryTheory Limits Opposite MonoidalCategory unitInterval
  RealContinuity RealContinuity.Stage

namespace InternalHeight

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-! ### Finite height of global points -/

/-- **Finite height**: `η^m ∘ x = η^m ∘ y` for some `m`. -/
def FH {X : Sh} (x y : 𝟙_ Sh ⟶ X) : Prop := ∃ m, x ≫ etaIt m X = y ≫ etaIt m X

theorem etaIt_eq_succ {X : Sh} {x y : 𝟙_ Sh ⟶ X} {m : ℕ}
    (h : x ≫ etaIt m X = y ≫ etaIt m X) : x ≫ etaIt (m + 1) X = y ≫ etaIt (m + 1) X := by
  have h' : (x ≫ etaIt m X) ≫ eta (Qit m X) = (y ≫ etaIt m X) ≫ eta (Qit m X) := by rw [h]
  rw [Category.assoc, Category.assoc] at h'
  exact h'

theorem etaIt_eq_of_le {X : Sh} {x y : 𝟙_ Sh ⟶ X} {m n : ℕ} (hmn : m ≤ n)
    (h : x ≫ etaIt m X = y ≫ etaIt m X) : x ≫ etaIt n X = y ≫ etaIt n X := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact etaIt_eq_succ ih

namespace FH

variable {X Y : Sh}

theorem refl (x : 𝟙_ Sh ⟶ X) : FH x x := ⟨0, rfl⟩

theorem symm {x y : 𝟙_ Sh ⟶ X} (h : FH x y) : FH y x := let ⟨m, hm⟩ := h; ⟨m, hm.symm⟩

theorem trans {x y z : 𝟙_ Sh ⟶ X} (h₁ : FH x y) (h₂ : FH y z) : FH x z := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  exact ⟨max m n, (etaIt_eq_of_le (le_max_left m n) hm).trans
    (etaIt_eq_of_le (le_max_right m n) hn)⟩

/-- Finite height is preserved by maps of sheaves. -/
theorem map (f : X ⟶ Y) {x y : 𝟙_ Sh ⟶ X} (h : FH x y) : FH (x ≫ f) (y ≫ f) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [Category.assoc, Category.assoc, etaIt_natural, ← Category.assoc, hm, Category.assoc]

end FH

/-! ### Pairwise finite height of stages -/

/-- **Pairwise finite height** of the points of a stage, internally. -/
def SFH (U : Stage) : Prop := ∀ u v : U.X, FH (gpt u) (gpt v)

theorem sfh_of_surjective {U V : Stage} (f : U ⟶ V) (hf : Function.Surjective f) (hU : SFH U) :
    SFH V := by
  intro v v'
  obtain ⟨u, rfl⟩ := hf v
  obtain ⟨u', rfl⟩ := hf v'
  have := (hU u u').map (ysh.map f)
  rwa [gpt_map, gpt_map] at this

theorem sfh_of_homeo {U V : Stage} (e : U.X ≃ₜ V.X) (hV : SFH V) : SFH U :=
  sfh_of_surjective (ofHom (e.symm : C(V.X, U.X))) e.symm.surjective hV

/-- **Contractible stages have height one.** -/
theorem sfh_of_contraction {U : Stage} (u₀ : U.X) (H : C(U.X × ℝ, U.X))
    (h₀ : ∀ u, H (u, 0) = u₀) (h₁ : ∀ u, H (u, 1) = u) : SFH U := by
  have key := eta_homotopic (f := toPoint U ≫ pointAt u₀) (g := 𝟙 U) H h₀ h₁
  have hu : ∀ u : U.X, gpt u ≫ eta (ysh.obj U) = gpt u₀ ≫ eta (ysh.obj U) := fun u => by
    have := whisker_eq (gpt u) key
    rw [← Category.assoc, ← Category.assoc, gpt_map, gpt_map] at this
    exact this.symm
  have e : ∀ w : U.X, gpt w ≫ etaIt 1 (ysh.obj U) = gpt w ≫ eta (ysh.obj U) := fun w =>
    congrArg (gpt w ≫ ·) (Category.id_comp (eta (ysh.obj U)))
  intro u v
  exact ⟨1, (e u).trans ((hu u).trans ((hu v).symm.trans (e v).symm))⟩

/-- Finite height in a stage, as a setoid on its points. -/
def fhSetoid (U : Stage) : Setoid U.X where
  r u v := FH (gpt u) (gpt v)
  iseqv := ⟨fun _ => FH.refl _, FH.symm, FH.trans⟩

/-- **Gluing**: a stage whose points have neighbourhoods of pairwise finite height has pairwise
finite height (stages are connected). -/
theorem sfh_of_local (U : Stage)
    (h : ∀ u : U.X, ∃ (O : Set U.X) (hO : IsOpen O) (hc : IsConnected O), u ∈ O ∧
      SFH (opn U O hO hc)) : SFH U := by
  choose O hO hc huO hS using h
  have hloc : ∀ u (u' : U.X), u' ∈ O u → FH (gpt u) (gpt u') := by
    intro u u' hu'
    let p : (opn U (O u) (hO u) (hc u)).X := ⟨u'.1, u', hu', rfl⟩
    let p₀ : (opn U (O u) (hO u) (hc u)).X := ⟨u.1, u, huO u, rfl⟩
    have := (hS u p₀ p).map (ysh.map (opnIncl U (O u) (hO u) (hc u)))
    rwa [gpt_map, gpt_map] at this
  let cls : U.X → Quotient (fhSetoid U) := fun u => Quotient.mk _ u
  have hlc : IsLocallyConstant cls := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro u
    refine isOpen_iff_mem_nhds.mpr fun u' hu' => ?_
    refine Filter.mem_of_superset ((hO u').mem_nhds (huO u')) fun u'' hu'' => ?_
    change cls u'' = cls u
    rw [← hu']
    exact Quotient.sound ((hloc u' u'' hu'').symm)
  intro u v
  exact Quotient.exact (hlc.apply_eq_of_preconnectedSpace u v)

theorem prodHomeo_lift {W U V : Stage} (f : W ⟶ U) (g : W ⟶ V) (w : W.X) :
    prodHomeo U V (lift f g w) = (f w, g w) := by
  change prodHomeo U V ((prodHomeo U V).symm (f w, g w)) = _
  rw [Homeomorph.apply_symm_apply]

/-- **Products**: one coordinate at a time. -/
theorem sfh_prod {A B : Stage} (hA : SFH A) (hB : SFH B) : SFH (Stage.prod A B) := by
  intro p p'
  obtain ⟨a, b⟩ := prodHomeo A B p
  set a := (prodHomeo A B p).1 with ha
  set b := (prodHomeo A B p).2 with hb
  set a' := (prodHomeo A B p').1 with ha'
  set b' := (prodHomeo A B p').2 with hb'
  let iA : A ⟶ Stage.prod A B := lift (𝟙 A) (toPoint A ≫ pointAt b)
  let iB : B ⟶ Stage.prod A B := lift (toPoint B ≫ pointAt a') (𝟙 B)
  have e1 : iA a = p := (prodHomeo A B).injective (by rw [prodHomeo_lift]; rfl)
  have e2 : iA a' = iB b := (prodHomeo A B).injective (by rw [prodHomeo_lift, prodHomeo_lift]; rfl)
  have e3 : iB b' = p' := (prodHomeo A B).injective (by rw [prodHomeo_lift]; rfl)
  have h1 := (hA a a').map (ysh.map iA)
  have h2 := (hB b b').map (ysh.map iB)
  rw [gpt_map, gpt_map, e1, e2] at h1
  rw [gpt_map, gpt_map, e3] at h2
  exact h1.trans h2

theorem res_secEquiv {F : Sh} {V W : Stage} (f : W ⟶ V) (φ : ysh.obj V ⟶ F) :
    res F f (secEquiv F V φ) = secEquiv F W (ysh.map f ≫ φ) := by
  apply (secEquiv F W).symm.injective
  change secMap (res F f (secEquiv F V φ)) = secMap (secEquiv F W (ysh.map f ≫ φ))
  rw [secMap_res, secMap_secEquiv, secMap_secEquiv]

/-- **The factorization lemma** (note §2): for a covering map `π : N ⟶ W` whose kernel pair
is locally `ℝ`-homotopic, `η_(yN)` factors through `yπ`. -/
theorem exists_factor {N W : Stage} (π : N ⟶ W)
    (hπ : Sieve.generate (Presieve.singleton π) ∈ topology W) (hk : HomotopicKernel π) :
    ∃ s : ysh.obj W ⟶ Q (ysh.obj N), ysh.map π ≫ s = eta (ysh.obj N) := by
  have hcomp : ∀ ⦃Z : Stage⦄ (a b : Z ⟶ N), a ≫ π = b ≫ π →
      res (Q (ysh.obj N)) a (secEquiv _ N (eta (ysh.obj N))) =
        res (Q (ysh.obj N)) b (secEquiv _ N (eta (ysh.obj N))) := by
    intro Z a b hab
    obtain ⟨R, hR, hH⟩ := hk a b hab
    refine sec_ext _ hR fun Y k hk' => ?_
    obtain ⟨H, h₀, h₁⟩ := hH k hk'
    rw [← res_comp, ← res_comp, res_secEquiv, res_secEquiv]
    exact congrArg (secEquiv _ Y) (eta_homotopic H h₀ h₁)
  obtain ⟨t, ht⟩ := descent π hπ (Q (ysh.obj N)) (secEquiv _ N (eta (ysh.obj N))) hcomp
  refine ⟨secMap t, ?_⟩
  rw [← secMap_res, ht, secMap_secEquiv]

/-- **Heights rise by at most one along covering maps with homotopic kernel pairs.** -/
theorem sfh_of_homotopicKernel {N W : Stage} (π : N ⟶ W)
    (hπ : Sieve.generate (Presieve.singleton π) ∈ topology W) (hk : HomotopicKernel π)
    (hW : SFH W) : SFH N := by
  obtain ⟨s, hs⟩ := exists_factor π hπ hk
  have key : ∀ (n : N.X) (m : ℕ), gpt n ≫ etaIt (m + 1) (ysh.obj N) =
      gpt (π n) ≫ etaIt m (ysh.obj W) ≫ QmapIt m s ≫ shiftIt m (ysh.obj N) := by
    intro n m
    rw [etaIt_succ', ← hs, ← gpt_map, Category.assoc, Category.assoc, etaIt_natural_assoc]
  intro n₁ n₂
  obtain ⟨m, hm⟩ := hW (π n₁) (π n₂)
  refine ⟨m + 1, ?_⟩
  rw [key, key, ← Category.assoc, hm, Category.assoc]

/-! ### The invariant -/

/-- Every point has arbitrarily small connected open neighbourhoods of pairwise finite height. -/
def LocFH (X : Stage) : Prop :=
  ∀ (x : X.X) (N : Set X.X), N ∈ 𝓝 x → ∃ (O : Set X.X) (hO : IsOpen O) (hc : IsConnected O),
    x ∈ O ∧ O ⊆ N ∧ SFH (opn X O hO hc)

theorem sfh_of_locFH {X : Stage} (h : LocFH X) : SFH X :=
  sfh_of_local X fun x => by
    obtain ⟨O, hO, hc, hx, -, hT⟩ := h x univ univ_mem
    exact ⟨O, hO, hc, hx, hT⟩

/-- Transfer along open embeddings. -/
theorem locFH_of_openEmbedding {X Y : Stage} (e : X ⟶ Y) (he : IsOpenEmbedding e)
    (hY : LocFH Y) : LocFH X := by
  intro x N hN
  have hN' : e '' N ∈ 𝓝 (e x) := by
    rw [← he.map_nhds_eq x]; exact image_mem_map hN
  obtain ⟨O, hO, hc, hx, hON, hT⟩ := hY (e x) _ hN'
  have hsub : O ⊆ range e := fun y hy => by
    obtain ⟨z, -, rfl⟩ := hON hy; exact ⟨z, rfl⟩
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
  · exact sfh_of_homeo ((opnHomeo X O' hO' hc').trans (φ.trans (opnHomeo Y O hO hc).symm)) hT

theorem locFH_of_homeo {X Y : Stage} (e : X.X ≃ₜ Y.X) (hY : LocFH Y) : LocFH X :=
  locFH_of_openEmbedding (ofHom (e : C(X.X, Y.X))) e.isOpenEmbedding hY

/-- Products. -/
theorem locFH_prod {A B : Stage} (hA : LocFH A) (hB : LocFH B) : LocFH (Stage.prod A B) := by
  intro x N hN
  have hN' : prodHomeo A B '' N ∈ 𝓝 (prodHomeo A B x) := by
    rw [← (prodHomeo A B).isOpenEmbedding.map_nhds_eq x]; exact image_mem_map hN
  obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := mem_nhds_prod_iff.mp hN'
  obtain ⟨O₁, hO₁, hc₁, hx₁, hO₁N, hT₁⟩ := hA _ N₁ hN₁
  obtain ⟨O₂, hO₂, hc₂, hx₂, hO₂N, hT₂⟩ := hB _ N₂ hN₂
  let O : Set (Stage.prod A B).X := prodHomeo A B ⁻¹' (O₁ ×ˢ O₂)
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
  · refine sfh_of_homeo ((opnHomeo _ O hO hc).trans (φ.trans ?_)) (sfh_prod hT₁ hT₂)
    exact ((opnHomeo A O₁ hO₁ hc₁).prodCongr (opnHomeo B O₂ hO₂ hc₂)).symm.trans
      (prodHomeo _ _).symm

/-- A contraction makes a subset connected and its stage of height one. -/
theorem exists_sfh_of_contraction {X : Stage} {O : Set X.X} (hO : IsOpen O) (o₀ : ↥O)
    (H : C(↥O × ℝ, ↥O)) (h₀ : ∀ o, H (o, 0) = o₀) (h₁ : ∀ o, H (o, 1) = o) :
    ∃ hc : IsConnected O, SFH (opn X O hO hc) := by
  have hpc : IsPathConnected O := by
    refine ⟨o₀, o₀.2, fun {y} hy => ?_⟩
    let γ : C(I, X.X) := ⟨fun t => (H (⟨y, hy⟩, (t : ℝ))).1, by fun_prop⟩
    refine ⟨⟨γ, by simp [γ, h₀], by simp [γ, h₁]⟩, fun t => (H (⟨y, hy⟩, (t : ℝ))).2⟩
  have hc : IsConnected O := hpc.isConnected
  refine ⟨hc, ?_⟩
  let e := opnHomeo X O hO hc
  refine sfh_of_contraction (e.symm o₀)
    ⟨fun p => e.symm (H (e p.1, p.2)), by fun_prop⟩ (fun u => by simp [h₀]) (fun u => by simp [h₁])

/-- **Designated pullbacks.** -/
theorem locFH_pb (A : Stage) (hA : LocFH A) (g : GIdx)
    (hg : ∀ (d : g.dom) (E : Set g.dom), E ∈ 𝓝 d →
      ∃ V : Set g.dom, IsOpen V ∧ d ∈ V ∧ V ⊆ E ∧ KerHom g V)
    (f : C(A.X, g.Base)) : LocFH (pb A g f) := by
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
    exact sfh_of_homotopicKernel c hπ hk hWT

theorem locFH_pb' (A : Stage) (hA : LocFH A) (g : GIdx) (f : C(A.X, g.Base)) :
    LocFH (pb A g f) :=
  locFH_pb A hA g (GIdx.kerHom_basis g) f

/-! ### The primitive spaces `*`, `ℝ` and `S` -/

theorem locFH_point : LocFH (prim .point) := by
  intro x N hN
  have hss : ∀ y z : (prim .point).X, y = z := fun y z =>
    Subtype.ext (Subsingleton.elim (α := PUnit) _ _)
  obtain ⟨hc, hT⟩ := exists_sfh_of_contraction (X := prim .point) isOpen_univ ⟨x, trivial⟩
    ⟨fun _ => ⟨x, trivial⟩, continuous_const⟩ (fun _ => rfl) (fun o => Subtype.ext (hss _ _))
  exact ⟨univ, isOpen_univ, hc, trivial, fun y _ => hss x y ▸ mem_of_mem_nhds hN, hT⟩

theorem locFH_real : LocFH (prim .real) := by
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
  obtain ⟨hc, hT⟩ := exists_sfh_of_contraction hO ⟨x, hxO⟩ H
    (fun o => Subtype.ext (by
      change e.symm (e x + (OrderHomotopy.clampR 0 : ℝ) * _) = x
      rw [OrderHomotopy.clampR_of_nonpos le_rfl]; simp))
    (fun o => Subtype.ext (by
      change e.symm (e x + (OrderHomotopy.clampR 1 : ℝ) * _) = _
      rw [OrderHomotopy.clampR_of_one_le le_rfl]; simp))
  refine ⟨O, hO, hc, hxO, fun y hy => ?_, hT⟩
  obtain ⟨z, hz, hzy⟩ := hball hy
  rwa [e.injective hzy] at hz

theorem locFH_sierp : LocFH (prim .sierp) := by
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
    obtain ⟨hc, hT⟩ := exists_sfh_of_contraction hO ⟨x, hxO⟩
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
    obtain ⟨hc, hT⟩ := exists_sfh_of_contraction (X := prim .sierp) isOpen_univ
      ⟨e.symm False, mem_univ _⟩ H
      (fun o => Subtype.ext (congrArg e.symm (eq_false fun h => absurd h.2 (by norm_num))))
      (fun o => Subtype.ext (by
        change e.symm (e (o : (prim .sierp).X) ∧ (1 / 2 : ℝ) < 1) = o
        rw [show (e (o : (prim .sierp).X) ∧ (1 / 2 : ℝ) < 1) = e (o : (prim .sierp).X) from
          propext ⟨And.left, fun h => ⟨h, by norm_num⟩⟩]
        exact e.symm_apply_apply _))
    exact ⟨univ, isOpen_univ, hc, trivial, hNu ▸ subset_rfl, hT⟩

/-! ### `L`, `K` and `P` as designated pullbacks -/

theorem locFH_ray : LocFH (prim .ray) :=
  locFH_of_homeo ((primHomeo .ray).trans (rayPullback.trans (pbHomeo _ _ _).symm))
    (locFH_pb' (prim .sierp) locFH_sierp (.q none) fSierp)

theorem locFH_kpair : LocFH (prim .kpair) :=
  locFH_of_homeo ((primHomeo .kpair).trans (kpairPullback.trans (pbHomeo _ _ _).symm))
    (locFH_pb' (prim .ray) locFH_ray (.q none) fRay)

theorem locFH_paths : LocFH (prim .paths) :=
  locFH_of_homeo ((primHomeo .paths).trans (pathsPullback.trans (pbHomeo _ _ _).symm))
    (locFH_pb' (prim .kpair) locFH_kpair (.r none) fKpair)

theorem locFH_prim : ∀ p : Prim, LocFH (prim p)
  | .point => locFH_point
  | .real => locFH_real
  | .ray => locFH_ray
  | .sierp => locFH_sierp
  | .kpair => locFH_kpair
  | .paths => locFH_paths

/-! ### The induction -/

theorem IsStage.locFH {s : Shape} {A : Set s.Carrier} (h : IsStage s A) :
    LocFH ⟨s, A, h⟩ := by
  induction h with
  | prim p => exact locFH_prim p
  | @prod a b A B hA hB ihA ihB => exact locFH_prod (A := ⟨a, A, hA⟩) (B := ⟨b, B, hB⟩) ihA ihB
  | @opn a A U hA hUA hUo hUc ih =>
    exact locFH_of_openEmbedding (X := ⟨a, U, .opn hA hUA hUo hUc⟩) (Y := ⟨a, A, hA⟩)
      (ofHom ⟨Set.inclusion hUA, continuous_inclusion hUA⟩)
      (IsOpenEmbedding.inclusion hUA hUo) ih
  | @pb a A g f hA ih => exact locFH_pb' ⟨a, A, hA⟩ ih g f

/-- **Internal finite-height bounds for stage points** (note §3): any two points of a stage
have equal images in some `Q_R^m (yU)`. -/
theorem sfh_all (U : Stage) : SFH U :=
  sfh_of_locFH (IsStage.locFH U.isStage)

end InternalHeight
