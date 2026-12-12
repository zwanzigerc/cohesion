import RealContinuity.ModelCuts

/-!
# ℝ-invariance, homotopy invariance, gluing and descent

A sheaf `F` is *ℝ-invariant* when restriction along every projection `W × ℝ → W` is
surjective (it is always injective, since the projection has a section). For such `F`:

* **Homotopy invariance.** `ℝ`-homotopic maps induce the same restriction maps.
* **Contractible stages.** A stage `U` with an `ℝ`-homotopy from a constant map to the
  identity is *trivial* for `F`: every section of `F` over `U` comes from the point.
* **Descent.** If `π : N → W` generates a covering sieve and the two projections of its
  kernel pair become `ℝ`-homotopic on a covering sieve, then `F(W) → F(N)` is onto.

A section of any sheaf over a connected stage is constant as soon as it is constant
near every point: the point values form a locally constant function, and the sheaf
axiom glues (`surj_of_local`).
-/

noncomputable section

open Set Topology Filter CategoryTheory Limits Opposite

namespace RealContinuity

namespace Stage

/-! ### The real-line stage and homotopies -/

/-- A real number as a point of the stage `ℝ`. -/
def realPt (t : ℝ) : real.X := realHomeo.symm t

/-- The constant map at `t` into the stage `ℝ`. -/
def constReal (W : Stage) (t : ℝ) : W ⟶ real := ofHom (ContinuousMap.const _ (realPt t))

/-- `w ↦ (w, t)`. -/
def incl (W : Stage) (t : ℝ) : W ⟶ prod W real := lift (𝟙 W) (constReal W t)

/-- `w ↦ (w, 0)`. -/
abbrev i₀ (W : Stage) : W ⟶ prod W real := incl W 0

/-- `w ↦ (w, 1)`. -/
abbrev i₁ (W : Stage) : W ⟶ prod W real := incl W 1

theorem incl_fst (W : Stage) (t : ℝ) : incl W t ≫ fst W real = 𝟙 W := fst_lift _ _

/-- A map `W × ℝ → V` from a continuous function of two variables. -/
def homOfReal {W V : Stage} (H : C(W.X × ℝ, V.X)) : prod W real ⟶ V :=
  ofHom (H.comp (((Homeomorph.prodCongr (Homeomorph.refl W.X) realHomeo :
    W.X × real.X ≃ₜ W.X × ℝ) : C(W.X × real.X, W.X × ℝ)).comp
    (prodHomeo W real : C((prod W real).X, W.X × real.X))))

theorem incl_homOfReal {W V : Stage} (H : C(W.X × ℝ, V.X)) (t : ℝ) (w : W.X) :
    (incl W t ≫ homOfReal H) w = H (w, t) := by
  change H ((w, realHomeo (realHomeo.symm t))) = H (w, t)
  rw [Homeomorph.apply_symm_apply]

/-- **ℝ-invariance** of a sheaf. -/
def RInv (F : Sh) : Prop := ∀ W : Stage, Function.Surjective (res F (fst W real))

/-- **Homotopy invariance**: `ℝ`-homotopic maps induce equal restrictions. -/
theorem res_homotopy {F : Sh} (hF : RInv F) {W V : Stage} (H : prod W real ⟶ V) (s : Sec F V) :
    res F (i₀ W ≫ H) s = res F (i₁ W ≫ H) s := by
  obtain ⟨t, ht⟩ := hF W (res F H s)
  have e : ∀ τ : ℝ, res F (incl W τ ≫ H) s = t := fun τ => by
    rw [res_comp, ← ht, ← res_comp, incl_fst, res_id]
  rw [e, e]

/-- `ℝ`-homotopy, through continuous functions. -/
theorem res_homotopy' {F : Sh} (hF : RInv F) {W V : Stage} {f g : W ⟶ V}
    (H : C(W.X × ℝ, V.X)) (h₀ : ∀ w, H (w, 0) = f w) (h₁ : ∀ w, H (w, 1) = g w) (s : Sec F V) :
    res F f s = res F g s := by
  have e₀ : i₀ W ≫ homOfReal H = f := hom_ext fun w => (incl_homOfReal H 0 w).trans (h₀ w)
  have e₁ : i₁ W ≫ homOfReal H = g := hom_ext fun w => (incl_homOfReal H 1 w).trans (h₁ w)
  rw [← e₀, ← e₁]
  exact res_homotopy hF _ s

/-! ### Triviality -/

/-- Every section of `F` over `U` comes from the point. -/
def TrivFor (F : Sh) (U : Stage) : Prop := Function.Surjective (res F (toPoint U))

/-- `U` is trivial for every ℝ-invariant sheaf. -/
def Triv (U : Stage) : Prop := ∀ F : Sh, RInv F → TrivFor F U

theorem res_toPoint_comp (F : Sh) {U V : Stage} (f : U ⟶ V) (a : Sec F point) :
    res F f (res F (toPoint V) a) = res F (toPoint U) a := by
  rw [← res_comp, toPoint_eq (f ≫ toPoint V)]

theorem res_toPoint_injective (F : Sh) (U : Stage) : Function.Injective (res F (toPoint U)) := by
  intro a b h
  obtain ⟨u⟩ := (inferInstance : Nonempty U.X)
  have := congrArg (res F (pointAt u)) h
  rwa [res_toPoint_comp, res_toPoint_comp, toPoint_point, res_id, res_id] at this

theorem trivFor_point (F : Sh) : TrivFor F point := by
  intro a
  exact ⟨a, by rw [toPoint_point, res_id]⟩

/-- Triviality transfers along a map with a section-like surjectivity on `F`. -/
theorem trivFor_of_surj (F : Sh) {U V : Stage} (f : U ⟶ V) (hf : Function.Surjective (res F f))
    (hV : TrivFor F V) : TrivFor F U := by
  intro s
  obtain ⟨t, rfl⟩ := hf s
  obtain ⟨a, rfl⟩ := hV t
  exact ⟨a, (res_toPoint_comp F f a).symm⟩

theorem triv_of_iso {U V : Stage} (e : U ≅ V) (hV : Triv V) : Triv U := by
  intro F hF
  refine trivFor_of_surj F e.hom (fun s => ⟨res F e.inv s, ?_⟩) (hV F hF)
  rw [← res_comp, e.hom_inv_id, res_id]

/-- **Contractible stages are trivial.** -/
theorem triv_of_contraction {U : Stage} (u₀ : U.X) (H : C(U.X × ℝ, U.X))
    (h₀ : ∀ u, H (u, 0) = u₀) (h₁ : ∀ u, H (u, 1) = u) : Triv U := by
  intro F hF s
  refine ⟨res F (pointAt u₀) s, ?_⟩
  rw [← res_comp]
  have := res_homotopy' hF (f := toPoint U ≫ pointAt u₀) (g := 𝟙 U) H h₀ h₁ s
  rw [res_id] at this
  exact this

/-! ### Gluing: local triviality is triviality -/

/-- **Gluing.** A section of any sheaf over a stage, which near every point comes from
the point, comes from the point. -/
theorem surj_of_local (F : Sh) (U : Stage)
    (h : ∀ u : U.X, ∃ (O : Set U.X) (hO : IsOpen O) (hc : IsConnected O), u ∈ O ∧
      TrivFor F (opn U O hO hc)) : TrivFor F U := by
  intro s
  choose O hO hc huO hT using h
  -- the point values
  let ℓ : U.X → Sec F point := fun u => res F (pointAt u) s
  -- on `O u` the section comes from `a u`
  choose a ha using fun u => hT u (res F (opnIncl U (O u) (hO u) (hc u)) s)
  have hconst : ∀ u (u' : U.X), u' ∈ O u → ℓ u' = a u := by
    intro u u' hu'
    let p : (opn U (O u) (hO u) (hc u)).X := ⟨u'.1, u', hu', rfl⟩
    have e : pointAt p ≫ opnIncl U (O u) (hO u) (hc u) = pointAt u' := hom_ext fun _ => rfl
    change res F (pointAt u') s = a u
    rw [← e, res_comp, ← ha u, res_toPoint_comp, toPoint_point, res_id]
  have hlc : IsLocallyConstant ℓ := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro u
    refine isOpen_iff_mem_nhds.mpr fun u' hu' => ?_
    refine Filter.mem_of_superset ((hO u').mem_nhds (huO u')) fun u'' hu'' => ?_
    change ℓ u'' = ℓ u
    rw [hconst u' u'' hu'', ← hconst u' u' (huO u')]
    exact hu'
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U.X)
  refine ⟨ℓ u₀, ?_⟩
  let S : Sieve U := {
    arrows := fun Z k => res F k (res F (toPoint U) (ℓ u₀)) = res F k s
    downward_closed := fun {_ _ k} hk k' => by rw [res_comp, hk, ← res_comp] }
  refine sec_ext F (R := S) ?_ fun Z k hk => hk
  intro u
  refine ⟨_, opnIncl U (O u) (hO u) (hc u), ?_, isH_opnIncl _ _ _ _, ?_⟩
  · change res F _ (res F (toPoint U) (ℓ u₀)) = res F _ s
    rw [res_toPoint_comp, ← ha u, hlc.apply_eq_of_preconnectedSpace u₀ u, hconst u u (huO u)]
  · rw [range_opnIncl]; exact huO u

theorem triv_of_local (U : Stage)
    (h : ∀ u : U.X, ∃ (O : Set U.X) (hO : IsOpen O) (hc : IsConnected O), u ∈ O ∧
      Triv (opn U O hO hc)) : Triv U := by
  intro F hF
  apply surj_of_local F U
  intro u
  obtain ⟨O, hO, hc, hu, hT⟩ := h u
  exact ⟨O, hO, hc, hu, hT F hF⟩

/-! ### Descent along covering maps with homotopic kernel pairs -/

theorem generate_singleton_iff {W Z : Stage} (π : W ⟶ Z) {Y : Stage} (k : Y ⟶ Z) :
    Sieve.generate (Presieve.singleton π) k ↔ ∃ g : Y ⟶ W, g ≫ π = k := by
  constructor
  · rintro ⟨_, g, _, ⟨⟩, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, g, π, Presieve.singleton.mk, rfl⟩

/-- **Descent.** If `π` generates a covering sieve and `F` equalizes its kernel pair
on a section `s`, then `s` comes from the base. -/
theorem descent {N W : Stage} (π : N ⟶ W) (hπ : Sieve.generate (Presieve.singleton π) ∈ topology W)
    (F : Sh) (s : Sec F N)
    (hcomp : ∀ ⦃Z : Stage⦄ (a b : Z ⟶ N), a ≫ π = b ≫ π → res F a s = res F b s) :
    ∃ t, res F π t = s := by
  have hgen := fun {Y : Stage} (k : Y ⟶ W) => generate_singleton_iff π k
  choose g hg using fun {Y : Stage} (k : Y ⟶ W) (hk : Sieve.generate (Presieve.singleton π) k) =>
    (hgen k).mp hk
  let x : ∀ ⦃Y⦄ (k : Y ⟶ W), Sieve.generate (Presieve.singleton π) k → Sec F Y :=
    fun Y k hk => res F (g k hk) s
  have hx : ∀ ⦃W₁ W₂ Z : Stage⦄ (c₁ : Z ⟶ W₁) (c₂ : Z ⟶ W₂) ⦃k₁ : W₁ ⟶ W⦄ ⦃k₂ : W₂ ⟶ W⦄
      (h₁ : Sieve.generate (Presieve.singleton π) k₁) (h₂ : Sieve.generate (Presieve.singleton π) k₂),
      c₁ ≫ k₁ = c₂ ≫ k₂ → res F c₁ (x k₁ h₁) = res F c₂ (x k₂ h₂) := by
    intro W₁ W₂ Z c₁ c₂ k₁ k₂ h₁ h₂ he
    change res F c₁ (res F (g k₁ h₁) s) = res F c₂ (res F (g k₂ h₂) s)
    rw [← res_comp, ← res_comp]
    apply hcomp
    rw [Category.assoc, Category.assoc, hg, hg, he]
  obtain ⟨t, ht⟩ := sec_glue F hπ x hx
  have hπmem : Sieve.generate (Presieve.singleton π) π := (hgen π).mpr ⟨𝟙 N, Category.id_comp _⟩
  refine ⟨t, ?_⟩
  rw [ht π hπmem]
  change res F (g π hπmem) s = s
  have := hcomp (g π hπmem) (𝟙 N) (by rw [hg, Category.id_comp])
  rw [this, res_id]

/-- A kernel pair of `π` that becomes `ℝ`-homotopic on covering sieves. -/
def HomotopicKernel {N W : Stage} (π : N ⟶ W) : Prop :=
  ∀ ⦃Z : Stage⦄ (a b : Z ⟶ N), a ≫ π = b ≫ π →
    LocAt Z fun Y k => ∃ H : C(Y.X × ℝ, N.X), (∀ y, H (y, 0) = a (k y)) ∧ ∀ y, H (y, 1) = b (k y)

/-- **ℝ-local descent.** -/
theorem surj_of_homotopicKernel {N W : Stage} (π : N ⟶ W)
    (hπ : Sieve.generate (Presieve.singleton π) ∈ topology W) (hk : HomotopicKernel π)
    {F : Sh} (hF : RInv F) : Function.Surjective (res F π) := by
  intro s
  refine descent π hπ F s fun Z a b hab => ?_
  obtain ⟨R, hR, hH⟩ := hk a b hab
  refine sec_ext F hR fun Y k hk' => ?_
  obtain ⟨H, h₀, h₁⟩ := hH k hk'
  rw [← res_comp, ← res_comp]
  exact res_homotopy' hF H h₀ h₁ s

theorem triv_of_homotopicKernel {N W : Stage} (π : N ⟶ W)
    (hπ : Sieve.generate (Presieve.singleton π) ∈ topology W) (hk : HomotopicKernel π)
    (hW : Triv W) : Triv N :=
  fun F hF => trivFor_of_surj F π (surj_of_homotopicKernel π hπ hk hF) (hW F hF)

/-! ### Constant sheaves -/

theorem rinv_disc (K : Type) : RInv (disc.obj K) := fun _ a => ⟨a, rfl⟩

/-! ### Products -/

/-- `h × id_V`. -/
def prodMapId {W W' : Stage} (h : W' ⟶ W) (V : Stage) : prod W' V ⟶ prod W V :=
  lift (fst W' V ≫ h) (snd W' V)

theorem prodMapId_comp {W W' W'' : Stage} (h₁ : W'' ⟶ W') (h₂ : W' ⟶ W) (V : Stage) :
    prodMapId (h₁ ≫ h₂) V = prodMapId h₁ V ≫ prodMapId h₂ V := hom_ext fun _ => rfl

theorem prodMapId_id (W V : Stage) : prodMapId (𝟙 W) V = 𝟙 (prod W V) := hom_ext fun _ => rfl

theorem prodHomeo_prodMapId {W W' : Stage} (h : W' ⟶ W) (V : Stage) (p : (prod W' V).X) :
    prodHomeo W V (prodMapId h V p) = (h (prodHomeo W' V p).1, (prodHomeo W' V p).2) := rfl

theorem isOpenEmbedding_prodMapId {W W' : Stage} {h : W' ⟶ W} (hh : IsOpenEmbedding h)
    (V : Stage) : IsOpenEmbedding (prodMapId h V) := by
  have e : (prodMapId h V : (prod W' V).X → (prod W V).X) =
      (prodHomeo W V).symm ∘ Prod.map h id ∘ prodHomeo W' V := by
    funext p
    apply (prodHomeo W V).injective
    rw [Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply,
      prodHomeo_prodMapId]
    rfl
  rw [e]
  exact (prodHomeo W V).symm.isOpenEmbedding.comp
    ((hh.prodMap IsOpenEmbedding.id).comp (prodHomeo W' V).isOpenEmbedding)

theorem isPbProj_prodMapId {W W' : Stage} {h : W' ⟶ W} (hh : IsPbProj h) (V : Stage) :
    IsPbProj (prodMapId h V) := by
  obtain ⟨g, f, φ, hφ⟩ := hh
  let fst' : C((prod W V).X, W.X) := ContinuousMap.fst.comp (prodHomeo W V : C(_, W.X × V.X))
  let f' : C((prod W V).X, g.Base) := f.comp fst'
  have hmem : ∀ p : (prod W' V).X, ((prodHomeo W V).symm (pbFst f g.map (φ (prodHomeo W' V p).1),
      (prodHomeo W' V p).2), pbSnd f g.map (φ (prodHomeo W' V p).1)) ∈ TopPullback f' g.map := by
    intro p
    change f ((prodHomeo W V ((prodHomeo W V).symm _)).1) = _
    rw [Homeomorph.apply_symm_apply]
    exact (φ (prodHomeo W' V p).1).2
  have hmem' : ∀ q : TopPullback f' g.map,
      ((prodHomeo W V q.1.1).1, q.1.2) ∈ TopPullback f g.map := fun q => q.2
  let φ' : (prod W' V).X ≃ₜ TopPullback f' g.map := {
    toFun := fun p => ⟨_, hmem p⟩
    invFun := fun q => (prodHomeo W' V).symm (φ.symm ⟨_, hmem' q⟩, (prodHomeo W V q.1.1).2)
    left_inv := fun p => by
      apply (prodHomeo W' V).injective
      rw [Homeomorph.apply_symm_apply]
      apply Prod.ext
      · change φ.symm ⟨((prodHomeo W V ((prodHomeo W V).symm _)).1, _), _⟩ = _
        rw [φ.symm_apply_eq]
        apply Subtype.ext
        change ((prodHomeo W V ((prodHomeo W V).symm _)).1, _) = _
        rw [Homeomorph.apply_symm_apply]
        rfl
      · change (prodHomeo W V ((prodHomeo W V).symm _)).2 = _
        rw [Homeomorph.apply_symm_apply]
    right_inv := fun q => by
      apply Subtype.ext
      apply Prod.ext
      · change (prodHomeo W V).symm (pbFst f g.map (φ ((prodHomeo W' V ((prodHomeo W' V).symm
          _)).1)), (prodHomeo W' V ((prodHomeo W' V).symm _)).2) = q.1.1
        simp only [Homeomorph.apply_symm_apply]
        exact (prodHomeo W V).symm_apply_apply q.1.1
      · change pbSnd f g.map (φ ((prodHomeo W' V ((prodHomeo W' V).symm _)).1)) = q.1.2
        simp only [Homeomorph.apply_symm_apply]
        rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact (prodHomeo W V).symm.continuous.comp
          (((pbFst f g.map).continuous.comp (φ.continuous.comp
            (continuous_fst.comp (prodHomeo W' V).continuous))).prodMk
            (continuous_snd.comp (prodHomeo W' V).continuous))
      · exact (pbSnd f g.map).continuous.comp (φ.continuous.comp
          (continuous_fst.comp (prodHomeo W' V).continuous))
    continuous_invFun := by
      apply (prodHomeo W' V).symm.continuous.comp
      apply Continuous.prodMk
      · apply φ.symm.continuous.comp
        apply Continuous.subtype_mk
        exact (continuous_fst.comp ((prodHomeo W V).continuous.comp
          (continuous_fst.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp continuous_subtype_val)
      · exact continuous_snd.comp ((prodHomeo W V).continuous.comp
          (continuous_fst.comp continuous_subtype_val)) }
  refine ⟨g, f', φ', fun p => ?_⟩
  change prodMapId h V p = (prodHomeo W V).symm (pbFst f g.map (φ (prodHomeo W' V p).1),
    (prodHomeo W' V p).2)
  apply (prodHomeo W V).injective
  rw [Homeomorph.apply_symm_apply, prodHomeo_prodMapId, hφ]

theorem IsH.prodMapId {W W' : Stage} {h : W' ⟶ W} (hh : IsH h) (V : Stage) :
    IsH (Stage.prodMapId h V) := by
  induction hh with
  | openEmb h hemb => exact .openEmb _ (isOpenEmbedding_prodMapId hemb V)
  | pbProj h hp => exact .pbProj _ (isPbProj_prodMapId hp V)
  | comp h k _ _ ihh ihk =>
    rw [prodMapId_comp]
    exact .comp _ _ ihh ihk

/-- The sieve on `W × V` of maps factoring through `h × id_V` for `h` in a sieve on `W`. -/
def prodSieve {W : Stage} (R : Sieve W) (V : Stage) : Sieve (prod W V) where
  arrows Y k := ∃ (W' : Stage) (h : W' ⟶ W) (k' : Y ⟶ prod W' V), R h ∧ k' ≫ Stage.prodMapId h V = k
  downward_closed := by
    rintro Y Z k ⟨W', h, k', hR, rfl⟩ g
    exact ⟨W', h, g ≫ k', hR, by rw [Category.assoc]⟩

theorem prodSieve_mem {W : Stage} {R : Sieve W} (hR : R ∈ topology W) (V : Stage) :
    prodSieve R V ∈ topology (prod W V) := by
  intro p
  obtain ⟨W', h, hRh, hH, w', hw'⟩ := (mem_topology.mp hR) (prodHomeo W V p).1
  refine ⟨prod W' V, Stage.prodMapId h V, ⟨W', h, 𝟙 _, hRh, Category.id_comp _⟩,
    hH.prodMapId V, (prodHomeo W' V).symm (w', (prodHomeo W V p).2), ?_⟩
  apply (prodHomeo W V).injective
  rw [prodHomeo_prodMapId, Homeomorph.apply_symm_apply, hw']

theorem lift_fst_snd_eq {Y W V : Stage} (m : Y ⟶ prod W V) : lift (m ≫ fst W V) (m ≫ snd W V) = m :=
  prod_hom_ext (by rw [fst_lift]) (by rw [snd_lift])

/-- The exponential sheaf `F^{yV}`, concretely `W ↦ F(W × V)`. -/
def expSheaf (F : Sh) (V : Stage) : Sh where
  obj := {
    obj := fun W => Sec F (prod W.unop V)
    map := fun f => ↾res F (Stage.prodMapId f.unop V)
    map_id := fun W => by
      ext s
      exact (congrArg (fun m => res F m s) (prodMapId_id _ V)).trans (res_id F s)
    map_comp := fun f g => by
      ext s
      exact (congrArg (fun m => res F m s) (prodMapId_comp g.unop f.unop V)).trans
        (res_comp F _ _ s) }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro W R hR x hx
    -- compatibility in the form needed on the product sieve
    have key : ∀ {Y W₁ W₂ : Stage} (h₁ : W₁ ⟶ W) (h₂ : W₂ ⟶ W) (hh₁ : R h₁) (hh₂ : R h₂)
        (m₁ : Y ⟶ prod W₁ V) (m₂ : Y ⟶ prod W₂ V),
        m₁ ≫ Stage.prodMapId h₁ V = m₂ ≫ Stage.prodMapId h₂ V →
          res F m₁ (x h₁ hh₁) = res F m₂ (x h₂ hh₂) := by
      intro Y W₁ W₂ h₁ h₂ hh₁ hh₂ m₁ m₂ he
      have hfst : (m₁ ≫ fst W₁ V) ≫ h₁ = (m₂ ≫ fst W₂ V) ≫ h₂ := by
        have := congrArg (fun m => m ≫ fst W V) he
        simpa [Stage.prodMapId, Category.assoc] using this
      have hsnd : m₁ ≫ snd W₁ V = m₂ ≫ snd W₂ V := by
        have := congrArg (fun m => m ≫ snd W V) he
        simpa [Stage.prodMapId, Category.assoc] using this
      have hc := hx (m₁ ≫ fst W₁ V) (m₂ ≫ fst W₂ V) hh₁ hh₂ hfst
      have hc' : res F (Stage.prodMapId (m₁ ≫ fst W₁ V) V) (x h₁ hh₁) =
          res F (Stage.prodMapId (m₂ ≫ fst W₂ V) V) (x h₂ hh₂) := hc
      let σ : Y ⟶ prod Y V := lift (𝟙 Y) (m₁ ≫ snd W₁ V)
      have e₁ : σ ≫ Stage.prodMapId (m₁ ≫ fst W₁ V) V = m₁ := hom_ext fun _ => rfl
      have e₂ : σ ≫ Stage.prodMapId (m₂ ≫ fst W₂ V) V = m₂ := by
        apply hom_ext
        intro y
        have hy : snd W₁ V (m₁ y) = snd W₂ V (m₂ y) := congrArg (fun m => m y) hsnd
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact congrArg Subtype.val hy
      rw [← e₁, ← e₂, res_comp, res_comp, hc']
    choose W' h k' hRh hk using fun {Y : Stage} (k : Y ⟶ prod W V) (hk : prodSieve R V k) => hk
    let y : ∀ ⦃Y⦄ (k : Y ⟶ prod W V), prodSieve R V k → Sec F Y :=
      fun Y k hk => res F (k' k hk) (x (h k hk) (hRh k hk))
    have hy : ∀ ⦃W₁ W₂ Z : Stage⦄ (g₁ : Z ⟶ W₁) (g₂ : Z ⟶ W₂) ⦃k₁ : W₁ ⟶ prod W V⦄
        ⦃k₂ : W₂ ⟶ prod W V⦄ (h₁ : prodSieve R V k₁) (h₂ : prodSieve R V k₂),
        g₁ ≫ k₁ = g₂ ≫ k₂ → res F g₁ (y k₁ h₁) = res F g₂ (y k₂ h₂) := by
      intro W₁ W₂ Z g₁ g₂ k₁ k₂ h₁ h₂ he
      change res F g₁ (res F (k' k₁ h₁) _) = res F g₂ (res F (k' k₂ h₂) _)
      rw [← res_comp, ← res_comp]
      apply key
      rw [Category.assoc, Category.assoc, hk, hk, he]
    obtain ⟨t, ht⟩ := sec_glue F (prodSieve_mem hR V) y hy
    have hmem : ∀ {W₀ : Stage} (h₀ : W₀ ⟶ W) (hh₀ : R h₀),
        prodSieve R V (Stage.prodMapId h₀ V) := fun h₀ hh₀ => ⟨_, h₀, 𝟙 _, hh₀, Category.id_comp _⟩
    have hval : ∀ {W₀ : Stage} (h₀ : W₀ ⟶ W) (hh₀ : R h₀),
        res F (Stage.prodMapId h₀ V) t = x h₀ hh₀ := by
      intro W₀ h₀ hh₀
      rw [ht _ (hmem h₀ hh₀)]
      change res F (k' _ (hmem h₀ hh₀)) _ = x h₀ hh₀
      have := key (h _ (hmem h₀ hh₀)) h₀ (hRh _ (hmem h₀ hh₀)) hh₀ (k' _ (hmem h₀ hh₀)) (𝟙 _)
        (by rw [hk, Category.id_comp])
      rw [this, res_id]
    refine ⟨t, fun W₀ h₀ hh₀ => hval h₀ hh₀, fun t' ht' => ?_⟩
    refine sec_ext F (prodSieve_mem hR V) fun Y k hkk => ?_
    obtain ⟨W₁, h₁, k₁, hh₁, rfl⟩ := hkk
    rw [res_comp, res_comp]
    congr 1
    exact (ht' h₁ hh₁).trans (hval h₁ hh₁).symm

/-- The exponential of an ℝ-invariant sheaf is ℝ-invariant. -/
theorem rinv_expSheaf {F : Sh} (hF : RInv F) (V : Stage) : RInv (expSheaf F V) := by
  intro W s₀
  let s : Sec F (prod (prod W real) V) := s₀
  -- `(W × ℝ) × V ≅ (W × V) × ℝ`, compatibly with the projections
  let σ : prod (prod W real) V ⟶ prod (prod W V) real :=
    lift (lift (fst _ V ≫ fst W real) (snd _ V)) (fst _ V ≫ snd W real)
  let τ : prod (prod W V) real ⟶ prod (prod W real) V :=
    lift (lift (fst _ real ≫ fst W V) (snd _ real)) (fst _ real ≫ snd W V)
  have hστ : σ ≫ τ = 𝟙 _ := hom_ext fun _ => rfl
  have hσ : σ ≫ fst (prod W V) real = Stage.prodMapId (fst W real) V := hom_ext fun _ => rfl
  obtain ⟨t, ht⟩ := hF (prod W V) (res F τ s)
  refine ⟨t, ?_⟩
  change res F (Stage.prodMapId (fst W real) V) t = s
  rw [← hσ, res_comp, ht, ← res_comp, hστ, res_id]

/-- **Products of trivial stages are trivial** (through the exponential sheaf). -/
theorem triv_prod {U V : Stage} (hU : Triv U) (hV : Triv V) : Triv (prod U V) := by
  intro F hF s
  obtain ⟨t, ht⟩ := hU (expSheaf F V) (rinv_expSheaf hF V) s
  let t' : Sec F (prod point V) := t
  have ht' : res F (Stage.prodMapId (toPoint U) V) t' = s := ht
  let e : V ⟶ prod point V := lift (toPoint V) (𝟙 V)
  have he : snd point V ≫ e = 𝟙 _ :=
    hom_ext fun p => Subtype.ext (Prod.ext (Subsingleton.elim (α := PUnit) _ _) rfl)
  obtain ⟨a, ha⟩ := hV F hF (res F e t')
  refine ⟨a, ?_⟩
  have h1 : t' = res F (toPoint (prod point V)) a := by
    rw [← res_toPoint_comp F (snd point V), ha, ← res_comp, he, res_id]
  rw [← ht', h1, res_toPoint_comp]

/-! ### Helpers -/

/-- An isomorphism of stages from a homeomorphism. -/
def isoOfHomeo {U V : Stage} (e : U.X ≃ₜ V.X) : U ≅ V where
  hom := ofHom e
  inv := ofHom e.symm
  hom_inv_id := hom_ext fun x => e.symm_apply_apply x
  inv_hom_id := hom_ext fun x => e.apply_symm_apply x

theorem triv_of_homeo {U V : Stage} (e : U.X ≃ₜ V.X) (hV : Triv V) : Triv U :=
  triv_of_iso (isoOfHomeo e) hV

/-- A surjective `H`-arrow generates a covering sieve. -/
theorem generate_mem_of_isH {N W : Stage} {π : N ⟶ W} (hH : IsH π)
    (hs : Function.Surjective π) : Sieve.generate (Presieve.singleton π) ∈ topology W := by
  intro w
  obtain ⟨n, hn⟩ := hs w
  exact ⟨N, π, (generate_singleton_iff π π).mpr ⟨𝟙 N, Category.id_comp _⟩, hH, n, hn⟩

/-- A property of maps holding for everything factoring through a covering map holds
on a covering sieve. -/
theorem locAt_of_generate {Z Z' : Stage} {p : Z' ⟶ Z}
    (hp : Sieve.generate (Presieve.singleton p) ∈ topology Z) {P : ∀ Y : Stage, (Y ⟶ Z) → Prop}
    (h : ∀ ⦃Y⦄ (k' : Y ⟶ Z'), P Y (k' ≫ p)) : LocAt Z P := by
  refine ⟨_, hp, fun Y k hk => ?_⟩
  obtain ⟨k', rfl⟩ := (generate_singleton_iff p k).mp hk
  exact h k'

/-- Retracts of trivial stages are trivial (for ℝ-homotopic retractions). -/
theorem trivFor_of_retract (F : Sh) {U T : Stage} (r : U ⟶ T) (i : T ⟶ U)
    (h : ∀ s : Sec F U, res F (r ≫ i) s = s) (hT : TrivFor F T) : TrivFor F U := by
  intro s
  obtain ⟨a, ha⟩ := hT (res F i s)
  refine ⟨a, ?_⟩
  rw [← res_toPoint_comp F r, ha, ← res_comp, h]

/-- ℝ-invariance transfers along isomorphisms of sheaves. -/
theorem rinv_of_iso {F G : Sh} (e : F ≅ G) (hF : RInv F) : RInv G := by
  intro W s
  obtain ⟨t, ht⟩ := hF W (e.inv.hom.app _ s)
  refine ⟨e.hom.hom.app _ t, ?_⟩
  rw [← res_hom, ht]
  change (e.inv ≫ e.hom).hom.app _ s = s
  rw [e.inv_hom_id]
  rfl

end Stage

end RealContinuity
