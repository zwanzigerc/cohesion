import PointlessEnd.Subobjects

/-!
# The order of the internal Dedekind reals

Following TypeTopology's `DedekindReals.Order`, for `r` in the internal cut object `R_D`:

* `0 < r` is `∃ q : Δℚ, 0 < q ∧ q ∈ L_r` (`ltZero`): there is a rational in the upper cut of
  `0` and the lower cut of `r`;
* `r ≤ 0` is `∀ q : Δℚ, q ∈ L_r → q < 0` (`leZero`): lower-cut inclusion.

Both are built with the internal connectives (`Subobject.exists`, `Cuts.forallAlong`,
Heyting implication, meets) on the lower-cut membership relation `q ∈ L_r` of the cut object.
Through `R_D ≅ yℝ`, a section `a` of `R_D` at a chart `W` is a locale map `g : W → ℝ`, and:

* `a ∈ (0 < ·)` iff `g^*(0, ∞) = ⊤` (`smem_ltZero`);
* `a ∈ (· ≤ 0)` iff for every restriction `k` and rational `q`, `(k ≫ g)^*(q, ∞) = ⊤`
  forces `q < 0` (`smem_leZero`).
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory RealContinuity

namespace PointlessEnd

namespace Chart

/-! ### Lower-cut membership -/

/-- `q ∈ L_r` on `Q × R_D`. -/
def memL : Subobject (Qs ⊗ RD) :=
  (Subobject.pullback (Qs ◁ (Cuts.cutObject ltQ).arrow)).obj (Cuts.univL Qs)

theorem rdCutEquiv_eq {W : Chart} (a : Sec RD W) : rdCutEquiv W a = cutOfHom (rdHomEquiv W a) := by
  change rdCutEquiv W a = (cutEquiv W).symm ((cutEquiv W) (rdCutEquiv W a))
  rw [Equiv.symm_apply_apply]

theorem Lc_arrow {W : Chart} (a : Sec RD W) :
    Lc ((Cuts.cutObject ltQ).arrow.hom.app (op W) a) = lowerSub (rdHomEquiv W a) := by
  have h := rdCutEquiv_val a
  rw [rdCutEquiv_eq] at h
  exact (congrArg Prod.fst h).symm

theorem smem_memL {W : Chart} (q : ℚ) (a : Sec RD W) :
    smem memL W (qg q a) ↔ (rdHomEquiv W a) (oIoi q) = ⊤ := by
  rw [memL, smem_pullback]
  change smem (Cuts.univL Qs) W (qg q ((Cuts.cutObject ltQ).arrow.hom.app (op W) a)) ↔ _
  have h1 := smem_Lc ((Cuts.cutObject ltQ).arrow.hom.app (op W) a) q (𝟙 W)
  rw [res_id] at h1
  rw [← h1, Lc_arrow, smem_lowerSub, Category.id_comp]

/-! ### Rational comparisons with `0` -/

/-- `0 < q`, on `Q × R_D`. -/
def posQ : Subobject (Qs ⊗ RD) :=
  ofPred (fun _ p => (0 : ℚ) < toQ p.1)
    ⟨fun _ _ _ _ h => h, fun V p ⟨R, hR, h⟩ => by
      obtain ⟨W, f, hf⟩ := cover_nonempty hR
      exact h f hf⟩

/-- `q < 0`, on `Q × R_D`. -/
def negQ : Subobject (Qs ⊗ RD) :=
  ofPred (fun _ p => toQ p.1 < (0 : ℚ))
    ⟨fun _ _ _ _ h => h, fun V p ⟨R, hR, h⟩ => by
      obtain ⟨W, f, hf⟩ := cover_nonempty hR
      exact h f hf⟩

theorem smem_posQ {W : Chart} (q : ℚ) (a : Sec RD W) :
    smem posQ W (qg q a) ↔ (0 : ℚ) < q := smem_ofPred _

theorem smem_negQ {W : Chart} (q : ℚ) (a : Sec RD W) :
    smem negQ W (qg q a) ↔ q < 0 := smem_ofPred _

/-! ### The internal order -/

/-- **`0 < r`**: `∃ q, 0 < q ∧ q ∈ L_r`. -/
def ltZero : Subobject RD :=
  (Subobject.exists (SemiCartesianMonoidalCategory.snd Qs RD)).obj (posQ ⊓ memL)

/-- **`r ≤ 0`**: `∀ q, q ∈ L_r → q < 0`. -/
def leZero : Subobject RD :=
  Cuts.forallAlong (SemiCartesianMonoidalCategory.snd Qs RD)
    (ToposPort.ClassifierLogic.implication memL negQ)

theorem liftPred_snd (Z : Subobject (Qs ⊗ RD)) {W : Chart} (a : Sec RD W) :
    liftPred (SemiCartesianMonoidalCategory.snd Qs RD) Z W a ↔
      ∃ q : ℚ, smem Z W (qg q a) := by
  constructor
  · rintro ⟨⟨q, a'⟩, hu, hue⟩
    change a' = a at hue
    subst hue
    exact ⟨q, hu⟩
  · rintro ⟨q, hq⟩
    exact ⟨(q, a), hq, rfl⟩

/-- **Sections of `0 < r`.** -/
theorem smem_ltZero {W : Chart} (a : Sec RD W) :
    smem ltZero W a ↔ (rdHomEquiv W a) (oIoi 0) = ⊤ := by
  set g := rdHomEquiv W a with hg
  rw [ltZero, smem_exists]
  have key : ∀ ⦃W'⦄ (k : W' ⟶ W), liftPred (SemiCartesianMonoidalCategory.snd Qs RD)
      (posQ ⊓ memL) W' (res RD k a) ↔ ∃ q : ℚ, 0 < q ∧ (k ≫ g) (oIoi q) = ⊤ := by
    intro W' k
    rw [liftPred_snd]
    refine exists_congr fun q => ?_
    rw [smem_inf, smem_posQ, smem_memL, rdHomEquiv_res]
  constructor
  · rintro ⟨R, hR, hP⟩
    refine eq_top_of_locAt ⟨R, hR, fun W' k hk => ?_⟩
    obtain ⟨q, hq, hk'⟩ := (key k).mp (hP k hk)
    rw [comp_apply] at hk'
    refine top_unique (hk'.symm.le.trans (hom_mono k (hom_mono g ?_)))
    intro x (hx : (q : ℝ) < x)
    exact (show (0 : ℝ) < x from lt_trans (by exact_mod_cast hq) hx)
  · intro h
    have hcov : ⨆ (q : {q : ℚ // 0 < q}), g (oIoi (q : ℚ)) = ⊤ := by
      rw [← h]
      have := (cutOf g).roundedL 0
      change g (oIoi ((0 : ℚ) : ℝ)) = ⨆ (r : ℚ) (_ : 0 < r), g (oIoi r) at this
      rw [Rat.cast_zero] at this
      rw [this, iSup_subtype']
    obtain ⟨R, hR, hP⟩ := locAt_of_cover (P := fun W' k => ∃ q : ℚ, 0 < q ∧ (k ≫ g) (oIoi q) = ⊤)
      (fun W₁ W₂ k h ⟨q, hq, hh⟩ => ⟨q, hq, by rw [Category.assoc, comp_apply, hh, map_top]⟩)
      (fun q : {q : ℚ // 0 < q} => g (oIoi (q : ℚ))) hcov fun q W' m hm => ⟨q, q.2, hm⟩
    exact ⟨R, hR, fun W' k hk => (key k).mpr (hP k hk)⟩

/-- **Sections of `r ≤ 0`.** -/
theorem smem_leZero {W : Chart} (a : Sec RD W) :
    smem leZero W a ↔
      ∀ ⦃W'⦄ (k : W' ⟶ W) (q : ℚ), (k ≫ rdHomEquiv W a) (oIoi q) = ⊤ → q < 0 := by
  rw [leZero, smem_forall]
  constructor
  · intro H W' k q hq
    have := H k (qg q (res RD k a)) rfl
    rw [smem_implication] at this
    have h2 := this (𝟙 W')
    rw [res_id] at h2
    have h3 := h2 ((smem_memL q _).mpr (by rw [rdHomEquiv_res]; exact hq))
    exact (smem_negQ q _).mp h3
  · intro H W' k t ht
    obtain ⟨q, a'⟩ := t
    change a' = res RD k a at ht
    subst ht
    change smem (ToposPort.ClassifierLogic.implication memL negQ) W' (qg (toQ q) (res RD k a))
    rw [smem_implication]
    intro W'' k' hm
    change smem memL W'' (qg (toQ q) (res RD k' (res RD k a))) at hm
    change smem negQ W'' (qg (toQ q) (res RD k' (res RD k a)))
    rw [smem_memL, ← res_comp, rdHomEquiv_res] at hm
    rw [smem_negQ]
    exact H (k' ≫ k) (toQ q) hm

/-! ### Sections of `R_D` named by locale maps -/

theorem rdHomEquiv_inv {W : Chart} (h : W ⟶ real) :
    rdHomEquiv W (rdIso.inv.hom.app (op W) h) = h := by
  rw [← rdIso_hom_app]
  have := congrArg (fun φ : ysh.obj real ⟶ ysh.obj real => φ.hom.app (op W) h) rdIso.inv_hom_id
  exact this

end Chart

end PointlessEnd
