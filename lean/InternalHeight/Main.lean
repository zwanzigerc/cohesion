import InternalHeight.Comparison
import InternalHeight.TwoValued

/-!
# The Agda hypotheses of the continuity refutation, in the continuity model

The readings of the hypotheses of Agda's `FiniteHeightContinuity` (with `RealPathQuotient`'s
`Q` and `q[ m ]`) in the ordinary continuity countermodel `E = Sh(Stage, topology)`:

* **`Finite-Height`**: for every sheaf `X` and all `x, y ∈ Γ X`, `θ_X x = θ_X y` implies
  `η^m x = η^m y` in `Γ(Q_R^m X)` for some `m` (`finiteHeight`).
* **The crisp tower with equal zero-shapes**: `B_n = y(tower n)` with the points `b_n`, `t_n`
  of the countermodel; `θ b_n = θ t_n`, since `Π` of a representable is a singleton
  (`tower_theta_eq`).
* **Unbounded depth**: for every `k` there is `n` with `η^k b_n ≠ η^k t_n` in `Γ(Q_R^k yB_n)`
  (`unboundedDepth`); the internal negation is valid, since the equality subterminal is `⊥`
  (`tower_neg_valid`).
* **Crisp countable choice**, at set level: if every `B_n → 1` is epi, so is `∏ B_n → 1`
  (`countableChoice`). The Agda refutation also applies choice to identity types of shapes;
  that use has no (1,1) reading, and the zero-shape comparison refuted here needs none.
* **Two-valuedness** of `Sub(1)` (`subterminal_eq_bot_or_top`).
-/

noncomputable section

open Set Topology CategoryTheory Limits Opposite MonoidalCategory RealContinuity
  RealContinuity.Stage

namespace InternalHeight

attribute [-instance] CategoryTheory.ObjectProperty.fullMonoidalSubcategory

/-! ### The tower has equal zero-shapes -/

/-- `b_n` and `t_n` as sections at the point. -/
theorem gptOf_pointAt {U : Stage} (u : U.X) :
    gptOf (X := ysh.obj U) (pointAt u) = gpt u := by
  rw [gptOf, secMap_ysh, gpt]

/-- **`θ b_n = θ t_n`**: `Π` of a representable is a singleton. -/
theorem tower_theta_eq (n : ℕ) :
    precohesive.theta.app (ysh.obj (towerB n)) (pointAt (bPt n)) =
      precohesive.theta.app (ysh.obj (towerB n)) (pointAt (tPt n)) := by
  rw [precohesive_theta_app]
  exact @Subsingleton.elim _ (pieces_ysh_subsingleton (towerB n)) _ _

/-- Unbounded depth, for sections at the point. -/
theorem unboundedDepth_sec (k : ℕ) :
    ∃ n, (etaIt k (ysh.obj (towerB n))).hom.app (op point) (pointAt (bPt n)) ≠
      (etaIt k (ysh.obj (towerB n))).hom.app (op point) (pointAt (tPt n)) := by
  obtain ⟨n, hn⟩ := unboundedDepth k
  refine ⟨n, fun h => hn ?_⟩
  change gpt (bPt n) ≫ _ = gpt (tPt n) ≫ _
  rw [← gptOf_pointAt, ← gptOf_pointAt, gptOf_comp, gptOf_comp, h]

/-! ### Internal negations -/

/-- The subterminal `[f = g]` of two global points. -/
def eqSub {Y : Sh} (f g : 𝟙_ Sh ⟶ Y) : Subobject (𝟙_ Sh) := Subobject.mk (equalizer.ι f g)

/-- **Distinct global points have empty equality subterminal**: a section at any stage
restricts along a point of that stage to a global one. -/
theorem eqSub_eq_bot {Y : Sh} {f g : 𝟙_ Sh ⟶ Y} (h : f ≠ g) : eqSub f g = ⊥ := by
  refine (eq_bot_iff_smem _).mpr fun V s hs => h ?_
  rw [← factors_iff_smem, eqSub, Subobject.mk_factors_iff] at hs
  obtain ⟨k₀, -⟩ := hs
  let k : ysh.obj V ⟶ equalizer f g := k₀
  obtain ⟨v⟩ := (inferInstance : Nonempty V.X)
  have h1 : gpt v ≫ k ≫ equalizer.ι f g = 𝟙 _ := CartesianMonoidalCategory.toUnit_unique _ _
  calc f = (gpt v ≫ k ≫ equalizer.ι f g) ≫ f := by rw [h1, Category.id_comp]
    _ = (gpt v ≫ k ≫ equalizer.ι f g) ≫ g := by
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, equalizer.condition]
    _ = g := by rw [h1, Category.id_comp]

/-- Internal negation. -/
abbrev neg {F : Sh} (S : Subobject F) : Subobject F := ToposPort.ClassifierLogic.implication S ⊥

theorem neg_bot_eq_top {F : Sh} : neg (⊥ : Subobject F) = ⊤ :=
  (eq_top_iff_smem _).mpr fun _ _ => (smem_implication _ _ _).mpr fun _ _ h => h

/-- **The internal negation of the tower equalities is valid**: `¬[η^k b_n = η^k t_n] = ⊤`
for `1 ≤ n` and `k ≤ n + 1`. -/
theorem tower_neg_valid (n : ℕ) (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n + 1) :
    neg (eqSub (bGl n ≫ etaIt k (ysh.obj (towerB n))) (tGl n ≫ etaIt k (ysh.obj (towerB n)))) =
      ⊤ := by
  rw [eqSub_eq_bot (tower_sep n hn hk), neg_bot_eq_top]

/-- **Unbounded depth, with the internal negation**: for every `k`, with `n = k + 1`. -/
theorem unboundedDepth_both (k : ℕ) :
    ∃ n, (etaIt k (ysh.obj (towerB n))).hom.app (op point) (pointAt (bPt n)) ≠
      (etaIt k (ysh.obj (towerB n))).hom.app (op point) (pointAt (tPt n)) ∧
      neg (eqSub (bGl n ≫ etaIt k (ysh.obj (towerB n))) (tGl n ≫ etaIt k (ysh.obj (towerB n))))
        = ⊤ := by
  refine ⟨k + 1, fun h => tower_sep (k + 1) (Nat.le_add_left 1 k) (m := k) (by omega) ?_,
    tower_neg_valid (k + 1) (Nat.le_add_left 1 k) (k := k) (by omega)⟩
  change gpt (bPt (k + 1)) ≫ _ = gpt (tPt (k + 1)) ≫ _
  rw [← gptOf_pointAt, ← gptOf_pointAt, gptOf_comp, gptOf_comp, h]

/-! ### Countable choice, at set level -/

/-- An inhabited sheaf (its map to `1` is epi) has a global section. -/
theorem nonempty_points_of_epi {F : Sh} (h : Epi (CartesianMonoidalCategory.toUnit F)) :
    Nonempty (Sec F point) := by
  have hls := (Sheaf.isLocallySurjective_iff_epi (CartesianMonoidalCategory.toUnit F)).mpr h
  let s : (𝟙_ Sh).obj.obj (op point) := PUnit.unit
  have hR := Presheaf.imageSieve_mem topology (CartesianMonoidalCategory.toUnit F).hom
    (U := op point) s
  obtain ⟨t, -⟩ := point_cover hR
  exact ⟨t⟩

/-- **Set-level crisp countable choice**: if every `B_i → 1` is epi, so is `∏ B_i → 1`
(any index set). The global points of the factors are chosen externally. -/
theorem countableChoice {ι : Type} (B : ι → Sh)
    (h : ∀ i, Epi (CartesianMonoidalCategory.toUnit (B i))) :
    Epi (CartesianMonoidalCategory.toUnit (∏ᶜ B)) := by
  choose b _ using fun i => (⟨Classical.choice (nonempty_points_of_epi (h i)), trivial⟩ :
    ∃ _ : Sec (B i) point, True)
  let g : 𝟙_ Sh ⟶ ∏ᶜ B := Pi.lift fun i => gptOf (b i)
  have hg : g ≫ CartesianMonoidalCategory.toUnit (∏ᶜ B) = 𝟙 _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have : IsSplitEpi (CartesianMonoidalCategory.toUnit (∏ᶜ B)) := IsSplitEpi.mk' ⟨g, hg⟩
  infer_instance

/-! ### The main theorem -/

/-- **The readings of the hypotheses of the Agda continuity refutation in the continuity
model.** -/
theorem main :
    -- two-valuedness of `Sub(1)`, and sheaves without global points are initial
    (∀ S : Subobject (𝟙_ Sh), S = ⊥ ∨ S = ⊤) ∧
    (∀ F : Sh, IsEmpty (Sec F point) → Nonempty (IsInitial F)) ∧
    -- `Finite-Height`, for every sheaf
    (∀ (X : Sh) (x y : Sec X point), precohesive.theta.app X x = precohesive.theta.app X y →
      ∃ m : ℕ, (etaIt m X).hom.app (op point) x = (etaIt m X).hom.app (op point) y) ∧
    -- the crisp tower `B_n = y(tower n)` has equal zero-shapes
    (∀ n, precohesive.theta.app (ysh.obj (towerB n)) (pointAt (bPt n)) =
      precohesive.theta.app (ysh.obj (towerB n)) (pointAt (tPt n))) ∧
    -- unbounded depth, with valid internal negation
    (∀ k, ∃ n, (etaIt k (ysh.obj (towerB n))).hom.app (op point) (pointAt (bPt n)) ≠
      (etaIt k (ysh.obj (towerB n))).hom.app (op point) (pointAt (tPt n)) ∧
      neg (eqSub (bGl n ≫ etaIt k (ysh.obj (towerB n))) (tGl n ≫ etaIt k (ysh.obj (towerB n))))
        = ⊤) ∧
    -- explicitly: `b_n`, `t_n` stay apart up to height `n + 1`
    (∀ n, 1 ≤ n → ∀ k, k ≤ n + 1 →
      neg (eqSub (bGl n ≫ etaIt k (ysh.obj (towerB n))) (tGl n ≫ etaIt k (ysh.obj (towerB n))))
        = ⊤) ∧
    -- set-level crisp countable choice
    (∀ B : ℕ → Sh, (∀ n, Epi (CartesianMonoidalCategory.toUnit (B n))) →
      Epi (CartesianMonoidalCategory.toUnit (∏ᶜ B))) :=
  ⟨subterminal_eq_bot_or_top, fun F h => ⟨isInitial_of_isEmpty_points F h⟩, finiteHeight,
    tower_theta_eq, unboundedDepth_both, fun n hn _ hk => tower_neg_valid n hn hk,
    fun B => countableChoice B⟩

end InternalHeight
