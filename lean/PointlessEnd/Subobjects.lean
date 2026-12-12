import PointlessEnd.RFlat

/-!
# Subobjects in the chart topos: opens, points, two-valuedness, crisp excluded middle

* **Open subobjects.** An open `a` of a chart `U` defines the subobject
  `openSub a ⊆ yU`, of the maps `f` with `f^* a = ⊤`. It is a local predicate (by the chart
  basis), and `openSub` preserves `⊤`, `⊥`, finite meets and arbitrary joins and reflects the
  order (`openSub_le_iff`). Pulling back along `y g` is `g^*`.
* **Representable charts are connected objects**: a complemented subobject of `yU` is `⊥`
  or `⊤` (`eq_bot_or_eq_top_of_compl`).
* **Points detect.** A nonzero subobject has a section at a chart, hence (restricting along a
  point of the chart) a global section (`exists_global_of_ne_bot`).
* **Two-valuedness.** Every subterminal is `⊥` or `⊤` (`subterminal_eq_bot_or_top`), and a
  sheaf without global sections is initial (`isInitial_of_isEmpty_points`). The topos is
  not Boolean: the collar of `L_⊤` is a dense proper subobject (`Witness`).
* **Crisp excluded middle.** Every subobject of a constant sheaf `ΔK` is `Δ` of a subset of
  `K` (`subobject_disc_eq`), so it is complemented: `S ⊔ ¬S = ⊤` (`crisp_em`).
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory RealContinuity

namespace PointlessEnd

namespace Chart

/-- Negation in a subobject lattice: `S ⇒ ⊥`. -/
abbrev neg {F : Sh} (S : Subobject F) : Subobject F := ToposPort.ClassifierLogic.implication S ⊥

theorem smem_neg {F : Sh} (S : Subobject F) {V : Chart} (s : Sec F V) :
    smem (neg S) V s ↔ ∀ ⦃W⦄ (k : W ⟶ V), ¬ smem S W (res F k s) := by
  rw [smem_implication]
  exact forall₂_congr fun W k => ⟨fun h hS => smem_bot _ (h hS), fun h hS => absurd hS h⟩

/-! ### Open subobjects -/

/-- The predicate of an open. -/
def openPred {U : Chart} (a : O U) : SecPred (ysh.obj U) := fun _ f => secHom f a = ⊤

theorem isLocalPred_openPred {U : Chart} (a : O U) : IsLocalPred (openPred a) where
  restrict := fun V W k f h => by
    change k (secHom f a) = ⊤
    rw [show secHom f a = ⊤ from h, map_top]
  loc := fun V f ⟨R, hR, h⟩ => eq_top_of_locAt ⟨R, hR, fun W k hk => h k hk⟩

/-- **The open subobject** of an open `a` of a chart `U`. -/
def openSub {U : Chart} (a : O U) : Subobject (ysh.obj U) := ofPred (openPred a) (isLocalPred_openPred a)

theorem smem_openSub {U V : Chart} (a : O U) (f : V ⟶ U) : smem (openSub a) V f ↔ f a = ⊤ :=
  smem_ofPred _

theorem openSub_top {U : Chart} : openSub (⊤ : O U) = ⊤ :=
  (eq_top_iff_smem _).mpr fun _ _ => (smem_openSub _ _).mpr (map_top _)

theorem openSub_bot {U : Chart} : openSub (⊥ : O U) = ⊥ :=
  (eq_bot_iff_smem _).mpr fun V f h => by
    rw [smem_openSub, map_bot] at h
    exact bot_ne_top V h

theorem openSub_inf {U : Chart} (a b : O U) : openSub (a ⊓ b) = openSub a ⊓ openSub b :=
  ext_smem fun V f => by
    rw [smem_inf, smem_openSub, smem_openSub, smem_openSub, map_inf, inf_eq_top_iff]

theorem openSub_mono {U : Chart} {a b : O U} (h : a ≤ b) : openSub a ≤ openSub b :=
  le_iff_smem.mpr fun V f ha => by
    rw [smem_openSub] at ha ⊢
    exact top_unique (ha.symm.le.trans (hom_mono f h))

/-- **Joins of opens are local disjunctions**: a map lies in the open subobject of a join iff
it lies locally in one of the open subobjects. -/
theorem smem_openSub_iSup {U V : Chart} {ι : Type} (a : ι → O U) (f : V ⟶ U) :
    smem (openSub (⨆ i, a i)) V f ↔
      LocAt V fun W k => ∃ i, smem (openSub (a i)) W (k ≫ f) := by
  rw [smem_openSub, map_iSup]
  constructor
  · intro hf
    refine locAt_of_cover (fun W W' k h ⟨i, hi⟩ => ⟨i, ?_⟩) (fun i => f (a i)) hf
      fun i W m hm => ⟨i, (smem_openSub _ _).mpr hm⟩
    have := smem_restrict _ k _ hi
    change smem (openSub (a i)) W' (k ≫ h ≫ f) at this
    rwa [← Category.assoc] at this
  · rintro ⟨R, hR, hP⟩
    rw [← map_iSup]
    refine eq_top_of_locAt ⟨R, hR, fun W k hk => ?_⟩
    obtain ⟨i, hi⟩ := hP k hk
    rw [smem_openSub, comp_apply] at hi
    exact top_unique (hi.symm.le.trans (hom_mono k (hom_mono f (le_iSup a i))))

theorem openSub_sup {U : Chart} (a b : O U) : openSub (a ⊔ b) = openSub a ⊔ openSub b := by
  apply ext_smem
  intro V f
  rw [smem_sup]
  have e : a ⊔ b = ⨆ x : Bool, (if x then a else b) := by
    rw [iSup_bool_eq]
    simp
  change smem (openSub (a ⊔ b)) V f ↔ _
  rw [e, smem_openSub_iSup]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W k =>
    imp_congr_right fun _ => ?_
  change (∃ x : Bool, smem (openSub (if x then a else b)) W (k ≫ f)) ↔
    smem (openSub a) W (k ≫ f) ∨ smem (openSub b) W (k ≫ f)
  constructor
  · rintro ⟨x, hx⟩
    cases x
    · exact Or.inr hx
    · exact Or.inl hx
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- **`openSub` reflects the order**: by the chart basis. -/
theorem openSub_le_iff {U : Chart} {a b : O U} : openSub a ≤ openSub b ↔ a ≤ b := by
  refine ⟨fun h => ?_, openSub_mono⟩
  rw [basis U a]
  refine sSup_le fun c ⟨hc, T, m, hm⟩ => ?_
  have h1 : smem (openSub a) T m := (smem_openSub _ _).mpr ((hm.le_iff a).mp hc)
  have h2 := le_iff_smem.mp h T m h1
  rw [smem_openSub] at h2
  exact (hm.le_iff b).mpr h2

theorem openSub_injective {U : Chart} : Function.Injective (openSub (U := U)) := fun _ _ h =>
  le_antisymm (openSub_le_iff.mp h.le) (openSub_le_iff.mp h.ge)

theorem openSub_eq_top_iff {U : Chart} {a : O U} : openSub a = ⊤ ↔ a = ⊤ := by
  rw [← openSub_top]
  exact openSub_injective.eq_iff

/-- Pulling back an open subobject is pulling back the open. -/
theorem pullback_openSub {U V : Chart} (g : V ⟶ U) (a : O U) :
    (Subobject.pullback (ysh.map g)).obj (openSub a) = openSub (g a) :=
  ext_smem fun W f => by
    rw [smem_pullback, smem_openSub, smem_openSub]
    rfl

/-! ### The open part of a subobject of a representable -/

/-- The join of the images of the open embeddings lying in a subobject. -/
def openPart {U : Chart} (S : Subobject (ysh.obj U)) : O U :=
  sSup {a | ∃ (T : Chart) (m : T ⟶ U), IsOpenEmb m a ∧ smem S T m}

theorem le_openPart {U T : Chart} {S : Subobject (ysh.obj U)} {m : T ⟶ U} {a : O U}
    (hm : IsOpenEmb m a) (h : smem S T m) : a ≤ openPart S :=
  le_sSup ⟨T, m, hm, h⟩

/-- Maps into the open part lie in the subobject. -/
theorem smem_of_map_openPart {U V : Chart} (S : Subobject (ysh.obj U)) {f : V ⟶ U}
    (hf : f (openPart S) = ⊤) : smem S V f := by
  apply smem_loc S
  let R : Sieve V := {
    arrows := fun W k => smem S W (k ≫ f)
    downward_closed := fun {_ _ k} hk k' => by
      have := smem_restrict S k' _ hk
      change smem S _ (k' ≫ k ≫ f) at this
      rwa [← Category.assoc] at this }
  refine ⟨R, mem_topology_iff.mpr (top_unique ?_), fun W k hk => hk⟩
  rw [← hf, openPart, map_sSup, sSup_image]
  refine iSup₂_le fun a ⟨T, m, hm, hS⟩ => ?_
  rw [basis V (f a)]
  refine sSup_le fun b ⟨hb, W, k, hk⟩ => le_imgSup (R := R.arrows) ?_ hk
  have htop : (k ≫ f) a = ⊤ := (hk.le_iff (f a)).mp hb
  change smem S W (k ≫ f)
  rw [← hm.lift_comp (k ≫ f) htop]
  have := smem_restrict S (hm.lift (k ≫ f) htop) _ hS
  exact this

/-- **Representable charts are connected objects**: complemented subobjects are trivial. -/
theorem eq_bot_or_eq_top_of_compl {U : Chart} {S T : Subobject (ysh.obj U)} (hinf : S ⊓ T = ⊥)
    (hsup : S ⊔ T = ⊤) : S = ⊥ ∨ S = ⊤ := by
  have h1 : smem (S ⊔ T) U (𝟙 U) := by rw [hsup]; exact smem_top _
  rw [smem_sup] at h1
  obtain ⟨R, hR, hP⟩ := h1
  have hcov : openPart S ⊔ openPart T = ⊤ := by
    apply top_unique
    rw [← mem_topology_iff.mp hR]
    refine sSup_le fun a ⟨W, m, hm, ha⟩ => ?_
    have := hP m hm
    change smem S W (m ≫ 𝟙 U) ∨ smem T W (m ≫ 𝟙 U) at this
    rw [Category.comp_id] at this
    rcases this with h | h
    · exact le_sup_of_le_left (le_openPart ha h)
    · exact le_sup_of_le_right (le_openPart ha h)
  have hdisj : openPart S ⊓ openPart T = ⊥ := by
    by_contra hne
    obtain ⟨W, m, c, hm, hle⟩ := exists_openEmb_le hne
    have hS := smem_of_map_openPart S ((hm.le_iff _).mp (hle.trans inf_le_left))
    have hT := smem_of_map_openPart T ((hm.le_iff _).mp (hle.trans inf_le_right))
    have := (smem_inf S T m).mpr ⟨hS, hT⟩
    rw [hinf] at this
    exact smem_bot _ this
  rcases eq_bot_or_eq_bot U hdisj hcov with hA | hB
  · left
    have hT : openPart T = ⊤ := by rw [← hcov, hA, bot_sup_eq]
    have hTtop : T = ⊤ := (eq_top_iff_smem _).mpr fun V f => by
      have h := smem_of_map_openPart T (f := 𝟙 U) (by rw [hT]; rfl)
      have := smem_restrict T f _ h
      change smem T V (f ≫ 𝟙 U) at this
      rwa [Category.comp_id] at this
    rw [hTtop, inf_top_eq] at hinf
    exact hinf
  · right
    have hS : openPart S = ⊤ := by rw [← hcov, hB, sup_bot_eq]
    exact (eq_top_iff_smem _).mpr fun V f => by
      have h := smem_of_map_openPart S (f := 𝟙 U) (by rw [hS]; rfl)
      have := smem_restrict S f _ h
      change smem S V (f ≫ 𝟙 U) at this
      rwa [Category.comp_id] at this

/-! ### Points, two-valuedness, initial objects -/

/-- Global sections, by restriction along a point. -/
theorem exists_global_of_smem {F : Sh} {S : Subobject F} {W : Chart} {s : Sec F W}
    (h : smem S W s) : ∃ g : Sec F pt, smem S pt g := by
  obtain ⟨p⟩ := nonempty_point W
  exact ⟨res F p s, smem_restrict S p s h⟩

theorem exists_global_of_ne_bot {F : Sh} {S : Subobject F} (h : S ≠ ⊥) :
    ∃ g : Sec F pt, smem S pt g := by
  by_contra hno
  apply h
  refine (eq_bot_iff_smem S).mpr fun W s hs => hno ?_
  exact exists_global_of_smem hs

instance (W : Chart) : Subsingleton ((𝟙_ Sh).obj.obj (op W)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- **Two-valuedness**: every subterminal is `⊥` or `⊤`. -/
theorem subterminal_eq_bot_or_top (S : Subobject (𝟙_ Sh)) : S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  · right
    obtain ⟨g, hg⟩ := exists_global_of_ne_bot h
    refine (eq_top_iff_smem S).mpr fun W s => ?_
    have := smem_restrict S (toPt W) g hg
    rwa [Subsingleton.elim (res _ (toPt W) g) s] at this

theorem subterminal_eq_top_iff (S : Subobject (𝟙_ Sh)) : S = ⊤ ↔ ∃ g, smem S pt g := by
  constructor
  · intro h
    exact ⟨PUnit.unit, by rw [h]; exact smem_top _⟩
  · rintro ⟨g, hg⟩
    rcases subterminal_eq_bot_or_top S with h | h
    · rw [h] at hg
      exact absurd hg (smem_bot _)
    · exact h

/-- **A sheaf without global sections is initial.** -/
def isInitial_of_isEmpty_points (F : Sh) (h : IsEmpty (Sec F pt)) : IsInitial F := by
  have hW : ∀ W : Chart, IsEmpty (Sec F W) := fun W => ⟨fun s => by
    obtain ⟨p⟩ := nonempty_point W
    exact h.false (res F p s)⟩
  exact IsInitial.ofUniqueHom
    (fun G => ObjectProperty.homMk {
      app := fun W => ↾fun s => ((hW W.unop).false s).elim
      naturality := fun W W' k => by
        ext s
        exact ((hW W.unop).false s).elim })
    (fun G φ => by
      apply ObjectProperty.hom_ext
      ext W s
      exact ((hW W.unop).false s).elim)

/-! ### Crisp excluded middle -/

/-- **Subobjects of a constant sheaf are subsets of the base**: membership of an element is
independent of the chart. -/
theorem smem_disc_iff {K : Type} (S : Subobject (disc.obj K)) {W : Chart} (k : K) :
    smem S W k ↔ smem S pt k := by
  constructor
  · intro h
    obtain ⟨p⟩ := nonempty_point W
    exact smem_restrict S p k h
  · intro h
    exact smem_restrict S (toPt W) k h

/-- The subset of the base named by a subobject of `ΔK`. -/
def baseSubset {K : Type} (S : Subobject (disc.obj K)) : Set K := {k | smem S pt k}

theorem isLocalPred_mem {K : Type} (A : Set K) :
    IsLocalPred (F := disc.obj K) fun _ k => k ∈ A where
  restrict := fun _ _ _ _ h => h
  loc := fun V k ⟨R, hR, h⟩ => by
    obtain ⟨W, f, hf⟩ := cover_nonempty hR
    exact h f hf

/-- `Δ` of a subset, as a subobject of `ΔK`. -/
def discSub {K : Type} (A : Set K) : Subobject (disc.obj K) := ofPred _ (isLocalPred_mem A)

/-- **Every subobject of `ΔK` is `Δ` of a subset.** -/
theorem subobject_disc_eq {K : Type} (S : Subobject (disc.obj K)) : S = discSub (baseSubset S) :=
  eq_ofPred _ fun _ k => smem_disc_iff S k

/-- **Crisp excluded middle**: subobjects of constant sheaves are complemented. -/
theorem crisp_em {K : Type} (S : Subobject (disc.obj K)) : S ⊔ neg S = ⊤ := by
  refine (eq_top_iff_smem _).mpr fun W k => ?_
  by_cases h : smem S pt (k : K)
  · exact le_iff_smem.mp le_sup_left W k ((smem_disc_iff S (W := W) k).mpr h)
  · refine le_iff_smem.mp le_sup_right W k ((smem_neg S k).mpr fun W' f hS => h ?_)
    exact (smem_disc_iff S (W := W') (k : K)).mp hS

theorem crisp_em_inf {K : Type} (S : Subobject (disc.obj K)) : S ⊓ neg S = ⊥ := by
  refine (eq_bot_iff_smem _).mpr fun W k h => ?_
  rw [smem_inf, smem_neg] at h
  exact h.2 (𝟙 W) (by rw [res_id]; exact h.1)

end Chart

end PointlessEnd
