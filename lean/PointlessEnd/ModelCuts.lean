import PointlessEnd.Adjoints

/-!
# Generalized Dedekind cuts in the chart topos

With `Q = Δℚ` and its order `ltQ ⊆ Q × Q`, the cut axioms `Cuts.IsGenCut` for a pair of
subobjects `L, U ⊆ Q × yU` become explicit statements about the local predicates

  `L(q, f)`, `U(q, f)`   for rationals `q` and chart maps `f : V ⟶ U`,

with existence and disjunction interpreted *locally* (on covering sieves):
`isGenCut_iff`. This part is the continuity model's, with charts for stages.

The charts can be nonspatial (the pointless-end locales), so a generalized cut is NOT
recovered from point values. Instead:

* **Representability** (`smem_iff_openOf`). For a generalized cut, the lower predicate
  `L(q, ·)` is the open subobject of the open `L_q = ⨆ {images of open embeddings m with
  L(q, m)}` of `U`: `L(q, f)` holds iff `f^*(L_q) = ⊤`. One direction is local character
  and the chart basis. For the other, roundedness gives `r > q` with `L(r, ·)` locally;
  locatedness for `q < r` over `U` covers `U` by pieces where `L(q, ·)` or `U(r, ·)`, and
  the pieces of the second kind pull back to `0`, by disjointness at `r`.
* The opens `(L_q, U_q)` form a frame-valued cut in `O(U)`, hence (`cutEquiv` of
  `RealCuts`) a locale map `U → ℝ`.
* Conversely a locale map `g : U → ℝ` gives the cut `L(q, f) ⟺ f^* g^*(q, ∞) = ⊤`,
  `U(q, f) ⟺ f^* g^*(-∞, q) = ⊤`; the axioms are witnessed by the open covers that the
  frame-valued cut axioms provide, refined by the chart basis.

The result is a bijection `GenCut U ≃ (U ⟶ ℝ)`, natural in `U`.
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory RealContinuity

namespace PointlessEnd

namespace Chart

/-- Sections of a representable sheaf are chart maps. -/
def secHom {U V : Chart} (s : (ysh.obj V).obj.obj (op U)) : U ⟶ V := s

@[simp] theorem secHom_map {U U' V : Chart} (f : U' ⟶ U) (s : (ysh.obj V).obj.obj (op U)) :
    secHom ((ysh.obj V).obj.map f.op s) = f ≫ secHom s := rfl

theorem ysh_map_app {U V W : Chart} (g : V ⟶ W) (s : (ysh.obj V).obj.obj (op U)) :
    secHom ((ysh.map g).hom.app (op U) s) = secHom s ≫ g := rfl

/-! ### The rationals and their order -/

/-- `Q = Δℚ`. -/
abbrev Qs : Sh := disc.obj ℚ

/-- A section of `Δℚ` is a rational. -/
def toQ {V : Chart} (x : Sec Qs V) : ℚ := x

/-- The order predicate on `Q × Q`. -/
def ltPred : SecPred (Qs ⊗ Qs) := fun _ p => toQ p.1 < toQ p.2

theorem isLocalPred_ltPred : IsLocalPred ltPred where
  restrict := fun _ _ _ _ h => h
  loc := fun V p ⟨R, hR, h⟩ => by
    obtain ⟨W, f, hf⟩ := cover_nonempty hR
    exact h f hf

/-- The strict order `<` of `Δℚ`, as a subobject of `Q × Q`. -/
def ltQ : Subobject (Qs ⊗ Qs) := ofPred ltPred isLocalPred_ltPred

theorem smem_ltQ {V : Chart} (p : Sec (Qs ⊗ Qs) V) : smem ltQ V p ↔ toQ p.1 < toQ p.2 :=
  smem_ofPred isLocalPred_ltPred

theorem smem_ltQ' {V : Chart} (q r : ℚ) : smem ltQ V ((q, r) : ℚ × ℚ) ↔ q < r :=
  smem_ofPred isLocalPred_ltPred

/-! ### Local statements over a stage -/

/-- `P` holds on a covering sieve of `V`. -/
def LocAt (V : Chart) (P : ∀ W : Chart, (W ⟶ V) → Prop) : Prop :=
  ∃ R : Sieve V, R ∈ topology V ∧ ∀ ⦃W⦄ (h : W ⟶ V), R h → P W h

/-- A section `(q, f)` of `Q × yU`. -/
def qy {U V : Chart} (q : ℚ) (f : V ⟶ U) : Sec (Qs ⊗ ysh.obj U) V := (q, f)

/-- A section `(q, r, f)` of `Q × (Q × yU)`. -/
def qqy {U V : Chart} (q r : ℚ) (f : V ⟶ U) : Sec (Qs ⊗ (Qs ⊗ ysh.obj U)) V := (q, (r, f))

theorem res_qy {U V W : Chart} (h : W ⟶ V) (q : ℚ) (f : V ⟶ U) :
    res _ h (qy q f) = qy q (h ≫ f) := rfl

theorem res_qqy {U V W : Chart} (h : W ⟶ V) (q r : ℚ) (f : V ⟶ U) :
    res _ h (qqy q r f) = qqy q r (h ≫ f) := rfl

theorem sec_qy {U V : Chart} (p : Sec (Qs ⊗ ysh.obj U) V) : p = qy p.1 p.2 := rfl

theorem sec_qqy {U V : Chart} (p : Sec (Qs ⊗ (Qs ⊗ ysh.obj U)) V) : p = qqy p.1 p.2.1 p.2.2 := rfl

/-! ### The cut axioms, explicitly -/

section IsGenCut

variable {U : Chart}

theorem inh_iff (L : Subobject (Qs ⊗ ysh.obj U)) :
    (Subobject.exists (Cuts.dropQ (Q := Qs) (ysh.obj U))).obj L = ⊤ ↔
      ∀ (V : Chart) (f : V ⟶ U), LocAt V fun W h => ∃ q, smem L W (qy q (h ≫ f)) := by
  rw [eq_top_iff_smem]
  refine forall_congr' fun V => forall_congr' fun f => ?_
  rw [smem_exists]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W h =>
    imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨u, hu, hue⟩
    exact ⟨u.1, by rw [show qy u.1 (h ≫ f) = u from Prod.ext rfl hue.symm]; exact hu⟩
  · rintro ⟨q, hq⟩
    exact ⟨qy q (h ≫ f), hq, rfl⟩

theorem liftPred_keepFirst {V : Chart} (Z : Subobject (Qs ⊗ (Qs ⊗ ysh.obj U))) (q : ℚ)
    (f : V ⟶ U) :
    liftPred (Cuts.keepFirst (Q := Qs) (ysh.obj U)) Z V (qy q f) ↔
      ∃ r, smem Z V (qqy q r f) := by
  constructor
  · rintro ⟨u, hu, hue⟩
    obtain ⟨q', r, f'⟩ := u
    have h1 : q' = q := congrArg Prod.fst hue
    have h2 : f' = f := congrArg Prod.snd hue
    subst h1
    subst h2
    exact ⟨r, hu⟩
  · rintro ⟨r, hr⟩
    exact ⟨qqy q r f, hr, rfl⟩

/-- Membership in the conjunction used by roundedness. -/
theorem smem_rounded {V : Chart} (Z : Subobject (Qs ⊗ ysh.obj U))
    (P : Sec (Qs ⊗ (Qs ⊗ ysh.obj U)) V → Sec (Qs ⊗ Qs) V) (q r : ℚ) (f : V ⟶ U)
    (k₁ : Qs ⊗ (Qs ⊗ ysh.obj U) ⟶ Qs ⊗ Qs) (hk₁ : k₁.hom.app (op V) (qqy q r f) = P (qqy q r f)) :
    smem ((Subobject.pullback k₁).obj ltQ ⊓
      (Subobject.pullback (Cuts.keepSecond (Q := Qs) (ysh.obj U))).obj Z) V (qqy q r f) ↔
      smem ltQ V (P (qqy q r f)) ∧ smem Z V (qy r f) := by
  rw [smem_inf, smem_pullback, smem_pullback, hk₁]
  rfl

theorem roundedL_iff (L : Subobject (Qs ⊗ ysh.obj U)) :
    L = (Subobject.exists (Cuts.keepFirst (Q := Qs) (ysh.obj U))).obj
      ((Subobject.pullback (Cuts.pairQR (Q := Qs) (ysh.obj U))).obj ltQ ⊓
        (Subobject.pullback (Cuts.keepSecond (Q := Qs) (ysh.obj U))).obj L) ↔
      ∀ (V : Chart) (q : ℚ) (f : V ⟶ U),
        smem L V (qy q f) ↔ LocAt V fun W h => ∃ r, q < r ∧ smem L W (qy r (h ≫ f)) := by
  have key : ∀ (V : Chart) (q : ℚ) (f : V ⟶ U),
      smem ((Subobject.exists (Cuts.keepFirst (Q := Qs) (ysh.obj U))).obj
        ((Subobject.pullback (Cuts.pairQR (Q := Qs) (ysh.obj U))).obj ltQ ⊓
          (Subobject.pullback (Cuts.keepSecond (Q := Qs) (ysh.obj U))).obj L)) V (qy q f) ↔
        LocAt V fun W h => ∃ r, q < r ∧ smem L W (qy r (h ≫ f)) := by
    intro V q f
    rw [smem_exists]
    refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W k =>
      imp_congr_right fun _ => ?_
    change liftPred _ _ W (qy q (k ≫ f)) ↔ _
    rw [liftPred_keepFirst]
    refine exists_congr fun r => ?_
    rw [smem_rounded L (fun _ => ((q, r) : ℚ × ℚ)) q r (k ≫ f) _ rfl, smem_ltQ']
  constructor
  · intro h V q f
    rw [← key]
    exact Iff.of_eq (congrArg (fun Z => smem Z V (qy q f)) h)
  · intro h
    apply ext_smem
    intro V
    have : ∀ (q : ℚ) (f : V ⟶ U), smem L V (qy q f) ↔ smem _ V (qy q f) := fun q f => by
      rw [key, h]
    exact fun p => this p.1 p.2

theorem roundedU_iff (Up : Subobject (Qs ⊗ ysh.obj U)) :
    Up = (Subobject.exists (Cuts.keepFirst (Q := Qs) (ysh.obj U))).obj
      ((Subobject.pullback (Cuts.pairRQ (Q := Qs) (ysh.obj U))).obj ltQ ⊓
        (Subobject.pullback (Cuts.keepSecond (Q := Qs) (ysh.obj U))).obj Up) ↔
      ∀ (V : Chart) (q : ℚ) (f : V ⟶ U),
        smem Up V (qy q f) ↔ LocAt V fun W h => ∃ r, r < q ∧ smem Up W (qy r (h ≫ f)) := by
  have key : ∀ (V : Chart) (q : ℚ) (f : V ⟶ U),
      smem ((Subobject.exists (Cuts.keepFirst (Q := Qs) (ysh.obj U))).obj
        ((Subobject.pullback (Cuts.pairRQ (Q := Qs) (ysh.obj U))).obj ltQ ⊓
          (Subobject.pullback (Cuts.keepSecond (Q := Qs) (ysh.obj U))).obj Up)) V (qy q f) ↔
        LocAt V fun W h => ∃ r, r < q ∧ smem Up W (qy r (h ≫ f)) := by
    intro V q f
    rw [smem_exists]
    refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W k =>
      imp_congr_right fun _ => ?_
    change liftPred _ _ W (qy q (k ≫ f)) ↔ _
    rw [liftPred_keepFirst]
    refine exists_congr fun r => ?_
    rw [smem_rounded Up (fun _ => ((r, q) : ℚ × ℚ)) q r (k ≫ f) _ rfl, smem_ltQ']
  constructor
  · intro h V q f
    rw [← key]
    exact Iff.of_eq (congrArg (fun Z => smem Z V (qy q f)) h)
  · intro h
    apply ext_smem
    intro V
    have : ∀ (q : ℚ) (f : V ⟶ U), smem Up V (qy q f) ↔ smem _ V (qy q f) := fun q f => by
      rw [key, h]
    exact fun p => this p.1 p.2

theorem disjoint_iff' (L Up : Subobject (Qs ⊗ ysh.obj U)) :
    L ⊓ Up = ⊥ ↔ ∀ (V : Chart) (q : ℚ) (f : V ⟶ U), ¬ (smem L V (qy q f) ∧ smem Up V (qy q f)) := by
  rw [eq_bot_iff_smem]
  constructor
  · intro h V q f hq
    exact h V _ ((smem_inf _ _ _).mpr hq)
  · intro h V p hp
    exact h V p.1 p.2 ((smem_inf _ _ _).mp hp)

theorem located_iff (L Up : Subobject (Qs ⊗ ysh.obj U)) :
    (Subobject.pullback (Cuts.pairQR (Q := Qs) (ysh.obj U))).obj ltQ ≤
      (Subobject.pullback (Cuts.keepFirst (Q := Qs) (ysh.obj U))).obj L ⊔
        (Subobject.pullback (Cuts.keepSecond (Q := Qs) (ysh.obj U))).obj Up ↔
      ∀ (V : Chart) (q r : ℚ) (f : V ⟶ U), q < r →
        LocAt V fun W h => smem L W (qy q (h ≫ f)) ∨ smem Up W (qy r (h ≫ f)) := by
  have hlt : ∀ (V : Chart) (q r : ℚ) (f : V ⟶ U),
      smem ((Subobject.pullback (Cuts.pairQR (Q := Qs) (ysh.obj U))).obj ltQ) V (qqy q r f) ↔
        q < r := by
    intro V q r f
    rw [smem_pullback]
    exact smem_ltQ' q r
  have hsup : ∀ (V : Chart) (q r : ℚ) (f : V ⟶ U),
      smem ((Subobject.pullback (Cuts.keepFirst (Q := Qs) (ysh.obj U))).obj L ⊔
        (Subobject.pullback (Cuts.keepSecond (Q := Qs) (ysh.obj U))).obj Up) V (qqy q r f) ↔
        LocAt V fun W h => smem L W (qy q (h ≫ f)) ∨ smem Up W (qy r (h ≫ f)) := by
    intro V q r f
    rw [smem_sup]
    refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W k =>
      imp_congr_right fun _ => ?_
    change smem _ W (qqy q r (k ≫ f)) ∨ smem _ W (qqy q r (k ≫ f)) ↔ _
    rw [smem_pullback, smem_pullback]
    rfl
  rw [le_iff_smem]
  constructor
  · intro h V q r f hqr
    exact (hsup V q r f).mp (h V (qqy q r f) ((hlt V q r f).mpr hqr))
  · rintro h V ⟨q, r, f⟩ hp
    change smem _ V (qqy q r f) at hp
    change smem _ V (qqy q r f)
    exact (hsup V q r f).mpr (h V q r f ((hlt V q r f).mp hp))

end IsGenCut

/-! ### Explicit generalized cuts -/

/-- The cut axioms as explicit local statements. -/
structure ConcreteCut (U : Chart) (L Up : Subobject (Qs ⊗ ysh.obj U)) : Prop where
  inhL : ∀ (V : Chart) (f : V ⟶ U), LocAt V fun W h => ∃ q, smem L W (qy q (h ≫ f))
  inhU : ∀ (V : Chart) (f : V ⟶ U), LocAt V fun W h => ∃ q, smem Up W (qy q (h ≫ f))
  rndL : ∀ (V : Chart) (q : ℚ) (f : V ⟶ U),
    smem L V (qy q f) ↔ LocAt V fun W h => ∃ r, q < r ∧ smem L W (qy r (h ≫ f))
  rndU : ∀ (V : Chart) (q : ℚ) (f : V ⟶ U),
    smem Up V (qy q f) ↔ LocAt V fun W h => ∃ r, r < q ∧ smem Up W (qy r (h ≫ f))
  disj : ∀ (V : Chart) (q : ℚ) (f : V ⟶ U), ¬ (smem L V (qy q f) ∧ smem Up V (qy q f))
  loc : ∀ (V : Chart) (q r : ℚ) (f : V ⟶ U), q < r →
    LocAt V fun W h => smem L W (qy q (h ≫ f)) ∨ smem Up W (qy r (h ≫ f))

/-- **The internal cut axioms, explicitly.** -/
theorem isGenCut_iff {U : Chart} (L Up : Subobject (Qs ⊗ ysh.obj U)) :
    Cuts.IsGenCut ltQ L Up ↔ ConcreteCut U L Up := by
  constructor
  · intro h
    exact ⟨(inh_iff L).mp h.inhabitedL, (inh_iff Up).mp h.inhabitedU,
      (roundedL_iff L).mp h.roundedL, (roundedU_iff Up).mp h.roundedU,
      (disjoint_iff' L Up).mp h.disjoint, (located_iff L Up).mp h.located⟩
  · intro h
    exact ⟨(inh_iff L).mpr h.inhL, (inh_iff Up).mpr h.inhU,
      (roundedL_iff L).mpr h.rndL, (roundedU_iff Up).mpr h.rndU,
      (disjoint_iff' L Up).mpr h.disj, (located_iff L Up).mpr h.loc⟩

/-! ### Local statements from opens, and at the point -/

/-- At the point, local statements are global. -/
theorem locAt_point {P : ∀ W : Chart, (W ⟶ pt) → Prop} (h : LocAt pt P) : P pt (𝟙 pt) := by
  obtain ⟨R, hR, hP⟩ := h
  exact hP _ (point_cover hR)

theorem smem_qy_restrict {U V W : Chart} (L : Subobject (Qs ⊗ ysh.obj U)) (k : W ⟶ V) {q : ℚ}
    {f : V ⟶ U} (h : smem L V (qy q f)) : smem L W (qy q (k ≫ f)) :=
  smem_restrict L k _ h

/-- An open of `V` is `⊤` as soon as its restriction is `⊤` along a covering sieve. -/
theorem eq_top_of_locAt {V : Chart} {y : O V} (h : LocAt V fun _ k => k y = ⊤) : y = ⊤ := by
  obtain ⟨R, hR, hP⟩ := h
  apply top_unique
  rw [← mem_topology_iff.mp hR]
  exact sSup_le fun a ⟨T, k, hk, ha⟩ => (ha.le_iff y).mpr (hP k hk)

/-- A restriction-closed property holding along every map that lands in one of a family of
opens joining to `⊤` holds locally. -/
theorem locAt_of_cover {V : Chart} {P : ∀ W : Chart, (W ⟶ V) → Prop}
    (hP : ∀ ⦃W W' : Chart⦄ (k : W' ⟶ W) (h : W ⟶ V), P W h → P W' (k ≫ h))
    {ι : Type} (y : ι → O V) (hy : ⨆ i, y i = ⊤)
    (h : ∀ i ⦃W : Chart⦄ (m : W ⟶ V), m (y i) = ⊤ → P W m) : LocAt V P := by
  let R : Sieve V := {
    arrows := fun W h => P W h
    downward_closed := fun {_ _ _} hf k => hP k _ hf }
  refine ⟨R, mem_topology_iff.mpr (top_unique ?_), fun W k hk => hk⟩
  rw [← hy]
  refine iSup_le fun i => ?_
  rw [basis V (y i)]
  exact sSup_le fun a ⟨ha, T, m, hm⟩ => le_imgSup (R := R.arrows) (h i m ((hm.le_iff _).mp ha)) hm

/-! ### From locale maps to generalized cuts -/

section FunToCut

variable {U : Chart} (g : U ⟶ real)

/-- `L_g(q, f) ⟺ f^* g^*(q, ∞) = ⊤`. -/
def lowerPred : SecPred (Qs ⊗ ysh.obj U) :=
  fun _ p => (secHom p.2 ≫ g) (oIoi (toQ p.1 : ℝ)) = ⊤

/-- `U_g(q, f) ⟺ f^* g^*(-∞, q) = ⊤`. -/
def upperPred : SecPred (Qs ⊗ ysh.obj U) :=
  fun _ p => (secHom p.2 ≫ g) (oIio (toQ p.1 : ℝ)) = ⊤

theorem isLocalPred_lowerPred : IsLocalPred (lowerPred g) where
  restrict := fun V W k p h => by
    obtain ⟨q, f⟩ := p
    change (secHom f ≫ g) (oIoi (toQ q : ℝ)) = ⊤ at h
    change k ((secHom f ≫ g) (oIoi (toQ q : ℝ))) = ⊤
    rw [h, map_top]
  loc := fun V p ⟨R, hR, h⟩ => eq_top_of_locAt ⟨R, hR, fun W k hk => h k hk⟩

theorem isLocalPred_upperPred : IsLocalPred (upperPred g) where
  restrict := fun V W k p h => by
    obtain ⟨q, f⟩ := p
    change (secHom f ≫ g) (oIio (toQ q : ℝ)) = ⊤ at h
    change k ((secHom f ≫ g) (oIio (toQ q : ℝ))) = ⊤
    rw [h, map_top]
  loc := fun V p ⟨R, hR, h⟩ => eq_top_of_locAt ⟨R, hR, fun W k hk => h k hk⟩

/-- The lower subobject of `g`. -/
def lowerSub : Subobject (Qs ⊗ ysh.obj U) := ofPred (lowerPred g) (isLocalPred_lowerPred g)

/-- The upper subobject of `g`. -/
def upperSub : Subobject (Qs ⊗ ysh.obj U) := ofPred (upperPred g) (isLocalPred_upperPred g)

theorem smem_lowerSub {V : Chart} (q : ℚ) (f : V ⟶ U) :
    smem (lowerSub g) V (qy q f) ↔ (f ≫ g) (oIoi q) = ⊤ :=
  smem_ofPred _

theorem smem_upperSub {V : Chart} (q : ℚ) (f : V ⟶ U) :
    smem (upperSub g) V (qy q f) ↔ (f ≫ g) (oIio q) = ⊤ :=
  smem_ofPred _

/-- The frame-valued cut of a locale map to `ℝ`. -/
abbrev cutOf {V : Chart} (h : V ⟶ real) : CutModel (O V) := CutModel.ofHom (toFrameHom h)

/-- **A locale map `U → ℝ` gives a generalized cut**: each axiom is witnessed by the open
cover provided by the corresponding frame-valued cut axiom. -/
theorem concreteCut_ofHom : ConcreteCut U (lowerSub g) (upperSub g) := by
  refine ⟨fun V f => ?_, fun V f => ?_, fun V q f => ?_, fun V q f => ?_, fun V q f => ?_,
    fun V q r f hqr => ?_⟩
  · refine locAt_of_cover (fun W W' k h ⟨q, hq⟩ => ⟨q, ?_⟩) (fun q : ℚ => (f ≫ g) (oIoi q))
      (cutOf (f ≫ g)).inhabitedL fun q W m hm => ⟨q, (smem_lowerSub g q _).mpr ?_⟩
    · rw [Category.assoc]; exact smem_qy_restrict _ k hq
    · rw [Category.assoc]; exact hm
  · refine locAt_of_cover (fun W W' k h ⟨q, hq⟩ => ⟨q, ?_⟩) (fun q : ℚ => (f ≫ g) (oIio q))
      (cutOf (f ≫ g)).inhabitedU fun q W m hm => ⟨q, (smem_upperSub g q _).mpr ?_⟩
    · rw [Category.assoc]; exact smem_qy_restrict _ k hq
    · rw [Category.assoc]; exact hm
  · rw [smem_lowerSub]
    constructor
    · intro h
      have hr : ⨆ (r : {r : ℚ // q < r}), (f ≫ g) (oIoi (r : ℚ)) = ⊤ := by
        rw [← h]
        have := (cutOf (f ≫ g)).roundedL q
        change (f ≫ g) (oIoi q) = ⨆ (r : ℚ) (_ : q < r), (f ≫ g) (oIoi r) at this
        rw [this, iSup_subtype']
      refine locAt_of_cover (fun W W' k h' ⟨r, hqr, hr⟩ => ⟨r, hqr, ?_⟩)
        (fun r : {r : ℚ // q < r} => (f ≫ g) (oIoi (r : ℚ))) hr
        fun r W m hm => ⟨r, r.2, (smem_lowerSub g r _).mpr ?_⟩
      · rw [Category.assoc]; exact smem_qy_restrict _ k hr
      · rw [Category.assoc]; exact hm
    · intro h
      refine eq_top_of_locAt ?_
      obtain ⟨R, hR, hP⟩ := h
      refine ⟨R, hR, fun W k hk => ?_⟩
      obtain ⟨r, hqr, hr⟩ := hP k hk
      rw [smem_lowerSub] at hr
      apply top_unique
      rw [← hr, Category.assoc, comp_apply]
      exact hom_mono k (hom_mono (f ≫ g) (fun x (hx : (r : ℝ) < x) =>
        (show ((q : ℚ) : ℝ) < x from lt_trans (by exact_mod_cast hqr) hx)))
  · rw [smem_upperSub]
    constructor
    · intro h
      have hr : ⨆ (r : {r : ℚ // r < q}), (f ≫ g) (oIio (r : ℚ)) = ⊤ := by
        rw [← h]
        have := (cutOf (f ≫ g)).roundedU q
        change (f ≫ g) (oIio q) = ⨆ (r : ℚ) (_ : r < q), (f ≫ g) (oIio r) at this
        rw [this, iSup_subtype']
      refine locAt_of_cover (fun W W' k h' ⟨r, hqr, hr⟩ => ⟨r, hqr, ?_⟩)
        (fun r : {r : ℚ // r < q} => (f ≫ g) (oIio (r : ℚ))) hr
        fun r W m hm => ⟨r, r.2, (smem_upperSub g r _).mpr ?_⟩
      · rw [Category.assoc]; exact smem_qy_restrict _ k hr
      · rw [Category.assoc]; exact hm
    · intro h
      refine eq_top_of_locAt ?_
      obtain ⟨R, hR, hP⟩ := h
      refine ⟨R, hR, fun W k hk => ?_⟩
      obtain ⟨r, hqr, hr⟩ := hP k hk
      rw [smem_upperSub] at hr
      apply top_unique
      rw [← hr, Category.assoc, comp_apply]
      exact hom_mono k (hom_mono (f ≫ g) (fun x (hx : x < (r : ℝ)) =>
        (show x < ((q : ℚ) : ℝ) from lt_trans hx (by exact_mod_cast hqr))))
  · rw [smem_lowerSub, smem_upperSub]
    rintro ⟨h1, h2⟩
    have h3 := (cutOf (f ≫ g)).disjoint q
    change (f ≫ g) (oIoi q) ⊓ (f ≫ g) (oIio q) = ⊥ at h3
    rw [h1, h2, inf_idem] at h3
    exact bot_ne_top V h3.symm
  · have hcov : ⨆ b : Bool, (if b then (f ≫ g) (oIoi q) else (f ≫ g) (oIio r)) = ⊤ := by
      rw [iSup_bool_eq]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      have := (cutOf (f ≫ g)).located q r hqr
      exact this
    refine locAt_of_cover (fun W W' k h' hh => ?_)
      (fun b : Bool => if b then (f ≫ g) (oIoi q) else (f ≫ g) (oIio r)) hcov
      fun b W m hm => ?_
    · rcases hh with hh | hh
      · left; rw [Category.assoc]; exact smem_qy_restrict _ k hh
      · right; rw [Category.assoc]; exact smem_qy_restrict _ k hh
    · cases b
      · right
        rw [smem_upperSub, Category.assoc]
        exact hm
      · left
        rw [smem_lowerSub, Category.assoc]
        exact hm

end FunToCut

/-! ### From generalized cuts to locale maps -/

/-- The open of `U` where a predicate holds at `q`: the join of the images of the open
embeddings along which it holds. -/
def openOf {U : Chart} (Z : Subobject (Qs ⊗ ysh.obj U)) (q : ℚ) : O U :=
  sSup {a | ∃ (T : Chart) (m : T ⟶ U), IsOpenEmb m a ∧ smem Z T (qy q m)}

theorem le_openOf {U T : Chart} {Z : Subobject (Qs ⊗ ysh.obj U)} {q : ℚ} {m : T ⟶ U} {a : O U}
    (hm : IsOpenEmb m a) (h : smem Z T (qy q m)) : a ≤ openOf Z q :=
  le_sSup ⟨T, m, hm, h⟩

/-- **Maps into the open satisfy the predicate** (local character and the chart basis). -/
theorem smem_of_map_openOf {U V : Chart} (Z : Subobject (Qs ⊗ ysh.obj U)) {q : ℚ} {f : V ⟶ U}
    (hf : f (openOf Z q) = ⊤) : smem Z V (qy q f) := by
  apply smem_loc Z
  let S : Sieve V := {
    arrows := fun W k => smem Z W (qy q (k ≫ f))
    downward_closed := fun {_ _ k} hk k' => by
      rw [Category.assoc]; exact smem_qy_restrict Z k' hk }
  refine ⟨S, mem_topology_iff.mpr (top_unique ?_), fun W k hk => hk⟩
  rw [← hf, openOf, map_sSup, sSup_image]
  refine iSup₂_le fun a ⟨T, m, hm, hZ⟩ => ?_
  rw [basis V (f a)]
  refine sSup_le fun b ⟨hb, W, k, hk⟩ => le_imgSup (R := S.arrows) ?_ hk
  have htop : (k ≫ f) a = ⊤ := (hk.le_iff (f a)).mp hb
  change smem Z W (qy q (k ≫ f))
  rw [← hm.lift_comp (k ≫ f) htop]
  exact smem_qy_restrict Z _ hZ

section CutToHom

variable {U : Chart} {L Up : Subobject (Qs ⊗ ysh.obj U)} (hc : ConcreteCut U L Up)
include hc

omit hc in
/-- The pieces where the opposite predicate holds pull back to `0`. -/
theorem map_openOf_eq_bot {V : Chart} {r : ℚ} {f : V ⟶ U}
    (Z Z' : Subobject (Qs ⊗ ysh.obj U))
    (hZZ' : ∀ (W : Chart) (k : W ⟶ U), ¬ (smem Z W (qy r k) ∧ smem Z' W (qy r k)))
    (h : smem Z V (qy r f)) : f (openOf Z' r) = ⊥ := by
  rw [openOf, map_sSup, sSup_image]
  refine le_antisymm (iSup₂_le fun b ⟨T, m, hm, hZ'⟩ => ?_) bot_le
  by_contra hne
  obtain ⟨W, k, c, hk, hc'⟩ := exists_openEmb_le (show f b ≠ ⊥ from fun h' => hne h'.le)
  have htop : (k ≫ f) b = ⊤ := (hk.le_iff (f b)).mp hc'
  apply hZZ' W (k ≫ f)
  refine ⟨smem_qy_restrict Z k h, ?_⟩
  rw [← hm.lift_comp (k ≫ f) htop]
  exact smem_qy_restrict Z' _ hZ'

/-- **Representability, lower part.** -/
theorem map_openOf_L {V : Chart} {q : ℚ} {f : V ⟶ U} (h : smem L V (qy q f)) :
    f (openOf L q) = ⊤ := by
  refine eq_top_of_locAt ?_
  obtain ⟨R, hR, hP⟩ := (hc.rndL V q f).mp h
  refine ⟨R, hR, fun W k hk => ?_⟩
  obtain ⟨r, hqr, hr⟩ := hP k hk
  -- locatedness over `U` for `q < r`
  obtain ⟨R', hR', hP'⟩ := hc.loc U q r (𝟙 U) hqr
  have hcov : openOf L q ⊔ openOf Up r = ⊤ := by
    apply top_unique
    rw [← mem_topology_iff.mp hR']
    refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
    rcases hP' m hm with h1 | h1
    · rw [Category.comp_id] at h1
      exact le_sup_of_le_left (le_openOf ha h1)
    · rw [Category.comp_id] at h1
      exact le_sup_of_le_right (le_openOf ha h1)
  have hbot : (k ≫ f) (openOf Up r) = ⊥ :=
    map_openOf_eq_bot L Up (fun W k' => hc.disj W r k') hr
  have := congrArg (k ≫ f) hcov
  rw [map_sup, map_top, hbot, sup_bot_eq] at this
  rw [← comp_apply]
  exact this

/-- **Representability, upper part.** -/
theorem map_openOf_U {V : Chart} {q : ℚ} {f : V ⟶ U} (h : smem Up V (qy q f)) :
    f (openOf Up q) = ⊤ := by
  refine eq_top_of_locAt ?_
  obtain ⟨R, hR, hP⟩ := (hc.rndU V q f).mp h
  refine ⟨R, hR, fun W k hk => ?_⟩
  obtain ⟨r, hrq, hr⟩ := hP k hk
  obtain ⟨R', hR', hP'⟩ := hc.loc U r q (𝟙 U) hrq
  have hcov : openOf L r ⊔ openOf Up q = ⊤ := by
    apply top_unique
    rw [← mem_topology_iff.mp hR']
    refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
    rcases hP' m hm with h1 | h1
    · rw [Category.comp_id] at h1
      exact le_sup_of_le_left (le_openOf ha h1)
    · rw [Category.comp_id] at h1
      exact le_sup_of_le_right (le_openOf ha h1)
  have hbot : (k ≫ f) (openOf L r) = ⊥ :=
    map_openOf_eq_bot Up L (fun W k' h' => hc.disj W r k' ⟨h'.2, h'.1⟩) hr
  have := congrArg (k ≫ f) hcov
  rw [map_sup, map_top, hbot, bot_sup_eq] at this
  rw [← comp_apply]
  exact this

theorem smem_L_iff {V : Chart} (q : ℚ) (f : V ⟶ U) : smem L V (qy q f) ↔ f (openOf L q) = ⊤ :=
  ⟨map_openOf_L hc, smem_of_map_openOf L⟩

theorem smem_U_iff {V : Chart} (q : ℚ) (f : V ⟶ U) : smem Up V (qy q f) ↔ f (openOf Up q) = ⊤ :=
  ⟨map_openOf_U hc, smem_of_map_openOf Up⟩

/-- **The frame-valued cut of a generalized cut.** -/
def cutModelOf : CutModel (O U) where
  L := openOf L
  U := openOf Up
  roundedL q := by
    apply le_antisymm
    · refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
      rw [hm.le_iff]
      refine eq_top_of_locAt ?_
      obtain ⟨R, hR, hP⟩ := (hc.rndL T q m).mp ha
      refine ⟨R, hR, fun W k hk => ?_⟩
      obtain ⟨r, hqr, hr⟩ := hP k hk
      apply top_unique
      rw [← map_openOf_L hc hr, comp_apply]
      exact hom_mono k (hom_mono m (le_iSup₂ (f := fun r (_ : q < r) => openOf L r) r hqr))
    · refine iSup₂_le fun r hqr => sSup_le fun a ⟨T, m, hm, ha⟩ => le_openOf hm ?_
      exact (hc.rndL T q m).mpr ⟨⊤, topology.top_mem _, fun W k _ =>
        ⟨r, hqr, smem_qy_restrict L k ha⟩⟩
  roundedU q := by
    apply le_antisymm
    · refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
      rw [hm.le_iff]
      refine eq_top_of_locAt ?_
      obtain ⟨R, hR, hP⟩ := (hc.rndU T q m).mp ha
      refine ⟨R, hR, fun W k hk => ?_⟩
      obtain ⟨r, hrq, hr⟩ := hP k hk
      apply top_unique
      rw [← map_openOf_U hc hr, comp_apply]
      exact hom_mono k (hom_mono m (le_iSup₂ (f := fun r (_ : r < q) => openOf Up r) r hrq))
    · refine iSup₂_le fun r hrq => sSup_le fun a ⟨T, m, hm, ha⟩ => le_openOf hm ?_
      exact (hc.rndU T q m).mpr ⟨⊤, topology.top_mem _, fun W k _ =>
        ⟨r, hrq, smem_qy_restrict Up k ha⟩⟩
  inhabitedL := by
    apply top_unique
    obtain ⟨R, hR, hP⟩ := hc.inhL U (𝟙 U)
    rw [← mem_topology_iff.mp hR]
    refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
    obtain ⟨q, hq⟩ := hP m hm
    rw [Category.comp_id] at hq
    exact le_iSup_of_le q (le_openOf ha hq)
  inhabitedU := by
    apply top_unique
    obtain ⟨R, hR, hP⟩ := hc.inhU U (𝟙 U)
    rw [← mem_topology_iff.mp hR]
    refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
    obtain ⟨q, hq⟩ := hP m hm
    rw [Category.comp_id] at hq
    exact le_iSup_of_le q (le_openOf ha hq)
  disjoint q := by
    by_contra hne
    obtain ⟨W, k, c, hk, hle⟩ := exists_openEmb_le hne
    apply hc.disj W q k
    refine ⟨smem_of_map_openOf L ((hk.le_iff _).mp (hle.trans inf_le_left)),
      smem_of_map_openOf Up ((hk.le_iff _).mp (hle.trans inf_le_right))⟩
  located q r hqr := by
    apply top_unique
    obtain ⟨R, hR, hP⟩ := hc.loc U q r (𝟙 U) hqr
    rw [← mem_topology_iff.mp hR]
    refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
    rcases hP m hm with h1 | h1
    · rw [Category.comp_id] at h1
      exact le_sup_of_le_left (le_openOf ha h1)
    · rw [Category.comp_id] at h1
      exact le_sup_of_le_right (le_openOf ha h1)

/-- The locale map `U → ℝ` of a generalized cut. -/
def homOfConcrete : U ⟶ real := ofFrameHom (cutModelOf hc).toHom

theorem homOfConcrete_Ioi (q : ℚ) : homOfConcrete hc (oIoi q) = openOf L q := by
  change (cutModelOf hc).toHom (oIoi q) = _
  conv_rhs => rw [show openOf L q = (cutModelOf hc).L q from rfl, ← (cutModelOf hc).ofHom_toHom]
  rfl

theorem homOfConcrete_Iio (q : ℚ) : homOfConcrete hc (oIio q) = openOf Up q := by
  change (cutModelOf hc).toHom (oIio q) = _
  conv_rhs => rw [show openOf Up q = (cutModelOf hc).U q from rfl, ← (cutModelOf hc).ofHom_toHom]
  rfl

end CutToHom

/-! ### Generalized cuts are locale maps to `ℝ` -/

/-- Generalized cuts at stage `U`: pairs `L, U ⊆ Q × yU` satisfying the internal cut
axioms. -/
def GenCut (U : Chart) : Type 1 :=
  {p : Subobject (Qs ⊗ ysh.obj U) × Subobject (Qs ⊗ ysh.obj U) // Cuts.IsGenCut ltQ p.1 p.2}

/-- The cut of a locale map. -/
def cutOfHom {U : Chart} (g : U ⟶ real) : GenCut U :=
  ⟨(lowerSub g, upperSub g), (isGenCut_iff _ _).mpr (concreteCut_ofHom g)⟩

/-- The locale map of a cut. -/
def homOfCut {U : Chart} (c : GenCut U) : U ⟶ real :=
  homOfConcrete ((isGenCut_iff c.1.1 c.1.2).mp c.2)

theorem openOf_lowerSub {U : Chart} (g : U ⟶ real) (q : ℚ) : openOf (lowerSub g) q = g (oIoi q) := by
  apply le_antisymm
  · refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
    rw [smem_lowerSub] at ha
    exact (hm.le_iff _).mpr ha
  · conv_lhs => rw [basis U (g (oIoi q))]
    refine sSup_le fun a ⟨ha, T, m, hm⟩ => le_openOf hm ?_
    rw [smem_lowerSub]
    exact (hm.le_iff _).mp ha

theorem openOf_upperSub {U : Chart} (g : U ⟶ real) (q : ℚ) : openOf (upperSub g) q = g (oIio q) := by
  apply le_antisymm
  · refine sSup_le fun a ⟨T, m, hm, ha⟩ => ?_
    rw [smem_upperSub] at ha
    exact (hm.le_iff _).mpr ha
  · conv_lhs => rw [basis U (g (oIio q))]
    refine sSup_le fun a ⟨ha, T, m, hm⟩ => le_openOf hm ?_
    rw [smem_upperSub]
    exact (hm.le_iff _).mp ha

theorem homOfCut_cutOfHom {U : Chart} (g : U ⟶ real) : homOfCut (cutOfHom g) = g := by
  have hc := (isGenCut_iff (cutOfHom g).1.1 (cutOfHom g).1.2).mp (cutOfHom g).2
  change homOfConcrete hc = g
  apply frameHom_ext_rat
  · intro q
    exact (homOfConcrete_Ioi hc q).trans (openOf_lowerSub g q)
  · intro q
    exact (homOfConcrete_Iio hc q).trans (openOf_upperSub g q)

theorem cutOfHom_homOfCut {U : Chart} (c : GenCut U) : cutOfHom (homOfCut c) = c := by
  have hc := (isGenCut_iff c.1.1 c.1.2).mp c.2
  apply Subtype.ext
  apply Prod.ext
  · refine (eq_ofPred (S := c.1.1) (isLocalPred_lowerPred (homOfCut c)) fun V p => ?_).symm
    change smem c.1.1 V (qy p.1 p.2) ↔ (secHom p.2 ≫ homOfConcrete hc) (oIoi ((toQ p.1 : ℚ) : ℝ)) = ⊤
    rw [comp_apply, homOfConcrete_Ioi]
    exact smem_L_iff hc p.1 p.2
  · refine (eq_ofPred (S := c.1.2) (isLocalPred_upperPred (homOfCut c)) fun V p => ?_).symm
    change smem c.1.2 V (qy p.1 p.2) ↔ (secHom p.2 ≫ homOfConcrete hc) (oIio ((toQ p.1 : ℚ) : ℝ)) = ⊤
    rw [comp_apply, homOfConcrete_Iio]
    exact smem_U_iff hc p.1 p.2

/-- **Generalized cuts at `U` are exactly the locale maps `U → ℝ`.** -/
def cutEquiv (U : Chart) : GenCut U ≃ (U ⟶ real) where
  toFun := homOfCut
  invFun := cutOfHom
  left_inv := cutOfHom_homOfCut
  right_inv := homOfCut_cutOfHom

/-- **TypeTopology's form of disjointness.** For every generalized cut, `p ∈ L` and
`q ∈ U` at a stage force `p < q`. -/
theorem GenCut.lt_of_mem {U : Chart} (c : GenCut U) {V : Chart} (f : V ⟶ U) {p q : ℚ}
    (hp : smem c.1.1 V (qy p f)) (hq : smem c.1.2 V (qy q f)) : p < q := by
  rw [← cutOfHom_homOfCut c] at hp hq
  change smem (lowerSub (homOfCut c)) V (qy p f) at hp
  change smem (upperSub (homOfCut c)) V (qy q f) at hq
  rw [smem_lowerSub] at hp
  rw [smem_upperSub] at hq
  by_contra hle
  rw [not_lt] at hle
  have : (f ≫ homOfCut c) (oIoi p ⊓ oIio q) = ⊤ := by rw [map_inf, hp, hq, inf_idem]
  have e : oIoi (p : ℝ) ⊓ oIio q = ⊥ := by
    refine le_antisymm (fun x hx => ?_) bot_le
    have h1 : (p : ℝ) < x := hx.1
    have h2 : x < (q : ℝ) := hx.2
    have : (q : ℝ) ≤ p := by exact_mod_cast hle
    linarith
  rw [e, map_bot] at this
  exact bot_ne_top V this

/-- Restriction of cuts: pullback along `Q × y h`. -/
theorem lowerSub_pullback {U U' : Chart} (g : U ⟶ real) (h : U' ⟶ U) :
    (Subobject.pullback (Qs ◁ ysh.map h)).obj (lowerSub g) = lowerSub (h ≫ g) :=
  eq_ofPred _ fun V p => by
    rw [smem_pullback, lowerSub, smem_ofPred]
    exact Iff.rfl

theorem upperSub_pullback {U U' : Chart} (g : U ⟶ real) (h : U' ⟶ U) :
    (Subobject.pullback (Qs ◁ ysh.map h)).obj (upperSub g) = upperSub (h ≫ g) :=
  eq_ofPred _ fun V p => by
    rw [smem_pullback, upperSub, smem_ofPred]
    exact Iff.rfl

end Chart

end PointlessEnd
