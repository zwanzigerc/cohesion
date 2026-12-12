import RealContinuity.SheafLogic

/-!
# Generalized Dedekind cuts in the countermodel

With `Q = Δℚ` and its order `ltQ ⊆ Q × Q`, the cut axioms `Cuts.IsGenCut` for a pair
of subobjects `L, U ⊆ Q × yU` become explicit statements about the local predicates

  `L(q, f)`, `U(q, f)`   for rationals `q` and maps `f : V → U`,

with existence and disjunction interpreted *locally* (on covering sieves):
`isGenCut_iff`.

* A continuous `g : U → ℝ` gives the cut `L(q,f) ⟺ q < g ∘ f`, `U(q,f) ⟺ g ∘ f < q`.
  Inhabitedness, roundedness and locatedness are witnessed by ordinary open covers,
  refined to connected open stages.
* Conversely, at the point stage every covering sieve is maximal, so the point values
  of a generalized cut are classical Dedekind cuts, hence real numbers `g(u)`.
  **Continuity of `g`.** Locatedness gives covering sieves, and their arrows are open
  maps.
* **The cut is determined by `g`** (tightness through points). If `q < g(f v)` for
  every point `v`, pick `q < r < g(f v)`. Locatedness gives a covering sieve whose
  arrows each satisfy `L(q, ·)` or `U(r, ·)`. At the arrow through `v`, the second
  alternative fails at the point `v`. So `L(q, ·)` holds on a covering family, and
  hence `L(q, f)` holds by local character. Arbitrary subsheaves are not determined
  by their points; this argument uses locatedness, not point sets alone.

The result is a bijection `GenCut U ≃ C(U, ℝ)`, natural in `U`.
-/

noncomputable section

open Set Topology Filter CategoryTheory Limits Opposite MonoidalCategory

namespace RealContinuity

namespace Stage

/-! ### The rationals and their order -/

/-- `Q = Δℚ`. -/
abbrev Qs : Sh := disc.obj ℚ

/-- A section of `Δℚ` is a rational. -/
def toQ {V : Stage} (x : Sec Qs V) : ℚ := x

/-- The order predicate on `Q × Q`. -/
def ltPred : SecPred (Qs ⊗ Qs) := fun _ p => toQ p.1 < toQ p.2

theorem isLocalPred_ltPred : IsLocalPred ltPred where
  restrict := fun _ _ _ _ h => h
  loc := fun V p ⟨R, hR, h⟩ => by
    obtain ⟨W, f, hf⟩ := cover_nonempty hR
    exact h f hf

/-- The strict order `<` of `Δℚ`, as a subobject of `Q × Q`. -/
def ltQ : Subobject (Qs ⊗ Qs) := ofPred ltPred isLocalPred_ltPred

theorem smem_ltQ {V : Stage} (p : Sec (Qs ⊗ Qs) V) : smem ltQ V p ↔ toQ p.1 < toQ p.2 :=
  smem_ofPred isLocalPred_ltPred

theorem smem_ltQ' {V : Stage} (q r : ℚ) : smem ltQ V ((q, r) : ℚ × ℚ) ↔ q < r :=
  smem_ofPred isLocalPred_ltPred

/-! ### Local statements over a stage -/

/-- `P` holds on a covering sieve of `V`. -/
def LocAt (V : Stage) (P : ∀ W : Stage, (W ⟶ V) → Prop) : Prop :=
  ∃ R : Sieve V, R ∈ topology V ∧ ∀ ⦃W⦄ (h : W ⟶ V), R h → P W h

/-- A section `(q, f)` of `Q × yU`. -/
def qy {U V : Stage} (q : ℚ) (f : V ⟶ U) : Sec (Qs ⊗ ysh.obj U) V := (q, f)

/-- A section `(q, r, f)` of `Q × (Q × yU)`. -/
def qqy {U V : Stage} (q r : ℚ) (f : V ⟶ U) : Sec (Qs ⊗ (Qs ⊗ ysh.obj U)) V := (q, (r, f))

theorem res_qy {U V W : Stage} (h : W ⟶ V) (q : ℚ) (f : V ⟶ U) :
    res _ h (qy q f) = qy q (h ≫ f) := rfl

theorem res_qqy {U V W : Stage} (h : W ⟶ V) (q r : ℚ) (f : V ⟶ U) :
    res _ h (qqy q r f) = qqy q r (h ≫ f) := rfl

theorem sec_qy {U V : Stage} (p : Sec (Qs ⊗ ysh.obj U) V) : p = qy p.1 p.2 := rfl

theorem sec_qqy {U V : Stage} (p : Sec (Qs ⊗ (Qs ⊗ ysh.obj U)) V) : p = qqy p.1 p.2.1 p.2.2 := rfl

/-! ### The cut axioms, explicitly -/

section IsGenCut

variable {U : Stage}

theorem inh_iff (L : Subobject (Qs ⊗ ysh.obj U)) :
    (Subobject.exists (Cuts.dropQ (Q := Qs) (ysh.obj U))).obj L = ⊤ ↔
      ∀ (V : Stage) (f : V ⟶ U), LocAt V fun W h => ∃ q, smem L W (qy q (h ≫ f)) := by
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

theorem liftPred_keepFirst {V : Stage} (Z : Subobject (Qs ⊗ (Qs ⊗ ysh.obj U))) (q : ℚ)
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
theorem smem_rounded {V : Stage} (Z : Subobject (Qs ⊗ ysh.obj U))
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
      ∀ (V : Stage) (q : ℚ) (f : V ⟶ U),
        smem L V (qy q f) ↔ LocAt V fun W h => ∃ r, q < r ∧ smem L W (qy r (h ≫ f)) := by
  have key : ∀ (V : Stage) (q : ℚ) (f : V ⟶ U),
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
      ∀ (V : Stage) (q : ℚ) (f : V ⟶ U),
        smem Up V (qy q f) ↔ LocAt V fun W h => ∃ r, r < q ∧ smem Up W (qy r (h ≫ f)) := by
  have key : ∀ (V : Stage) (q : ℚ) (f : V ⟶ U),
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
    L ⊓ Up = ⊥ ↔ ∀ (V : Stage) (q : ℚ) (f : V ⟶ U), ¬ (smem L V (qy q f) ∧ smem Up V (qy q f)) := by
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
      ∀ (V : Stage) (q r : ℚ) (f : V ⟶ U), q < r →
        LocAt V fun W h => smem L W (qy q (h ≫ f)) ∨ smem Up W (qy r (h ≫ f)) := by
  have hlt : ∀ (V : Stage) (q r : ℚ) (f : V ⟶ U),
      smem ((Subobject.pullback (Cuts.pairQR (Q := Qs) (ysh.obj U))).obj ltQ) V (qqy q r f) ↔
        q < r := by
    intro V q r f
    rw [smem_pullback]
    exact smem_ltQ' q r
  have hsup : ∀ (V : Stage) (q r : ℚ) (f : V ⟶ U),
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
structure ConcreteCut (U : Stage) (L Up : Subobject (Qs ⊗ ysh.obj U)) : Prop where
  inhL : ∀ (V : Stage) (f : V ⟶ U), LocAt V fun W h => ∃ q, smem L W (qy q (h ≫ f))
  inhU : ∀ (V : Stage) (f : V ⟶ U), LocAt V fun W h => ∃ q, smem Up W (qy q (h ≫ f))
  rndL : ∀ (V : Stage) (q : ℚ) (f : V ⟶ U),
    smem L V (qy q f) ↔ LocAt V fun W h => ∃ r, q < r ∧ smem L W (qy r (h ≫ f))
  rndU : ∀ (V : Stage) (q : ℚ) (f : V ⟶ U),
    smem Up V (qy q f) ↔ LocAt V fun W h => ∃ r, r < q ∧ smem Up W (qy r (h ≫ f))
  disj : ∀ (V : Stage) (q : ℚ) (f : V ⟶ U), ¬ (smem L V (qy q f) ∧ smem Up V (qy q f))
  loc : ∀ (V : Stage) (q r : ℚ) (f : V ⟶ U), q < r →
    LocAt V fun W h => smem L W (qy q (h ≫ f)) ∨ smem Up W (qy r (h ≫ f))

/-- **The internal cut axioms, explicitly.** -/
theorem isGenCut_iff {U : Stage} (L Up : Subobject (Qs ⊗ ysh.obj U)) :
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

/-! ### Local statements from open neighbourhoods, and at the point -/

/-- A precomposition-closed property of maps into `V` holding for every map into some
open neighbourhood of each point holds on a covering sieve. -/
theorem locAt_of_nhds {V : Stage} {P : ∀ W : Stage, (W ⟶ V) → Prop}
    (hP : ∀ ⦃W W' : Stage⦄ (k : W' ⟶ W) (h : W ⟶ V), P W h → P W' (k ≫ h))
    (hloc : ∀ v : V.X, ∃ O : Set V.X, IsOpen O ∧ v ∈ O ∧
      ∀ ⦃W : Stage⦄ (h : W ⟶ V), (∀ w, h w ∈ O) → P W h) : LocAt V P := by
  let R : Sieve V := {
    arrows := fun W h => P W h
    downward_closed := fun {_ _ _} hf k => hP k _ hf }
  refine ⟨R, ?_, fun W h hh => hh⟩
  intro v
  obtain ⟨O, hO, hvO, hPO⟩ := hloc v
  obtain ⟨O', hO', hc, hvO', hO'O⟩ := exists_opn (hO.mem_nhds hvO)
  refine ⟨opn V O' hO' hc, opnIncl V O' hO' hc, ?_, isH_opnIncl V O' hO' hc, ?_⟩
  · apply hPO
    intro w
    apply hO'O
    have := mem_range_self (f := opnIncl V O' hO' hc) w
    rwa [range_opnIncl] at this
  · rw [range_opnIncl]; exact hvO'

/-- Covering families pass through every point. -/
theorem locAt_point_mem {V : Stage} {P : ∀ W : Stage, (W ⟶ V) → Prop} (h : LocAt V P)
    (v : V.X) : ∃ (W : Stage) (k : W ⟶ V) (w : W.X), P W k ∧ k w = v ∧ IsH k := by
  obtain ⟨R, hR, hP⟩ := h
  obtain ⟨W, k, hk, hH, w, hw⟩ := (mem_topology.mp hR) v
  exact ⟨W, k, w, hP k hk, hw, hH⟩

/-- At the point, local statements are global. -/
theorem locAt_point {P : ∀ W : Stage, (W ⟶ point) → Prop} (h : LocAt point P) :
    P point (𝟙 point) := by
  obtain ⟨R, hR, hP⟩ := h
  exact hP _ (point_cover hR)

theorem smem_qy_restrict {U V W : Stage} (L : Subobject (Qs ⊗ ysh.obj U)) (k : W ⟶ V) {q : ℚ}
    {f : V ⟶ U} (h : smem L V (qy q f)) : smem L W (qy q (k ≫ f)) :=
  smem_restrict L k _ h

/-! ### Classical cuts -/

/-- A classical two-sided Dedekind cut of `ℚ` is the cut of the supremum of its lower part. -/
theorem classical_cut {Lc Uc : Set ℚ} (hL : Lc.Nonempty) (hU : Uc.Nonempty)
    (rL : ∀ q, q ∈ Lc ↔ ∃ r, q < r ∧ r ∈ Lc) (rU : ∀ q, q ∈ Uc ↔ ∃ r, r < q ∧ r ∈ Uc)
    (dj : ∀ q, ¬ (q ∈ Lc ∧ q ∈ Uc)) (lc : ∀ q r, q < r → q ∈ Lc ∨ r ∈ Uc) :
    (∀ q : ℚ, q ∈ Lc ↔ (q : ℝ) < sSup ((↑) '' Lc : Set ℝ)) ∧
      (∀ q : ℚ, q ∈ Uc ↔ sSup ((↑) '' Lc : Set ℝ) < q) := by
  have hlt : ∀ q r, q ∈ Lc → r ∈ Uc → q < r := by
    intro q r hq hr
    by_contra hrq
    push Not at hrq
    rcases lt_or_eq_of_le hrq with h | h
    · exact dj r ⟨(rL r).mpr ⟨q, h, hq⟩, hr⟩
    · exact dj q ⟨hq, h ▸ hr⟩
  obtain ⟨u, hu⟩ := hU
  have hbdd : BddAbove ((↑) '' Lc : Set ℝ) := ⟨u, by
    rintro _ ⟨q, hq, rfl⟩; exact_mod_cast (hlt q u hq hu).le⟩
  have hne : ((↑) '' Lc : Set ℝ).Nonempty := hL.image _
  set x := sSup ((↑) '' Lc : Set ℝ)
  have h1 : ∀ q : ℚ, q ∈ Lc → (q : ℝ) < x := by
    intro q hq
    obtain ⟨r, hqr, hr⟩ := (rL q).mp hq
    exact lt_of_lt_of_le (by exact_mod_cast hqr) (le_csSup hbdd ⟨r, hr, rfl⟩)
  refine ⟨fun q => ⟨h1 q, fun hq => ?_⟩, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · obtain ⟨_, ⟨r, hr, rfl⟩, hqr⟩ := exists_lt_of_lt_csSup hne hq
    exact (rL q).mpr ⟨r, by exact_mod_cast hqr, hr⟩
  · obtain ⟨r, hrq, hr⟩ := (rU q).mp hq
    refine lt_of_le_of_lt (b := (r : ℝ)) (csSup_le hne ?_) (by exact_mod_cast hrq)
    rintro _ ⟨p, hp, rfl⟩
    exact_mod_cast (hlt p r hp hr).le
  · obtain ⟨r, hxr, hrq⟩ := exists_rat_btwn hq
    rcases lc r q (by exact_mod_cast hrq) with h | h
    · exact absurd (h1 r h) (not_lt.mpr hxr.le)
    · exact h

theorem real_eq_of_rat_lt_iff {x y : ℝ} (h : ∀ q : ℚ, (q : ℝ) < x ↔ (q : ℝ) < y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hxy | hxy
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
    exact absurd ((h q).mpr h2) (not_lt.mpr h1.le)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
    exact absurd ((h q).mp h2) (not_lt.mpr h1.le)

/-! ### From generalized cuts to continuous functions -/

section CutToFun

variable {U : Stage} {L Up : Subobject (Qs ⊗ ysh.obj U)} (hc : ConcreteCut U L Up)
include hc

/-- The lower point values. -/
def lowerAt (L : Subobject (Qs ⊗ ysh.obj U)) (u : U.X) : Set ℚ :=
  {q | smem L point (qy q (pointAt u))}

omit hc in
theorem lowerAt_restrict {V : Stage} {q : ℚ} {f : V ⟶ U} (h : smem L V (qy q f)) (v : V.X) :
    q ∈ lowerAt L (f v) := by
  have := smem_qy_restrict L (pointAt v) h
  rwa [pointAt_comp] at this

omit hc in
theorem lowerAt_restrict' {Z : Subobject (Qs ⊗ ysh.obj U)} {V : Stage} {q : ℚ} {f : V ⟶ U}
    (h : smem Z V (qy q f)) (v : V.X) : q ∈ lowerAt Z (f v) := by
  have := smem_qy_restrict Z (pointAt v) h
  rwa [pointAt_comp] at this

theorem point_inhL (u : U.X) : (lowerAt L u).Nonempty := by
  have := locAt_point (hc.inhL point (pointAt u))
  rw [Category.id_comp] at this
  exact this

theorem point_inhU (u : U.X) : (lowerAt Up u).Nonempty := by
  have := locAt_point (hc.inhU point (pointAt u))
  rw [Category.id_comp] at this
  exact this

theorem point_rndL (u : U.X) (q : ℚ) : q ∈ lowerAt L u ↔ ∃ r, q < r ∧ r ∈ lowerAt L u := by
  constructor
  · intro h
    have := locAt_point ((hc.rndL point q (pointAt u)).mp h)
    rw [Category.id_comp] at this
    exact this
  · rintro ⟨r, hqr, hr⟩
    refine (hc.rndL point q (pointAt u)).mpr ⟨⊤, topology.top_mem _, fun W k _ => ⟨r, hqr, ?_⟩⟩
    exact smem_qy_restrict L k hr

theorem point_rndU (u : U.X) (q : ℚ) : q ∈ lowerAt Up u ↔ ∃ r, r < q ∧ r ∈ lowerAt Up u := by
  constructor
  · intro h
    have := locAt_point ((hc.rndU point q (pointAt u)).mp h)
    rw [Category.id_comp] at this
    exact this
  · rintro ⟨r, hqr, hr⟩
    refine (hc.rndU point q (pointAt u)).mpr ⟨⊤, topology.top_mem _, fun W k _ => ⟨r, hqr, ?_⟩⟩
    exact smem_qy_restrict Up k hr

theorem point_disj (u : U.X) (q : ℚ) : ¬ (q ∈ lowerAt L u ∧ q ∈ lowerAt Up u) :=
  hc.disj point q (pointAt u)

theorem point_loc (u : U.X) (q r : ℚ) (hqr : q < r) : q ∈ lowerAt L u ∨ r ∈ lowerAt Up u := by
  have := locAt_point (hc.loc point q r (pointAt u) hqr)
  rw [Category.id_comp] at this
  exact this

/-- The real value of the cut at a point. -/
def cutVal (L : Subobject (Qs ⊗ ysh.obj U)) (u : U.X) : ℝ := sSup ((↑) '' lowerAt L u : Set ℝ)

theorem cutVal_spec (u : U.X) :
    (∀ q : ℚ, q ∈ lowerAt L u ↔ (q : ℝ) < cutVal L u) ∧
      (∀ q : ℚ, q ∈ lowerAt Up u ↔ cutVal L u < q) :=
  classical_cut (point_inhL hc u) (point_inhU hc u) (point_rndL hc u) (point_rndU hc u)
    (point_disj hc u) (point_loc hc u)

/-- **The lower part is determined by the point values.** -/
theorem smem_L_iff {V : Stage} (q : ℚ) (f : V ⟶ U) :
    smem L V (qy q f) ↔ ∀ v : V.X, (q : ℝ) < cutVal L (f v) := by
  constructor
  · intro h v
    exact ((cutVal_spec hc (f v)).1 q).mp (lowerAt_restrict h v)
  · intro h
    apply smem_loc L
    let S : Sieve V := {
      arrows := fun W k => smem L W (qy q (k ≫ f))
      downward_closed := fun {_ _ k} hk k' => by
        rw [Category.assoc]; exact smem_qy_restrict L k' hk }
    refine ⟨S, ?_, fun W k hk => hk⟩
    intro v
    obtain ⟨r, hqr, hr⟩ := exists_rat_btwn (h v)
    obtain ⟨W, k, w, hk, hkw, hH⟩ := locAt_point_mem (hc.loc V q r f (by exact_mod_cast hqr)) v
    refine ⟨W, k, ?_, hH, w, hkw⟩
    rcases hk with hk | hk
    · exact hk
    · exfalso
      have := lowerAt_restrict' hk w
      rw [Stage.comp_apply, hkw] at this
      exact absurd ((cutVal_spec hc (f v)).2 r |>.mp this) (not_lt.mpr hr.le)

/-- **The upper part is determined by the point values.** -/
theorem smem_U_iff {V : Stage} (q : ℚ) (f : V ⟶ U) :
    smem Up V (qy q f) ↔ ∀ v : V.X, cutVal L (f v) < q := by
  constructor
  · intro h v
    exact ((cutVal_spec hc (f v)).2 q).mp (lowerAt_restrict' h v)
  · intro h
    apply smem_loc Up
    let S : Sieve V := {
      arrows := fun W k => smem Up W (qy q (k ≫ f))
      downward_closed := fun {_ _ k} hk k' => by
        rw [Category.assoc]; exact smem_qy_restrict Up k' hk }
    refine ⟨S, ?_, fun W k hk => hk⟩
    intro v
    obtain ⟨r, hr, hrq⟩ := exists_rat_btwn (h v)
    obtain ⟨W, k, w, hk, hkw, hH⟩ := locAt_point_mem (hc.loc V r q f (by exact_mod_cast hrq)) v
    refine ⟨W, k, ?_, hH, w, hkw⟩
    rcases hk with hk | hk
    · exfalso
      have := lowerAt_restrict hk w
      rw [Stage.comp_apply, hkw] at this
      exact absurd ((cutVal_spec hc (f v)).1 r |>.mp this) (not_lt.mpr hr.le)
    · exact hk

/-- **The point values are continuous** (locatedness and open covering maps). -/
theorem continuous_cutVal : Continuous (cutVal L) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨a', haa', ha'⟩ := exists_rat_btwn ha
    obtain ⟨b', hab', hb'⟩ := exists_rat_btwn ha'
    obtain ⟨W, k, w, hk, hkw, hH⟩ :=
      locAt_point_mem (hc.loc U a' b' (𝟙 U) (by exact_mod_cast hab')) u₀
    rcases hk with hk | hk
    · rw [Category.comp_id] at hk
      have hgt := (smem_L_iff hc a' k).mp hk
      have hopen : IsOpen (range k) := hH.isOpenMap.isOpen_range
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨w, hkw⟩) ?_
      rintro _ ⟨w', rfl⟩
      exact haa'.trans (hgt w')
    · exfalso
      rw [Category.comp_id] at hk
      have := (smem_U_iff hc b' k).mp hk w
      rw [hkw] at this
      exact absurd this (not_lt.mpr hb'.le)
  · intro b hb
    obtain ⟨b', hb', hbb'⟩ := exists_rat_btwn hb
    obtain ⟨a', ha', hab'⟩ := exists_rat_btwn hb'
    obtain ⟨W, k, w, hk, hkw, hH⟩ :=
      locAt_point_mem (hc.loc U a' b' (𝟙 U) (by exact_mod_cast hab')) u₀
    rcases hk with hk | hk
    · exfalso
      rw [Category.comp_id] at hk
      have := (smem_L_iff hc a' k).mp hk w
      rw [hkw] at this
      exact absurd this (not_lt.mpr ha'.le)
    · rw [Category.comp_id] at hk
      have hlt := (smem_U_iff hc b' k).mp hk
      have hopen : IsOpen (range k) := hH.isOpenMap.isOpen_range
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨w, hkw⟩) ?_
      rintro _ ⟨w', rfl⟩
      exact (hlt w').trans hbb'

end CutToFun

/-! ### From continuous functions to generalized cuts -/

section FunToCut

variable {U : Stage} (g : C(U.X, ℝ))

/-- `L_g(q, f) ⟺ q < g ∘ f`. -/
def lowerPred : SecPred (Qs ⊗ ysh.obj U) :=
  fun V p => ∀ v : V.X, ((toQ p.1 : ℚ) : ℝ) < g (secHom p.2 v)

/-- `U_g(q, f) ⟺ g ∘ f < q`. -/
def upperPred : SecPred (Qs ⊗ ysh.obj U) :=
  fun V p => ∀ v : V.X, g (secHom p.2 v) < ((toQ p.1 : ℚ) : ℝ)

theorem isLocalPred_lowerPred : IsLocalPred (lowerPred g) where
  restrict := fun _ _ k _ h w => h (k w)
  loc := fun V p ⟨R, hR, h⟩ v => by
    obtain ⟨W, k, hk, -, w, hkw⟩ := (mem_topology.mp hR) v
    have := h k hk w
    rw [← hkw]
    exact this

theorem isLocalPred_upperPred : IsLocalPred (upperPred g) where
  restrict := fun _ _ k _ h w => h (k w)
  loc := fun V p ⟨R, hR, h⟩ v => by
    obtain ⟨W, k, hk, -, w, hkw⟩ := (mem_topology.mp hR) v
    have := h k hk w
    rw [← hkw]
    exact this

/-- The lower subobject of `g`. -/
def lowerSub : Subobject (Qs ⊗ ysh.obj U) := ofPred (lowerPred g) (isLocalPred_lowerPred g)

/-- The upper subobject of `g`. -/
def upperSub : Subobject (Qs ⊗ ysh.obj U) := ofPred (upperPred g) (isLocalPred_upperPred g)

theorem smem_lowerSub {V : Stage} (q : ℚ) (f : V ⟶ U) :
    smem (lowerSub g) V (qy q f) ↔ ∀ v, (q : ℝ) < g (f v) :=
  smem_ofPred _

theorem smem_upperSub {V : Stage} (q : ℚ) (f : V ⟶ U) :
    smem (upperSub g) V (qy q f) ↔ ∀ v, g (f v) < q :=
  smem_ofPred _

/-- The function `g` gives a generalized cut: the axioms are witnessed by ordinary open
covers, refined to connected open stages. -/
theorem concreteCut_ofFun : ConcreteCut U (lowerSub g) (upperSub g) := by
  have hcont : ∀ {V : Stage} (f : V ⟶ U), Continuous fun v => g (f v) :=
    fun f => g.continuous.comp (hom_continuous f)
  refine ⟨fun V f => ?_, fun V f => ?_, fun V q f => ?_, fun V q f => ?_, fun V q f => ?_,
    fun V q r f hqr => ?_⟩
  · refine locAt_of_nhds (fun W W' k h ⟨q, hq⟩ => ⟨q, ?_⟩) fun v => ?_
    · rw [Category.assoc]; exact smem_qy_restrict _ k hq
    · obtain ⟨q, hq⟩ := exists_rat_lt (g (f v))
      refine ⟨(fun v => g (f v)) ⁻¹' Ioi q, isOpen_Ioi.preimage (hcont f), hq, fun W h hh => ?_⟩
      exact ⟨q, (smem_lowerSub g q _).mpr fun w => hh w⟩
  · refine locAt_of_nhds (fun W W' k h ⟨q, hq⟩ => ⟨q, ?_⟩) fun v => ?_
    · rw [Category.assoc]; exact smem_qy_restrict _ k hq
    · obtain ⟨q, hq⟩ := exists_rat_gt (g (f v))
      refine ⟨(fun v => g (f v)) ⁻¹' Iio q, isOpen_Iio.preimage (hcont f), hq, fun W h hh => ?_⟩
      exact ⟨q, (smem_upperSub g q _).mpr fun w => hh w⟩
  · rw [smem_lowerSub]
    constructor
    · intro h
      refine locAt_of_nhds (fun W W' k h' ⟨r, hqr, hr⟩ => ⟨r, hqr, ?_⟩) fun v => ?_
      · rw [Category.assoc]; exact smem_qy_restrict _ k hr
      · obtain ⟨r, hqr, hr⟩ := exists_rat_btwn (h v)
        refine ⟨(fun v => g (f v)) ⁻¹' Ioi r, isOpen_Ioi.preimage (hcont f), hr,
          fun W k hk => ⟨r, by exact_mod_cast hqr, (smem_lowerSub g r _).mpr fun w => hk w⟩⟩
    · intro h v
      obtain ⟨W, k, w, ⟨r, hqr, hr⟩, hkw, -⟩ := locAt_point_mem h v
      have := (smem_lowerSub g r _).mp hr w
      rw [Stage.comp_apply, hkw] at this
      exact lt_trans (by exact_mod_cast hqr) this
  · rw [smem_upperSub]
    constructor
    · intro h
      refine locAt_of_nhds (fun W W' k h' ⟨r, hqr, hr⟩ => ⟨r, hqr, ?_⟩) fun v => ?_
      · rw [Category.assoc]; exact smem_qy_restrict _ k hr
      · obtain ⟨r, hr, hrq⟩ := exists_rat_btwn (h v)
        refine ⟨(fun v => g (f v)) ⁻¹' Iio r, isOpen_Iio.preimage (hcont f), hr,
          fun W k hk => ⟨r, by exact_mod_cast hrq, (smem_upperSub g r _).mpr fun w => hk w⟩⟩
    · intro h v
      obtain ⟨W, k, w, ⟨r, hrq, hr⟩, hkw, -⟩ := locAt_point_mem h v
      have := (smem_upperSub g r _).mp hr w
      rw [Stage.comp_apply, hkw] at this
      exact lt_trans this (by exact_mod_cast hrq)
  · rw [smem_lowerSub, smem_upperSub]
    rintro ⟨h1, h2⟩
    obtain ⟨v⟩ := (inferInstance : Nonempty V.X)
    exact lt_asymm (h1 v) (h2 v)
  · refine locAt_of_nhds (fun W W' k h' hh => ?_) fun v => ?_
    · rcases hh with hh | hh
      · left; rw [Category.assoc]; exact smem_qy_restrict _ k hh
      · right; rw [Category.assoc]; exact smem_qy_restrict _ k hh
    · by_cases hv : (q : ℝ) < g (f v)
      · refine ⟨(fun v => g (f v)) ⁻¹' Ioi q, isOpen_Ioi.preimage (hcont f), hv,
          fun W k hk => Or.inl ((smem_lowerSub g q _).mpr fun w => hk w)⟩
      · have hv' : g (f v) < r := lt_of_le_of_lt (not_lt.mp hv) (by exact_mod_cast hqr)
        refine ⟨(fun v => g (f v)) ⁻¹' Iio r, isOpen_Iio.preimage (hcont f), hv',
          fun W k hk => Or.inr ((smem_upperSub g r _).mpr fun w => hk w)⟩

end FunToCut

/-! ### Generalized cuts are continuous real functions -/

/-- Generalized cuts at stage `U`: pairs `L, U ⊆ Q × yU` satisfying the internal cut
axioms. -/
def GenCut (U : Stage) : Type 1 :=
  {p : Subobject (Qs ⊗ ysh.obj U) × Subobject (Qs ⊗ ysh.obj U) // Cuts.IsGenCut ltQ p.1 p.2}

/-- The cut of a continuous function. -/
def cutOfFun {U : Stage} (g : C(U.X, ℝ)) : GenCut U :=
  ⟨(lowerSub g, upperSub g), (isGenCut_iff _ _).mpr (concreteCut_ofFun g)⟩

/-- The point values of a cut. -/
def funOfCut {U : Stage} (c : GenCut U) : C(U.X, ℝ) :=
  ⟨cutVal c.1.1, continuous_cutVal ((isGenCut_iff c.1.1 c.1.2).mp c.2)⟩

theorem funOfCut_cutOfFun {U : Stage} (g : C(U.X, ℝ)) : funOfCut (cutOfFun g) = g := by
  have hc := (isGenCut_iff (cutOfFun g).1.1 (cutOfFun g).1.2).mp (cutOfFun g).2
  ext u
  apply real_eq_of_rat_lt_iff
  intro q
  change (q : ℝ) < cutVal (cutOfFun g).1.1 u ↔ _
  rw [← (cutVal_spec hc u).1 q]
  change smem (lowerSub g) point (qy q (pointAt u)) ↔ _
  rw [smem_lowerSub]
  exact ⟨fun h => h default, fun h _ => h⟩

theorem cutOfFun_funOfCut {U : Stage} (c : GenCut U) : cutOfFun (funOfCut c) = c := by
  have hc := (isGenCut_iff c.1.1 c.1.2).mp c.2
  apply Subtype.ext
  apply Prod.ext
  · exact (eq_ofPred (S := c.1.1) (isLocalPred_lowerPred (funOfCut c))
      fun V p => smem_L_iff hc p.1 p.2).symm
  · exact (eq_ofPred (S := c.1.2) (isLocalPred_upperPred (funOfCut c))
      fun V p => smem_U_iff hc p.1 p.2).symm

/-- **Generalized cuts at `U` are exactly the continuous maps `U → ℝ`.** -/
def cutEquiv (U : Stage) : GenCut U ≃ C(U.X, ℝ) where
  toFun := funOfCut
  invFun := cutOfFun
  left_inv := cutOfFun_funOfCut
  right_inv := funOfCut_cutOfFun

/-- **TypeTopology's form of disjointness.** For every generalized cut, `p ∈ L` and `q ∈ U`
at a stage force `p < q`. (The cut axioms state disjointness as `¬ (q ∈ L ∧ q ∈ U)`.) -/
theorem GenCut.lt_of_mem {U : Stage} (c : GenCut U) {V : Stage} (f : V ⟶ U) {p q : ℚ}
    (hp : smem c.1.1 V (qy p f)) (hq : smem c.1.2 V (qy q f)) : p < q := by
  have hc := (isGenCut_iff c.1.1 c.1.2).mp c.2
  obtain ⟨v⟩ := (inferInstance : Nonempty V.X)
  have h1 := (smem_L_iff hc p f).mp hp v
  have h2 := (smem_U_iff hc q f).mp hq v
  exact_mod_cast h1.trans h2

/-- Restriction of cuts: pullback along `Q × y h`. -/
theorem lowerSub_pullback {U U' : Stage} (g : C(U.X, ℝ)) (h : U' ⟶ U) :
    (Subobject.pullback (Qs ◁ ysh.map h)).obj (lowerSub g) = lowerSub (g.comp (toCont h)) :=
  eq_ofPred _ fun V p => by
    rw [smem_pullback]
    exact smem_ofPred _

theorem upperSub_pullback {U U' : Stage} (g : C(U.X, ℝ)) (h : U' ⟶ U) :
    (Subobject.pullback (Qs ◁ ysh.map h)).obj (upperSub g) = upperSub (g.comp (toCont h)) :=
  eq_ofPred _ fun V p => by
    rw [smem_pullback]
    exact smem_ofPred _

end Stage

end RealContinuity
