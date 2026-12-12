import PointlessEnd.RealOrder

/-!
# The witnesses `X`, `t`, `B` and the five conditions

* `X = y(L_⊤)`, the sheaf represented by the pointless-end locale with `e = ⊤`;
* `u = (⊤, ⊥)`, its collar, a proper open (`u_ne_top`);
* `t : X ⟶ R_D`, the coordinate, through `R_D ≅ yℝ`;
* `B ⊆ X × Δ(List Bool)`, the subobject whose fibre at a word `s` is the open subobject of
  `B_s = (⊤, c'_s)`, `c'_s` the complement of the cylinder of `s`. `B` is an actual
  subobject (a local predicate on sections, natural in all chart maps).

**Categorical readings**

* B1 (`B1_root`): `[B(−, [])] = [0 < t] = openSub u`;
* B2 (`B2_splitting`): `[B(−, s)] = [B(−, s⌢0)] ⊓ [B(−, s⌢1)]`;
* B3 (`B3_cover`): `[B(−, s⌢0)] ⊔ [B(−, s⌢1)] = ⊤`;
* B4 (`B4_bar`): the subobject `{(α, x) | ∃ n, B(x, α↾n)}` of `Δ(Bool^ℕ) × X`, built with the
  internal `∃` over `Δℕ`, is `⊤`: valid for all generalized sequences (sections of
  `Δ(Bool^ℕ)` over a chart are single external sequences); also its `∀ α` closure is `⊤`;
* B5 (`B5_proper`): `[∀ x : X, 0 < t x] = ⊥` in `Sub(1)`;
* dense-positive (`dense_positive`): `¬¬[0 < t] = ⊤` in the FULL subobject lattice
  `Sub(X)`. Proved directly (every point of `L_⊤` lies in the collar, and nonzero subobjects
  have points), and derived from B1–B4 alone (`dense_from_five`) by a general lemma
  (`neg_root_eq_bot_of_bar`) that follows the Agda branch construction: complemented
  subobjects of representable charts are trivial, so a false root determines a branch of
  false words, contradicting the bar.
* proper-positive: as B5.
* `[t ≤ 0] = ⊥` (`nonposT_eq_bot`), with TypeTopology's order.
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory RealContinuity TopologicalSpace

namespace PointlessEnd

namespace Chart

/-! ### The data -/

theorem P_top_ne_bot : (⊤ : P) ≠ ⊥ := P.bot_ne_top.symm

/-- The witness chart `L_⊤`. -/
abbrev Xc : Chart := endc ⊤ P_top_ne_bot

/-- **The witness `X = y(L_⊤)`.** -/
abbrev X : Sh := ysh.obj Xc

/-- **The collar** `u = (⊤, ⊥)`. -/
abbrev u : G ⊤ := collar ⊤

theorem u_ne_top : u ≠ ⊤ := collar_ne_top P_top_ne_bot

/-- **The coordinate `t : X ⟶ R_D`.** -/
def t : X ⟶ RD := ysh.map (tMap P_top_ne_bot) ≫ rdIso.inv

theorem rdHomEquiv_t {W : Chart} (f : W ⟶ Xc) :
    rdHomEquiv W (t.hom.app (op W) f) = f ≫ tMap P_top_ne_bot :=
  rdHomEquiv_inv _

/-- Every point of `X` lies in the collar. -/
theorem point_mem_collar (p : pt ⟶ Xc) : p u = ⊤ := by
  obtain ⟨x, hx, rfl⟩ := end_point p
  exact eq_true hx

/-! ### Positivity -/

/-- **`[0 < t] ⊆ X`.** -/
def posT : Subobject X := (Subobject.pullback t).obj ltZero

/-- **`[t ≤ 0] ⊆ X`.** -/
def nonposT : Subobject X := (Subobject.pullback t).obj leZero

theorem smem_posT {W : Chart} (f : W ⟶ Xc) : smem posT W f ↔ f u = ⊤ := by
  rw [posT, smem_pullback, smem_ltZero, rdHomEquiv_t, comp_apply, tMap_apply, tHom_Ioi_zero]

/-- **`truth(t > 0) = openSub u`.** -/
theorem posT_eq : posT = openSub u :=
  ext_smem fun W f => by rw [smem_posT, smem_openSub]

theorem posT_ne_top : posT ≠ ⊤ := by
  rw [posT_eq, Ne, openSub_eq_top_iff]
  exact u_ne_top

/-- **`truth(t ≤ 0) = ⊥`**: a section of `[t ≤ 0]` restricts along a point to a collar
point `x > 0`, and a rational between `0` and `x` lies in the lower cut. -/
theorem nonposT_eq_bot : nonposT = ⊥ := by
  refine (eq_bot_iff_smem _).mpr fun W f hf => ?_
  rw [nonposT, smem_pullback, smem_leZero, rdHomEquiv_t] at hf
  obtain ⟨p⟩ := nonempty_point W
  obtain ⟨x, hx, hpx⟩ := end_point (p ≫ f)
  obtain ⟨q, hq0, hqx⟩ := exists_rat_btwn hx.1
  have hq : (p ≫ f ≫ tMap P_top_ne_bot) (oIoi q) = ⊤ := by
    rw [← Category.assoc, hpx]
    exact eq_true ⟨hqx, hx⟩
  have := hf p q hq
  exact absurd this (not_lt.mpr (le_of_lt (by exact_mod_cast hq0)))

/-- **Dense-positive, directly**: `¬[0 < t] = ⊥` in `Sub(X)`. -/
theorem neg_posT_eq_bot : neg posT = ⊥ := by
  refine (eq_bot_iff_smem _).mpr fun W f hf => ?_
  rw [smem_neg] at hf
  obtain ⟨p⟩ := nonempty_point W
  exact hf p ((smem_posT _).mpr (point_mem_collar (p ≫ f)))

theorem neg_bot_eq_top {F : Sh} : neg (⊥ : Subobject F) = ⊤ :=
  (eq_top_iff_smem _).mpr fun _ s => (smem_neg _ s).mpr fun _ _ h => smem_bot _ h

/-- **`¬¬[0 < t] = ⊤`.** -/
theorem dense_positive : neg (neg posT) = ⊤ := by
  rw [neg_posT_eq_bot, neg_bot_eq_top]

/-! ### Words, sequences and the bar subobject -/

/-- `Δ(List Bool)`. -/
abbrev Words : Sh := disc.obj Word

/-- `Δℕ`. -/
abbrev Nats : Sh := disc.obj ℕ

/-- `Δ(Bool^ℕ)`. -/
abbrev Cantor : Sh := disc.obj (ℕ → Bool)

/-- A section `(x, s)` of `F × Δ(List Bool)`. -/
def xw {F : Sh} {W : Chart} (x : Sec F W) (s : Word) : Sec (F ⊗ Words) W := (x, s)

/-- `x ↦ (x, s)`. -/
def wordAt (F : Sh) (s : Word) : F ⟶ F ⊗ Words :=
  ObjectProperty.homMk {
    app := fun _ => ↾fun x => xw x s
    naturality := fun _ _ _ => rfl }

/-- `(n, α, x) ↦ (x, α ↾ n)`. -/
def restrictMap (F : Sh) : Nats ⊗ (Cantor ⊗ F) ⟶ F ⊗ Words :=
  ObjectProperty.homMk {
    app := fun _ => ↾fun p => xw p.2.2 (restrict p.2.1 p.1)
    naturality := fun _ _ _ => rfl }

/-- The fibre `[B(−, s)]` of a predicate on words over `F`. -/
def fib {F : Sh} (Bv : Subobject (F ⊗ Words)) (s : Word) : Subobject F :=
  (Subobject.pullback (wordAt F s)).obj Bv

theorem smem_fib {F : Sh} (Bv : Subobject (F ⊗ Words)) (s : Word) {W : Chart} (x : Sec F W) :
    smem (fib Bv s) W x ↔ smem Bv W (xw x s) := by
  rw [fib, smem_pullback]
  rfl

/-- `{(α, x) | ∃ n, B(x, α↾n)}`, with the internal `∃` over `Δℕ`. -/
def barInner {F : Sh} (Bv : Subobject (F ⊗ Words)) : Subobject (Cantor ⊗ F) :=
  (Subobject.exists (SemiCartesianMonoidalCategory.snd Nats (Cantor ⊗ F))).obj
    ((Subobject.pullback (restrictMap F)).obj Bv)

/-- `{x | ∀ α, ∃ n, B(x, α↾n)}`: `Bar(B(x, −))`. -/
def barSub {F : Sh} (Bv : Subobject (F ⊗ Words)) : Subobject F :=
  Cuts.forallAlong (SemiCartesianMonoidalCategory.snd Cantor F) (barInner Bv)

/-- A section `(α, x)` of `Δ(Bool^ℕ) × F`. -/
def ax {F : Sh} {W : Chart} (α : ℕ → Bool) (x : Sec F W) : Sec (Cantor ⊗ F) W := (α, x)

/-- A section `(n, α, x)` of `Δℕ × Δ(Bool^ℕ) × F`. -/
def nax {F : Sh} {W : Chart} (n : ℕ) (α : ℕ → Bool) (x : Sec F W) : Sec (Nats ⊗ (Cantor ⊗ F)) W :=
  (n, (α, x))

/-- A section of `Δℕ` is a natural number. -/
def toN {W : Chart} (x : Sec Nats W) : ℕ := x

/-- A section of `Δ(Bool^ℕ)` is a sequence. -/
def toSeq {W : Chart} (x : Sec Cantor W) : ℕ → Bool := x

theorem smem_barInner {F : Sh} (Bv : Subobject (F ⊗ Words)) {W : Chart} (α : ℕ → Bool)
    (x : Sec F W) :
    smem (barInner Bv) W (ax α x) ↔
      LocAt W fun W' k => ∃ n, smem Bv W' (xw (res F k x) (restrict α n)) := by
  rw [barInner, smem_exists]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' k =>
    imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨n, p⟩, hu, hue⟩
    change p = ax α (res F k x) at hue
    subst hue
    change smem ((Subobject.pullback (restrictMap F)).obj Bv) W' (nax (toN n) α (res F k x)) at hu
    rw [smem_pullback] at hu
    exact ⟨toN n, hu⟩
  · rintro ⟨n, hn⟩
    refine ⟨nax n α (res F k x), ?_, rfl⟩
    rw [smem_pullback]
    exact hn

/-! ### `B` -/

/-- **The opens `B_s = (⊤, c'_s)`**: full collar, end part the complement of the cylinder. -/
def Bopen (s : Word) : G ⊤ where
  V := ⟨Ioo 0 1, isOpen_Ioo⟩
  d := acyl s
  hV := subset_rfl
  hd := le_top
  glue _ := ⟨1, one_pos, subset_rfl⟩

/-- A section of `Δ(List Bool)` is a word. -/
def toWord {W : Chart} (x : Sec Words W) : Word := x

/-- The predicate `f^*(B_s) = ⊤` on sections `(f, s)` of `X × Δ(List Bool)`. -/
def BPred : SecPred (X ⊗ Words) := fun _ p => secHom p.1 (Bopen (toWord p.2)) = ⊤

theorem isLocalPred_BPred : IsLocalPred BPred where
  restrict := fun V W k p h => by
    obtain ⟨f, s⟩ := p
    change secHom f (Bopen (toWord s)) = ⊤ at h
    change k (secHom f (Bopen (toWord s))) = ⊤
    rw [h, map_top]
  loc := fun V p ⟨R, hR, h⟩ => eq_top_of_locAt ⟨R, hR, fun W k hk => h k hk⟩

/-- **`B ⊆ X × Δ(List Bool)`.** -/
def B : Subobject (X ⊗ Words) := ofPred BPred isLocalPred_BPred

theorem smem_B {W : Chart} (f : W ⟶ Xc) (s : Word) : smem B W (xw (F := X) f s) ↔ f (Bopen s) = ⊤ :=
  smem_ofPred _

/-- The fibres of `B` are the open subobjects of the `B_s`. -/
theorem fib_B (s : Word) : fib B s = openSub (Bopen s) :=
  ext_smem fun W f => by rw [smem_fib, smem_B, smem_openSub]

theorem Bopen_nil : Bopen [] = u := G.ext rfl acyl_nil

theorem Bopen_split (s : Word) : Bopen s = Bopen (snoc s false) ⊓ Bopen (snoc s true) :=
  G.ext (Opens.ext (by ext x; exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩))
    (acyl_inf_children s).symm

theorem Bopen_cover (s : Word) : Bopen (snoc s false) ⊔ Bopen (snoc s true) = ⊤ :=
  G.ext (Opens.ext (by ext x; exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩))
    (by change acyl (snoc s false) ⊔ acyl (snoc s true) = ⊤; exact acyl_sup_children s)

theorem iSup_Bopen (α : ℕ → Bool) : ⨆ n, Bopen (restrict α n) = ⊤ := by
  apply G.ext
  · rw [G.V_iSup]
    apply Opens.ext
    ext x
    simp only [Opens.coe_iSup, mem_iUnion, Bopen, Opens.coe_mk]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  · rw [G.d_iSup]
    exact iSup_acyl_restrict α

/-! ### The five conditions -/

/-- **B1 (root).** `[B(−, [])] = [0 < t] = openSub u`. -/
theorem B1_root : fib B [] = posT ∧ posT = openSub u := by
  refine ⟨?_, posT_eq⟩
  rw [fib_B, Bopen_nil, posT_eq]

/-- **B2 (splitting).** -/
theorem B2_splitting (s : Word) : fib B s = fib B (snoc s false) ⊓ fib B (snoc s true) := by
  rw [fib_B, fib_B, fib_B, ← openSub_inf, ← Bopen_split]

/-- **B3 (sibling cover).** -/
theorem B3_cover (s : Word) : fib B (snoc s false) ⊔ fib B (snoc s true) = ⊤ := by
  rw [fib_B, fib_B, ← openSub_sup, Bopen_cover, openSub_top]

/-- **B4 (bar)**, for all generalized sequences: `{(α, x) | ∃ n, B(x, α↾n)} = ⊤`. -/
theorem B4_bar : barInner B = ⊤ := by
  refine (eq_top_iff_smem _).mpr fun W p => ?_
  obtain ⟨α', f'⟩ := p
  set α : ℕ → Bool := toSeq α'
  set f : W ⟶ Xc := secHom f'
  change smem (barInner B) W (ax α f)
  rw [smem_barInner]
  have hcov : ⨆ n, f (Bopen (restrict α n)) = ⊤ := by rw [← map_iSup, iSup_Bopen, map_top]
  exact locAt_of_cover (P := fun W' k => ∃ n, smem B W' (xw (res X k f) (restrict α n)))
    (fun W₁ W₂ k h ⟨n, hn⟩ => ⟨n, smem_restrict B k _ hn⟩) (fun n => f (Bopen (restrict α n)))
    hcov fun n W' m hm => ⟨n, (smem_B (m ≫ f) _).mpr hm⟩

theorem barSub_B : barSub B = ⊤ := by
  refine (eq_top_iff_smem _).mpr fun W x => ?_
  rw [barSub, smem_forall]
  intro W' k p _
  rw [B4_bar]
  exact smem_top _

/-! ### Closed propositions -/

/-- **`[∀ x : X, 0 < t x] ⊆ 1`.** -/
def allPos : Subobject (𝟙_ Sh) :=
  Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit X) posT

/-- **B5 (properness)**: `[∀ x : X, 0 < t x] = ⊥` in `Sub(1)`. If the closed proposition
had a section, it would have a global one (two-valuedness), and instantiating at the generic
point `𝟙 : X` would make the collar `⊤`. -/
theorem B5_proper : allPos = ⊥ := by
  rcases subterminal_eq_bot_or_top allPos with h | h
  · exact h
  · exfalso
    have hs : smem allPos Xc (PUnit.unit : (𝟙_ Sh).obj.obj (op Xc)) := by rw [h]; exact smem_top _
    rw [allPos, smem_forall] at hs
    have := hs (𝟙 Xc) (𝟙 Xc) (Subsingleton.elim _ _)
    rw [smem_posT] at this
    exact u_ne_top this

/-- **Proper-positive**, internally: `¬ (∀ x, 0 < t x)` holds. -/
theorem proper_positive : neg allPos = ⊤ := by
  rw [B5_proper, neg_bot_eq_top]

/-! ### Dense-positive from B1–B4 -/

/-- **The bar argument, categorically.** For a predicate `Bv` on words over any sheaf `F`,
splitting, sibling cover and bar make the root dense: `¬[Bv(−, [])] = ⊥`. A section `x` of
`¬[Bv(−, [])]` at a chart `W` pulls the fibres back to `yW`; there they split and cover, so
they are complemented, hence `⊥` or `⊤` (charts are connected). Following the false children
from the root gives a branch of words with empty fibres, which the bar contradicts. -/
theorem neg_root_eq_bot_of_bar {F : Sh} (Bv : Subobject (F ⊗ Words))
    (hsplit : ∀ s, fib Bv s = fib Bv (snoc s false) ⊓ fib Bv (snoc s true))
    (hcover : ∀ s, fib Bv (snoc s false) ⊔ fib Bv (snoc s true) = ⊤)
    (hbar : barInner Bv = ⊤) : neg (fib Bv []) = ⊥ := by
  classical
  refine (eq_bot_iff_smem _).mpr fun W x hx => ?_
  let C : Word → Subobject (ysh.obj W) := fun s => (Subobject.pullback (secMap x)).obj (fib Bv s)
  have hC : ∀ s {V : Chart} (k : V ⟶ W), smem (C s) V k ↔ smem (fib Bv s) V (res F k x) := by
    intro s V k
    change smem ((Subobject.pullback (secMap x)).obj (fib Bv s)) V k ↔ _
    rw [smem_pullback, secMap_app]
  have hC0 : C [] = ⊥ := by
    refine (eq_bot_iff_smem _).mpr fun V k hk => ?_
    rw [hC] at hk
    exact (smem_neg _ x).mp hx k hk
  have hCsplit : ∀ s, C s = C (snoc s false) ⊓ C (snoc s true) := fun s =>
    ext_smem fun V k => by rw [smem_inf, hC, hC, hC, hsplit s, smem_inf]
  have hCcov : ∀ s, C (snoc s false) ⊔ C (snoc s true) = ⊤ := by
    intro s
    refine (eq_top_iff_smem _).mpr fun V k => ?_
    have h1 : smem (fib Bv (snoc s false) ⊔ fib Bv (snoc s true)) V (res F k x) := by
      rw [hcover]; exact smem_top _
    rw [smem_sup] at h1 ⊢
    obtain ⟨R, hR, hP⟩ := h1
    refine ⟨R, hR, fun V' k' hk' => ?_⟩
    have := hP k' hk'
    rw [← res_comp] at this
    change smem (C (snoc s false)) V' (k' ≫ k) ∨ smem (C (snoc s true)) V' (k' ≫ k)
    rw [hC, hC]
    exact this
  -- a false child of a false word
  have step : ∀ s, C s = ⊥ → ∃ b, C (snoc s b) = ⊥ := by
    intro s hs
    by_cases h0 : C (snoc s false) = ⊥
    · exact ⟨false, h0⟩
    · refine ⟨true, ?_⟩
      have hcompl : C (snoc s false) ⊓ C (snoc s true) = ⊥ := by rw [← hCsplit, hs]
      rcases eq_bot_or_eq_top_of_compl hcompl (hCcov s) with h | h
      · exact absurd h h0
      · rw [h, top_inf_eq] at hcompl
        exact hcompl
  choose b hb using step
  -- the branch of false words
  let br : ℕ → {s : Word // C s = ⊥} := fun n => Nat.rec ⟨[], hC0⟩
    (fun _ w => ⟨snoc w.1 (b w.1 w.2), hb w.1 w.2⟩) n
  let α : ℕ → Bool := fun n => b (br n).1 (br n).2
  have hbr : ∀ n, (br n).1 = restrict α n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change snoc (br n).1 (b (br n).1 (br n).2) = snoc (restrict α n) (α n)
      rw [← ih]
  -- the bar
  have h1 : smem (barInner Bv) W (ax α x) := by rw [hbar]; exact smem_top _
  rw [smem_barInner] at h1
  obtain ⟨R, hR, hP⟩ := h1
  obtain ⟨V, k, hk⟩ := cover_nonempty hR
  obtain ⟨n, hn⟩ := hP k hk
  have : smem (C (restrict α n)) V k := by
    rw [hC, smem_fib]
    exact hn
  rw [← hbr n, (br n).2] at this
  exact smem_bot _ this

/-- **Dense-positive, derived from B1–B4.** -/
theorem dense_from_five : neg posT = ⊥ := by
  rw [← B1_root.1]
  exact neg_root_eq_bot_of_bar B B2_splitting B3_cover B4_bar

end Chart

end PointlessEnd
