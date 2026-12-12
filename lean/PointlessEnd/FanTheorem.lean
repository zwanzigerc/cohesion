import PointlessEnd.Witness

/-!
# The full fan theorem fails

TypeTopology / Agda (`BinaryBarObstruction`):

  `Bar b := ∀ α : ℕ → 𝟚, ∃ n, b (α ↾ n)`,
  `Uniform b := ∃ N, ∀ α, ∃ n, n ≤ N × b (α ↾ n)`,
  `Full-FAN := ∀ b : List 𝟚 → Ω, Bar b → Uniform b`.

Here these are built with the internal connectives over `Δℕ`, `Δ(Bool^ℕ)`, `Δ(List Bool)`,
for a predicate on words over any context (`barSub`, `uniformSub`), and `Full-FAN` quantifies
with the actual internal `∀` over the power object `P(Δ(List Bool))` (`FAN`).

* `truth(Bar B) = ⊤` (`barSub_B`, in `Witness`);
* `truth(Uniform B) = openSub u` (`uniformSub_B`): a uniform bound `N` puts every word of
  length `N` in `B` (monotonicity), and splitting gives the root by backwards induction;
  conversely the collar has bound `0`;
* `FAN = ⊥` in `Sub(1)` (`FAN_eq_bot`), by instantiating `b := B(x, −)` (the power transpose
  of `B`) at the generic point of `X`, and two-valuedness; hence `¬FAN` is valid.
-/

noncomputable section

open Set CategoryTheory Limits Opposite MonoidalCategory RealContinuity

namespace PointlessEnd

namespace Chart

/-! ### Uniform bounds -/

/-- A section `(N, x)`. -/
def nx {F : Sh} {W : Chart} (N : ℕ) (x : Sec F W) : Sec (Nats ⊗ F) W := (N, x)

/-- A section `(α, N, x)`. -/
def anx {F : Sh} {W : Chart} (α : ℕ → Bool) (N : ℕ) (x : Sec F W) :
    Sec (Cantor ⊗ (Nats ⊗ F)) W := (α, (N, x))

/-- A section `(n, α, N, x)`. -/
def nanx {F : Sh} {W : Chart} (n : ℕ) (α : ℕ → Bool) (N : ℕ) (x : Sec F W) :
    Sec (Nats ⊗ (Cantor ⊗ (Nats ⊗ F))) W := (n, (α, (N, x)))

/-- `(n, α, N, x) ↦ (x, α ↾ n)`. -/
def restrictMap2 (F : Sh) : Nats ⊗ (Cantor ⊗ (Nats ⊗ F)) ⟶ F ⊗ Words :=
  ObjectProperty.homMk {
    app := fun _ => ↾fun p => xw p.2.2.2 (restrict p.2.1 p.1)
    naturality := fun _ _ _ => rfl }

/-- `n ≤ N`. -/
def leNat (F : Sh) : Subobject (Nats ⊗ (Cantor ⊗ (Nats ⊗ F))) :=
  ofPred (fun _ p => toN p.1 ≤ toN p.2.2.1)
    ⟨fun _ _ _ _ h => h, fun V p ⟨R, hR, h⟩ => by
      obtain ⟨W, f, hf⟩ := cover_nonempty hR
      exact h f hf⟩

/-- `{(α, N, x) | ∃ n, n ≤ N ∧ B(x, α↾n)}`. -/
def uniformInner {F : Sh} (Bv : Subobject (F ⊗ Words)) : Subobject (Cantor ⊗ (Nats ⊗ F)) :=
  (Subobject.exists (SemiCartesianMonoidalCategory.snd Nats (Cantor ⊗ (Nats ⊗ F)))).obj
    (leNat F ⊓ (Subobject.pullback (restrictMap2 F)).obj Bv)

/-- `Uniform(B(x, −)) = ∃ N, ∀ α, ∃ n, n ≤ N ∧ B(x, α↾n)`. -/
def uniformSub {F : Sh} (Bv : Subobject (F ⊗ Words)) : Subobject F :=
  (Subobject.exists (SemiCartesianMonoidalCategory.snd Nats F)).obj
    (Cuts.forallAlong (SemiCartesianMonoidalCategory.snd Cantor (Nats ⊗ F)) (uniformInner Bv))

theorem smem_uniformInner {F : Sh} (Bv : Subobject (F ⊗ Words)) {W : Chart} (α : ℕ → Bool)
    (N : ℕ) (x : Sec F W) :
    smem (uniformInner Bv) W (anx α N x) ↔
      LocAt W fun W' k => ∃ n, n ≤ N ∧ smem Bv W' (xw (res F k x) (restrict α n)) := by
  rw [uniformInner, smem_exists]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' k =>
    imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨n, p⟩, hu, hue⟩
    change p = anx α N (res F k x) at hue
    subst hue
    change smem (leNat F ⊓ (Subobject.pullback (restrictMap2 F)).obj Bv) W'
      (nanx (toN n) α N (res F k x)) at hu
    rw [smem_inf, smem_pullback] at hu
    exact ⟨toN n, (smem_ofPred _).mp hu.1, hu.2⟩
  · rintro ⟨n, hn, hB⟩
    refine ⟨nanx n α N (res F k x), ?_, rfl⟩
    rw [smem_inf, smem_pullback]
    exact ⟨(smem_ofPred _).mpr hn, hB⟩

theorem smem_uniformSub {F : Sh} (Bv : Subobject (F ⊗ Words)) {W : Chart} (x : Sec F W) :
    smem (uniformSub Bv) W x ↔
      LocAt W fun W' k => ∃ N : ℕ, ∀ ⦃W''⦄ (k' : W'' ⟶ W') (α : ℕ → Bool),
        LocAt W'' fun W''' k'' => ∃ n, n ≤ N ∧
          smem Bv W''' (xw (res F k'' (res F k' (res F k x))) (restrict α n)) := by
  rw [uniformSub, smem_exists]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' k =>
    imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨N, y⟩, hu, hue⟩
    change y = res F k x at hue
    subst hue
    change smem (Cuts.forallAlong _ (uniformInner Bv)) W' (nx (toN N) (res F k x)) at hu
    rw [smem_forall] at hu
    refine ⟨toN N, fun W'' k' α => ?_⟩
    have := hu k' (anx α (toN N) (res F k' (res F k x))) rfl
    rw [smem_uniformInner] at this
    exact this
  · rintro ⟨N, hN⟩
    refine ⟨nx N (res F k x), ?_, rfl⟩
    rw [smem_forall]
    intro W'' k' p hp
    obtain ⟨α, z⟩ := p
    change z = res (Nats ⊗ F) k' (nx N (res F k x)) at hp
    subst hp
    change smem (uniformInner Bv) W'' (anx (toSeq α) N (res F k' (res F k x)))
    rw [smem_uniformInner]
    exact hN k' (toSeq α)

/-- The `∀ α` closure of the bar, explicitly. -/
theorem smem_barSub {F : Sh} (Bv : Subobject (F ⊗ Words)) {W : Chart} (x : Sec F W) :
    smem (barSub Bv) W x ↔ ∀ ⦃W'⦄ (k : W' ⟶ W) (α : ℕ → Bool),
      LocAt W' fun W'' k' => ∃ n, smem Bv W'' (xw (res F k' (res F k x)) (restrict α n)) := by
  rw [barSub, smem_forall]
  constructor
  · intro H W' k α
    have := H k (ax α (res F k x)) rfl
    rw [smem_barInner] at this
    exact this
  · intro H W' k p hp
    obtain ⟨α, y⟩ := p
    change y = res F k x at hp
    subst hp
    change smem (barInner Bv) W' (ax (toSeq α) (res F k x))
    rw [smem_barInner]
    exact H k (toSeq α)

/-! ### Transport along a map of contexts -/

/-- Membership in two predicates on words, related along a map of contexts. -/
def Transports {F F' : Sh} (φ : F' ⟶ F) (Bv : Subobject (F ⊗ Words)) (Bv' : Subobject (F' ⊗ Words)) :
    Prop :=
  ∀ ⦃W⦄ (y : Sec F' W) (s : Word), smem Bv W (xw (φ.hom.app (op W) y) s) ↔ smem Bv' W (xw y s)

theorem barSub_transport {F F' : Sh} {φ : F' ⟶ F} {Bv Bv'} (h : Transports φ Bv Bv') {W : Chart}
    (y : Sec F' W) : smem (barSub Bv) W (φ.hom.app (op W) y) ↔ smem (barSub Bv') W y := by
  rw [smem_barSub, smem_barSub]
  refine forall₂_congr fun W' k => forall_congr' fun α => ?_
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W'' k' =>
    imp_congr_right fun _ => exists_congr fun n => ?_
  rw [← res_hom, ← res_hom, h]

theorem uniformSub_transport {F F' : Sh} {φ : F' ⟶ F} {Bv Bv'} (h : Transports φ Bv Bv')
    {W : Chart} (y : Sec F' W) :
    smem (uniformSub Bv) W (φ.hom.app (op W) y) ↔ smem (uniformSub Bv') W y := by
  rw [smem_uniformSub, smem_uniformSub]
  refine exists_congr fun R => and_congr_right fun _ => forall₂_congr fun W' k =>
    imp_congr_right fun _ => exists_congr fun N => forall₂_congr fun W'' k' =>
    forall_congr' fun α => ?_
  refine exists_congr fun R' => and_congr_right fun _ => forall₂_congr fun W''' k'' =>
    imp_congr_right fun _ => exists_congr fun n => and_congr_right fun _ => ?_
  rw [← res_hom, ← res_hom, ← res_hom, h]

/-! ### `truth(Uniform B) = openSub u` -/

theorem restrict_getD (s : Word) : ∀ n, n ≤ s.length →
    restrict (fun i => s.getD i false) n = s.take n
  | 0, _ => rfl
  | n + 1, h => by
    rw [restrict, restrict_getD s n (by omega), snoc]
    have hn : n < s.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hn]
    simp [List.getD_eq_getElem?_getD, hn]

theorem exists_restrict (s : Word) : ∃ α : ℕ → Bool, restrict α s.length = s :=
  ⟨fun i => s.getD i false, by rw [restrict_getD s s.length le_rfl, List.take_length]⟩

/-- Splitting and a uniform level give the root (backwards induction). -/
theorem root_of_level {Q : Word → Prop} (hsplit : ∀ s, Q (snoc s false) → Q (snoc s true) → Q s) :
    ∀ N, (∀ s : Word, s.length = N → Q s) → Q [] := by
  intro N
  induction N with
  | zero => exact fun h => h [] rfl
  | succ N ih =>
    intro h
    exact ih fun s hs => hsplit s (h _ (by simp [hs])) (h _ (by simp [hs]))

theorem Bopen_mono {s s' : Word} (h : s <+: s') : Bopen s ≤ Bopen s' :=
  ⟨le_rfl, acyl_mono h⟩

/-- **`truth(Uniform B) = openSub u`.** -/
theorem uniformSub_B : uniformSub B = openSub u := by
  apply ext_smem
  intro W f
  rw [smem_openSub, smem_uniformSub]
  constructor
  · intro H
    refine eq_top_of_locAt ?_
    obtain ⟨R, hR, hP⟩ := H
    refine ⟨R, hR, fun W' k hk => ?_⟩
    obtain ⟨N, hN⟩ := hP k hk
    set g : W' ⟶ Xc := k ≫ secHom f
    have hlevel : ∀ α : ℕ → Bool, g (Bopen (restrict α N)) = ⊤ := by
      intro α
      refine eq_top_of_locAt ?_
      obtain ⟨R', hR', hP'⟩ := hN (𝟙 W') α
      refine ⟨R', hR', fun W'' k'' hk'' => ?_⟩
      obtain ⟨n, hn, hB⟩ := hP' k'' hk''
      have hB' := (smem_B _ _).mp hB
      change (k'' ≫ 𝟙 W' ≫ g) (Bopen (restrict α n)) = ⊤ at hB'
      rw [Category.id_comp, comp_apply] at hB'
      exact top_unique (hB'.symm.le.trans (hom_mono k'' (hom_mono g
        (Bopen_mono (restrict_prefix α hn)))))
    have hroot := root_of_level (Q := fun s => g (Bopen s) = ⊤)
      (fun s h0 h1 => by
        rw [Bopen_split, map_inf, h0, h1, inf_idem]) N
      (fun s hs => by
        obtain ⟨α, hα⟩ := exists_restrict s
        rw [hs] at hα
        rw [← hα]
        exact hlevel α)
    change g (Bopen []) = ⊤ at hroot
    rw [Bopen_nil] at hroot
    rw [comp_apply] at hroot
    exact hroot
  · intro hf
    refine ⟨⊤, topology.top_mem _, fun W' k _ => ⟨0, fun W'' k' α => ⟨⊤, topology.top_mem _,
      fun W''' k'' _ => ⟨0, le_rfl, ?_⟩⟩⟩⟩
    rw [smem_B]
    change (k'' ≫ k' ≫ k ≫ secHom f) (Bopen []) = ⊤
    rw [Bopen_nil, comp_apply, comp_apply, comp_apply]
    rw [show secHom f u = ⊤ from hf, map_top, map_top, map_top]

/-! ### The internal full fan theorem -/

/-- `P(Δ(List Bool))`, the object of predicates on words. -/
abbrev PW : Sh := ToposPort.powerObject Words

/-- The membership relation `s ∈ b`. -/
def memW : Subobject (Words ⊗ PW) := ToposPort.powerHomEquiv Words PW (𝟙 PW)

/-- A section `(s, x)` of `Δ(List Bool) × F`. -/
def wx {F : Sh} {W : Chart} (s : Word) (x : Sec F W) : Sec (Words ⊗ F) W := (s, x)

/-- `(x, s) ↦ (s, x)`. -/
def swapW (F : Sh) : F ⊗ Words ⟶ Words ⊗ F :=
  ObjectProperty.homMk {
    app := fun _ => ↾fun p => wx (toWord p.2) p.1
    naturality := fun _ _ _ => rfl }

/-- A predicate on words over `F`, in the power-object convention, as a subobject of
`F × Δ(List Bool)`. -/
def predOf {F : Sh} (β : Subobject (Words ⊗ F)) : Subobject (F ⊗ Words) :=
  (Subobject.pullback (swapW F)).obj β

/-- `Bar b ⇒ Uniform b`, over the object of all predicates `b`. -/
def fanBody : Subobject PW :=
  ToposPort.ClassifierLogic.implication (barSub (predOf memW)) (uniformSub (predOf memW))

/-- **The full fan theorem**, as a closed proposition: `∀ b : P(Δ(List Bool)), Bar b → Uniform b`. -/
def FAN : Subobject (𝟙_ Sh) := Cuts.forallAlong (SemiCartesianMonoidalCategory.toUnit PW) fanBody

/-- `(x, s) ↦ (s, x)` for `X`, the other way round. -/
def swapX : Words ⊗ X ⟶ X ⊗ Words :=
  ObjectProperty.homMk {
    app := fun _ => ↾fun p => xw p.2 (toWord p.1)
    naturality := fun _ _ _ => rfl }

/-- **The power transpose of `B`**: `x ↦ B(x, −)`. -/
def chiB : X ⟶ PW := (ToposPort.powerHomEquiv Words X).symm ((Subobject.pullback swapX).obj B)

theorem transports_chiB : Transports chiB (predOf memW) B := by
  intro W y s
  have e : (Subobject.pullback (Words ◁ chiB)).obj memW = (Subobject.pullback swapX).obj B := by
    calc (Subobject.pullback (Words ◁ chiB)).obj memW
        = ToposPort.powerHomEquiv Words X (chiB ≫ 𝟙 PW) :=
          (ToposPort.powerHomEquiv_natural Words chiB (𝟙 PW)).symm
      _ = ToposPort.powerHomEquiv Words X chiB := by rw [Category.comp_id]
      _ = _ := Equiv.apply_symm_apply _ _
  have h1 : smem ((Subobject.pullback (Words ◁ chiB)).obj memW) W (wx s y) ↔
      smem B W (xw y s) := by
    rw [e, smem_pullback]
    rfl
  rw [smem_pullback] at h1
  rw [predOf, smem_pullback]
  exact h1

/-- **`FAN = ⊥`**: the full fan theorem is refuted internally. -/
theorem FAN_eq_bot : FAN = ⊥ := by
  rcases subterminal_eq_bot_or_top FAN with h | h
  · exact h
  · exfalso
    have hs : smem FAN Xc (PUnit.unit : (𝟙_ Sh).obj.obj (op Xc)) := by rw [h]; exact smem_top _
    rw [FAN, smem_forall] at hs
    have hb := hs (𝟙 Xc) (chiB.hom.app (op Xc) (𝟙 Xc)) (Subsingleton.elim _ _)
    rw [fanBody, smem_implication] at hb
    have h1 := hb (𝟙 Xc)
    rw [res_id] at h1
    have hbar : smem (barSub (predOf memW)) Xc (chiB.hom.app (op Xc) (𝟙 Xc)) := by
      rw [barSub_transport transports_chiB, barSub_B]
      exact smem_top _
    have hu := h1 hbar
    rw [uniformSub_transport transports_chiB, uniformSub_B, smem_openSub] at hu
    exact u_ne_top hu

/-- **`¬FAN` is valid.** -/
theorem not_FAN : neg FAN = ⊤ := by rw [FAN_eq_bot, neg_bot_eq_top]

end Chart

end PointlessEnd
