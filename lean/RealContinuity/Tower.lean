import RealContinuity.SheafSeparator
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Representable stages of arbitrarily large height

Let `O ⊆ L` be the union of the open unit intervals `J_α = ((α,0),(α+1,0))`, and
`χ_O : L → S` its classifying map. The tower is

  `B_0 = L`,  `B_(n+1) = B_n ×_S L` (the designated pullback of `q_L` along
  `χ_O ∘ last`): `x_(n+1)` is finite iff `x_n ∈ O`,

with `b_n = (0, ∞, …, ∞)` and `t_n = (∞, …, ∞)`.

The digital long ray `Dg` collapses each `J_α` to one point (quotient topology).
Its points are the ordinal points `ord α`, the digital open-unit points `mid α`,
and `top = ∞`. In `Dg`, no path meets both finite points and `∞` (the separability
argument), each `mid α` is an open point, and paths in the ordinal-and-`∞` part are
constant (clopen initial segments).

We prove `b_n`, `t_n` distinct at height `n + 1` by a chain of continuous maps that
are constant along paths:

  `B_n → Z_n → Z_(n-1) → … → Z_1 → S`,

where `ρ_n` digitalizes the first `n` coordinates, `Z_j ⊆ Dg^ℕ` is cut out by the
tower constraint, each `τ` drops the last coordinate, and `Z_1 → S` records finiteness.
Each such map lowers the height to be separated by one, so `b_n` and `t_n` are
separated at height `n+1`. This gives the unbounded depth used by the separator.
-/

noncomputable section

open Set Topology Filter unitInterval

namespace RealContinuity

/-! ### The open set `O` -/

/-- The fractional coordinate of a finite point. -/
abbrev fracOf (x : L₀) : ℝ := ((ofLex x).2 : ℝ)

theorem lex_lt_iff {x y : L₀} :
    x < y ↔ (ofLex x).1 < (ofLex y).1 ∨ ((ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 < (ofLex y).2) :=
  Prod.Lex.lt_iff (x := ofLex x) (y := ofLex y)

theorem lex_le_iff {x y : L₀} :
    x ≤ y ↔ (ofLex x).1 < (ofLex y).1 ∨ ((ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 ≤ (ofLex y).2) :=
  Prod.Lex.le_iff (x := ofLex x) (y := ofLex y)

/-- `O`: the points with nonzero fractional coordinate. -/
def O : Set L := {x | ∃ x₀ : L₀, (x₀ : L) = x ∧ fracOf x₀ ≠ 0}

theorem coe_mem_O {x₀ : L₀} : (x₀ : L) ∈ O ↔ fracOf x₀ ≠ 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    rw [WithTop.coe_injective hy] at h
    exact h
  · intro h
    exact ⟨x₀, rfl, h⟩

theorem top_notMem_O : (⊤ : L) ∉ O := by
  rintro ⟨y, hy, -⟩
  exact WithTop.coe_ne_top hy

theorem ordPt_notMem_O (b : W) : ordPt b ∉ O := by
  rw [ordPt, coe_mem_O]
  simp [fracOf]

/-- A point strictly between two points with the same ordinal coordinate has that
coordinate. -/
theorem between_same {α : W} {a b : Ico (0 : ℝ) 1} {y : L}
    (h1 : ((toLex (α, a) : L₀) : L) < y) (h2 : y < ((toLex (α, b) : L₀) : L)) :
    ∃ y₀ : L₀, (y₀ : L) = y ∧ (ofLex y₀).1 = α ∧ a < (ofLex y₀).2 := by
  obtain ⟨y₀, rfl⟩ := WithTop.ne_top_iff_exists.mp (h2.trans (WithTop.coe_lt_top _)).ne
  rw [WithTop.coe_lt_coe] at h1 h2
  rcases lex_lt_iff.mp h1 with h | ⟨he, h⟩
  · exfalso
    rcases lex_lt_iff.mp h2 with h' | ⟨he', -⟩
    · exact lt_asymm h h'
    · exact (ne_of_gt h) he'
  · exact ⟨y₀, rfl, he.symm, h⟩

/-- A point below `(α, c)` has ordinal coordinate at most `α`. -/
theorem fst_le_of_lt {α : W} {c : Ico (0 : ℝ) 1} {y : L}
    (h : y < ((toLex (α, c) : L₀) : L)) : ∃ y₀ : L₀, (y₀ : L) = y ∧ (ofLex y₀).1 ≤ α := by
  obtain ⟨y₀, rfl⟩ := WithTop.ne_top_iff_exists.mp (h.trans (WithTop.coe_lt_top _)).ne
  rw [WithTop.coe_lt_coe] at h
  rcases lex_lt_iff.mp h with h' | ⟨he, -⟩
  · exact ⟨y₀, rfl, h'.le⟩
  · exact ⟨y₀, rfl, he.le⟩

/-- The half point between `s` and `0`. -/
def halfDown (s : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨s / 2, by have := s.2.1; positivity, by have := s.2.2; linarith⟩

/-- The half point between `s` and `1`. -/
def halfUp (s : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨(s + 1) / 2, by have := s.2.1; linarith, by have := s.2.2; linarith⟩

theorem lt_halfUp (s : Ico (0 : ℝ) 1) : s < halfUp s := by
  change (s : ℝ) < ((s : ℝ) + 1) / 2
  have := s.2.2; linarith

theorem halfDown_lt (s : Ico (0 : ℝ) 1) (hs : (s : ℝ) ≠ 0) : halfDown s < s := by
  change (s : ℝ) / 2 < s
  have := s.2.1
  have : 0 < (s : ℝ) := lt_of_le_of_ne this (Ne.symm hs)
  linarith

/-- The interval around a point of `O`, inside its open unit interval. -/
theorem nhds_inside {x₀ : L₀} (hx : fracOf x₀ ≠ 0) :
    Ioo (((toLex ((ofLex x₀).1, halfDown (ofLex x₀).2)) : L₀) : L)
      (((toLex ((ofLex x₀).1, halfUp (ofLex x₀).2)) : L₀) : L) ∈ 𝓝 (x₀ : L) := by
  apply isOpen_Ioo.mem_nhds
  constructor
  · rw [WithTop.coe_lt_coe]
    exact lex_lt_iff.mpr (Or.inr ⟨rfl, halfDown_lt _ hx⟩)
  · rw [WithTop.coe_lt_coe]
    exact lex_lt_iff.mpr (Or.inr ⟨rfl, lt_halfUp _⟩)

theorem isOpen_O : IsOpen O := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x₀, rfl, hx⟩
  refine Filter.mem_of_superset (nhds_inside hx) ?_
  rintro y ⟨h1, h2⟩
  obtain ⟨y₀, rfl, -, hlt⟩ := between_same h1 h2
  refine coe_mem_O.mpr ?_
  have : (0 : ℝ) ≤ (halfDown (ofLex x₀).2 : ℝ) := (halfDown (ofLex x₀).2).2.1
  have hlt' : ((halfDown (ofLex x₀).2 : Ico (0 : ℝ) 1) : ℝ) < fracOf y₀ := hlt
  have : (0 : ℝ) < (halfDown (ofLex x₀).2 : ℝ) := by
    change (0 : ℝ) < ((ofLex x₀).2 : ℝ) / 2
    have := (ofLex x₀).2.2.1
    have : (0 : ℝ) < ((ofLex x₀).2 : ℝ) := lt_of_le_of_ne this (Ne.symm hx)
    positivity
  exact (lt_trans this hlt').ne'

/-! ### The digital long ray -/

/-- The digital long ray: ordinal points, digital open-unit points, and `∞`. -/
inductive Dg
  | ord (α : W)
  | mid (α : W)
  | top

/-- Digitalization: collapse each open unit interval `J_α` to the point `mid α`. -/
def dig (x : L) : Dg :=
  WithTop.recTopCoe Dg.top
    (fun x₀ => if fracOf x₀ = 0 then Dg.ord (ofLex x₀).1 else Dg.mid (ofLex x₀).1) x

instance : TopologicalSpace Dg := TopologicalSpace.coinduced dig inferInstance

theorem continuous_dig : Continuous dig := continuous_coinduced_rng

theorem isOpen_Dg {S : Set Dg} : IsOpen S ↔ IsOpen (dig ⁻¹' S) := isOpen_coinduced

theorem isClosed_Dg {S : Set Dg} : IsClosed S ↔ IsClosed (dig ⁻¹' S) := isClosed_coinduced

@[simp] theorem dig_top : dig ⊤ = Dg.top := rfl

theorem dig_coe (x₀ : L₀) :
    dig x₀ = if fracOf x₀ = 0 then Dg.ord (ofLex x₀).1 else Dg.mid (ofLex x₀).1 := rfl

theorem dig_eq_top_iff {x : L} : dig x = Dg.top ↔ x = ⊤ := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x₀ =>
    rw [dig_coe]
    constructor
    · intro h; split_ifs at h
    · intro h; exact absurd h WithTop.coe_ne_top

theorem dig_mid_iff {x : L} : (∃ α, dig x = Dg.mid α) ↔ x ∈ O := by
  induction x using WithTop.recTopCoe with
  | top => simp [top_notMem_O]
  | coe x₀ =>
    rw [coe_mem_O, dig_coe]
    constructor
    · rintro ⟨α, h⟩ h0
      rw [ite_eq_left h0] at h
      cases h
    · intro h0
      exact ⟨_, ite_eq_right h0⟩

theorem isOpen_mid (α : W) : IsOpen ({Dg.mid α} : Set Dg) := by
  rw [isOpen_Dg, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : dig x = Dg.mid α := hx
  induction x using WithTop.recTopCoe with
  | top => cases hx'
  | coe x₀ =>
    rw [dig_coe] at hx'
    have h0 : fracOf x₀ ≠ 0 := fun h => by rw [ite_eq_left h] at hx'; cases hx'
    rw [ite_eq_right h0] at hx'
    cases hx'
    refine Filter.mem_of_superset (nhds_inside h0) ?_
    rintro y ⟨h1, h2⟩
    obtain ⟨y₀, rfl, hα, hlt⟩ := between_same h1 h2
    have hy0 : fracOf y₀ ≠ 0 := by
      have : (0 : ℝ) < (halfDown (ofLex x₀).2 : ℝ) := by
        change (0 : ℝ) < ((ofLex x₀).2 : ℝ) / 2
        have := (ofLex x₀).2.2.1
        have : (0 : ℝ) < ((ofLex x₀).2 : ℝ) := lt_of_le_of_ne this (Ne.symm h0)
        positivity
      exact (lt_trans this (show ((halfDown (ofLex x₀).2 : Ico (0 : ℝ) 1) : ℝ) < fracOf y₀ from
        hlt)).ne'
    change dig y₀ = Dg.mid (ofLex x₀).1
    rw [dig_coe, ite_eq_right hy0, hα]

/-- Closed initial segments `d([0, (β,0)])`. -/
def lowSet (β : W) : Set Dg := {v | match v with
  | .ord α => α ≤ β
  | .mid α => α < β
  | .top => False}

/-- Open initial segments `d([0, (β+1,0)))`. -/
def lowSet' (β : W) : Set Dg := {v | match v with
  | .ord α => α ≤ β
  | .mid α => α ≤ β
  | .top => False}

theorem coe_le_ordPt_iff {x₀ : L₀} {β : W} :
    (x₀ : L) ≤ ordPt β ↔ (ofLex x₀).1 < β ∨ ((ofLex x₀).1 = β ∧ fracOf x₀ = 0) := by
  rw [ordPt, WithTop.coe_le_coe, lex_le_iff]
  have h0 : (0 : ℝ) ≤ fracOf x₀ := (ofLex x₀).2.2.1
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, le_antisymm (h' : ((ofLex x₀).2 : ℝ) ≤ 0) h0⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      change ((ofLex x₀).2 : ℝ) ≤ 0
      exact h'.le

theorem preimage_lowSet (β : W) : dig ⁻¹' lowSet β = Iic (ordPt β) := by
  ext x
  induction x using WithTop.recTopCoe with
  | top =>
    simp only [mem_preimage, dig_top, lowSet, Set.mem_ofPred_eq, mem_Iic, false_iff, not_le]
    exact ordPt_lt_top β
  | coe x₀ =>
    simp only [mem_preimage, mem_Iic]
    rw [coe_le_ordPt_iff, dig_coe]
    by_cases h0 : fracOf x₀ = 0
    · rw [ite_eq_left h0]
      change (ofLex x₀).1 ≤ β ↔ _
      simp only [h0, and_true]
      exact le_iff_lt_or_eq (α := W)
    · rw [ite_eq_right h0]
      change (ofLex x₀).1 < β ↔ _
      simp only [h0, and_false, or_false]

theorem isClosed_lowSet (β : W) : IsClosed (lowSet β) := by
  rw [isClosed_Dg, preimage_lowSet]
  exact isClosed_Iic

theorem isOpen_lowSet' (β : W) : IsOpen (lowSet' β) := by
  rw [isOpen_Dg, isOpen_iff_mem_nhds]
  intro x hx
  induction x using WithTop.recTopCoe with
  | top => exact absurd hx (by simp [lowSet'])
  | coe x₀ =>
    have hα : (ofLex x₀).1 ≤ β := by
      have hx' : dig x₀ ∈ lowSet' β := hx
      rw [dig_coe] at hx'
      split_ifs at hx' <;> exact hx'
    have hlt : (x₀ : L) < ((toLex ((ofLex x₀).1, halfUp (ofLex x₀).2) : L₀) : L) := by
      rw [WithTop.coe_lt_coe]
      exact lex_lt_iff.mpr (Or.inr ⟨rfl, lt_halfUp _⟩)
    refine Filter.mem_of_superset (isOpen_Iio.mem_nhds hlt) ?_
    intro y hy
    obtain ⟨y₀, rfl, hle⟩ := fst_le_of_lt hy
    change dig y₀ ∈ lowSet' β
    rw [dig_coe]
    split_ifs
    · exact hle.trans hα
    · exact hle.trans hα

theorem isClosed_top : IsClosed ({Dg.top} : Set Dg) := by
  rw [isClosed_Dg]
  have : dig ⁻¹' {Dg.top} = {⊤} := by
    ext x; simp only [mem_preimage, mem_singleton_iff, dig_eq_top_iff]
  rw [this]; exact isClosed_singleton

theorem isOpen_ne_top : IsOpen {v : Dg | v ≠ Dg.top} := by
  have : {v : Dg | v ≠ Dg.top} = ({Dg.top} : Set Dg)ᶜ := by ext; simp
  rw [this]; exact isClosed_top.isOpen_compl

/-! ### Paths in the digital long ray -/

theorem ord_injective : Function.Injective Dg.ord := fun _ _ h => by cases h; rfl

theorem mid_injective : Function.Injective Dg.mid := fun _ _ h => by cases h; rfl

/-- **No path in `Dg` meets both finite points and `∞`.** -/
theorem dpath_top_or (δ : C(I, Dg)) : (∀ t, δ t = Dg.top) ∨ (∀ t, δ t ≠ Dg.top) := by
  by_cases h : ∃ t, δ t = Dg.top
  · left
    obtain ⟨t₀, ht₀⟩ := h
    obtain ⟨Cn, hCc, hCd⟩ := TopologicalSpace.isSeparable_range δ.continuous
    let ords : Set W := {α | Dg.ord α ∈ Cn} ∪ {α | Dg.mid α ∈ Cn}
    have hords : ords.Countable :=
      (hCc.preimage ord_injective).union (hCc.preimage mid_injective)
    obtain ⟨β, hβ⟩ := W.exists_gt_of_countable hords
    have hsub : Cn ⊆ lowSet β ∪ {Dg.top} := by
      intro v hv
      cases v with
      | ord α => exact Or.inl (hβ α (Or.inl hv)).le
      | mid α => exact Or.inl (hβ α (Or.inr hv))
      | top => exact Or.inr rfl
    have hcl : IsClosed (lowSet β ∪ {Dg.top}) := (isClosed_lowSet β).union isClosed_top
    have hrange : ∀ t, δ t ∈ lowSet β ∪ {Dg.top} := fun t =>
      closure_minimal hsub hcl (hCd ⟨t, rfl⟩)
    have he : δ ⁻¹' {Dg.top} = (δ ⁻¹' lowSet β)ᶜ := by
      ext t
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff]
      constructor
      · intro h1 h2
        rw [h1] at h2
        exact h2
      · intro h
        rcases hrange t with h' | h'
        · exact absurd h' h
        · exact h'
    have hC : IsClopen (δ ⁻¹' {Dg.top}) := by
      refine ⟨isClosed_top.preimage δ.continuous, ?_⟩
      rw [he]
      exact ((isClosed_lowSet β).preimage δ.continuous).isOpen_compl
    rcases isClopen_iff.mp hC with h' | h'
    · have : t₀ ∈ δ ⁻¹' {Dg.top} := ht₀
      rw [h'] at this
      exact absurd this (notMem_empty _)
    · intro t
      have : t ∈ δ ⁻¹' {Dg.top} := h' ▸ mem_univ t
      exact this
  · right
    push Not at h
    exact h

/-- Paths through digital open-unit points are constant. -/
theorem dpath_mid (δ : C(I, Dg)) (h : ∀ t, ∃ α, δ t = Dg.mid α) (t t' : I) : δ t = δ t' := by
  have hlc : IsLocallyConstant δ := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro s
    obtain ⟨α, hα⟩ := h s
    rw [hα]
    exact (isOpen_mid α).preimage δ.continuous
  exact hlc.apply_eq_of_preconnectedSpace t t'

/-- Paths through ordinal points and `∞` are constant. -/
theorem dpath_C (δ : C(I, Dg)) (h : ∀ t, ∀ α, δ t ≠ Dg.mid α) (t t' : I) : δ t = δ t' := by
  rcases dpath_top_or δ with htop | hnt
  · rw [htop t, htop t']
  · have hord : ∀ s, ∃ α, δ s = Dg.ord α := fun s => by
      cases hv : δ s with
      | ord α => exact ⟨α, rfl⟩
      | mid α => exact absurd hv (h s α)
      | top => exact absurd hv (hnt s)
    have key : ∀ β : W, ∀ s₀, (∃ α ≤ β, δ s₀ = Dg.ord α) → ∀ s, ∃ α ≤ β, δ s = Dg.ord α := by
      intro β s₀ ⟨α₀, hα₀, hs₀⟩
      have hE : IsClopen (δ ⁻¹' lowSet β) := by
        refine ⟨(isClosed_lowSet β).preimage δ.continuous, ?_⟩
        have e : δ ⁻¹' lowSet β = δ ⁻¹' lowSet' β := by
          ext s
          obtain ⟨α, hα⟩ := hord s
          simp only [mem_preimage, hα, lowSet, lowSet', Set.mem_ofPred_eq]
        rw [e]
        exact (isOpen_lowSet' β).preimage δ.continuous
      rcases isClopen_iff.mp hE with he | he
      · exfalso
        have : s₀ ∈ δ ⁻¹' lowSet β := by
          change δ s₀ ∈ lowSet β
          rw [hs₀]; exact hα₀
        rw [he] at this
        exact this
      · intro s
        obtain ⟨α, hα⟩ := hord s
        have : s ∈ δ ⁻¹' lowSet β := he ▸ mem_univ s
        change δ s ∈ lowSet β at this
        rw [hα] at this
        exact ⟨α, this, hα⟩
    obtain ⟨α, hα⟩ := hord t
    obtain ⟨α', hα'⟩ := hord t'
    obtain ⟨a, ha, hta⟩ := key α t ⟨α, le_rfl, hα⟩ t'
    obtain ⟨a', ha', hta'⟩ := key α' t' ⟨α', le_rfl, hα'⟩ t
    rw [hα'] at hta
    rw [hα] at hta'
    have e1 : α' = a := ord_injective hta
    have e2 : α = a' := ord_injective hta'
    have h1 : α' ≤ α := e1 ▸ ha
    have h2 : α ≤ α' := e2 ▸ ha'
    rw [hα, hα', le_antisymm h2 h1]

/-- Digitalization is constant along a path of `L` whose `O`-status is constant. -/
theorem lpath_dig_const (γ : C(I, L)) (h : (∀ t, γ t ∈ O) ∨ (∀ t, γ t ∉ O)) (t t' : I) :
    dig (γ t) = dig (γ t') := by
  let δ : C(I, Dg) := (⟨dig, continuous_dig⟩ : C(L, Dg)).comp γ
  rcases h with h | h
  · exact dpath_mid δ (fun s => dig_mid_iff.mpr (h s)) t t'
  · exact dpath_C δ (fun s α hs => h s (dig_mid_iff.mp ⟨α, hs⟩)) t t'

/-- Finiteness is constant along paths of `L`. -/
theorem lpath_top_or (γ : C(I, L)) : (∀ t, γ t = ⊤) ∨ (∀ t, γ t ≠ ⊤) := by
  rcases path_const_top_or_bounded γ with h | ⟨b, hb⟩
  · exact Or.inl h
  · exact Or.inr fun t => ((hb t).trans (ordPt_lt_top b)).ne

/-! ### Separation by path-constant maps -/

/-- A continuous map constant along paths descends to the path-component quotient. -/
def descendQ {X Y : TopCat.{0}} (φ : C(X, Y)) (hφ : ∀ x x' : X, Joined x x' → φ x = φ x') :
    C(Q X, Y) where
  toFun := ZerothHomotopy.lift φ (fun a b p => hφ a b ⟨p⟩)
  continuous_toFun := by
    rw [(isQuotientMap_eta X).continuous_iff]
    exact φ.continuous

theorem descendQ_eta {X Y : TopCat.{0}} (φ : C(X, Y)) (hφ : ∀ x x' : X, Joined x x' → φ x = φ x')
    (x : X) : descendQ φ hφ (eta X x) = φ x := rfl

/-- **Each path-constant map lowers the height to separate by one.** -/
theorem etaIter_succ_ne_of_pathConst {X Y : TopCat.{0}} (φ : C(X, Y))
    (hφ : ∀ x x' : X, Joined x x' → φ x = φ x') {m : ℕ} {x y : X}
    (h : etaIter m Y (φ x) ≠ etaIter m Y (φ y)) : etaIter (m + 1) X x ≠ etaIter (m + 1) X y := by
  intro heq
  change etaIter m (Q X) (eta X x) = etaIter m (Q X) (eta X y) at heq
  have := etaIter_map_eq (descendQ φ hφ) heq
  rw [descendQ_eta, descendQ_eta] at this
  exact h this

/-! ### The tower of stages -/

/-- `χ_O : L → S`. -/
def chiO : C(L, Prop) := ⟨fun x => x ∈ O, continuous_Prop.mpr isOpen_O⟩

/-- A stage of the tower with its coordinates counted from the end (`rc 0` is the
last coordinate). -/
structure TowerStage where
  S : Stage
  rc : ℕ → C(S.X, L)

namespace TowerStage

/-- `χ_O` of the last coordinate. -/
def cls (T : TowerStage) : C(T.S.X, (GIdx.q none).Base) := chiO.comp (T.rc 0)

/-- The next stage: the designated pullback of `q_L` along `cls`. -/
def next (T : TowerStage) : TowerStage where
  S := Stage.pb T.S (.q none) T.cls
  rc k := match k with
    | 0 => ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩
    | k + 1 => (T.rc k).comp (Stage.toCont (Stage.pbProj T.S (.q none) T.cls))

end TowerStage

/-- The tower `B_n`. -/
def tower : ℕ → TowerStage
  | 0 => ⟨Stage.prim .ray, fun _ => ⟨fun x => x.1, continuous_subtype_val⟩⟩
  | n + 1 => (tower n).next

/-- **The tower constraint**: `x_(i+1)` is finite iff `x_i ∈ O`. -/
theorem tower_constraint : ∀ (n : ℕ) (x : (tower n).S.X) (k : ℕ), k < n →
    ((tower n).rc k x ≠ ⊤ ↔ (tower n).rc (k + 1) x ∈ O)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, x, 0, _ => by
    obtain ⟨⟨x', y⟩, h₁, h₂, heq⟩ := x
    change y ≠ ⊤ ↔ (tower n).rc 0 ⟨x', h₁⟩ ∈ O
    have e : ((tower n).rc 0 ⟨x', h₁⟩ ∈ O) = (y ≠ ⊤) := heq
    rw [e]
  | n + 1, x, k + 1, hk => by
    obtain ⟨⟨x', y⟩, h₁, h₂, heq⟩ := x
    exact tower_constraint n ⟨x', h₁⟩ k (Nat.lt_of_succ_lt_succ hk)

/-- A chosen countable ordinal for the first coordinate of `b_n`. -/
def w₀ : W := Classical.arbitrary W

/-- `b_n = (0, ∞, …, ∞)`, with the proof that its last coordinate is not in `O`. -/
def bAux : (n : ℕ) → {x : (tower n).S.X // (tower n).rc 0 x ∉ O}
  | 0 => ⟨⟨ordPt w₀, mem_univ _⟩, ordPt_notMem_O w₀⟩
  | n + 1 => ⟨⟨((bAux n).1.1, ⊤), (bAux n).1.2, mem_univ _,
      propext ⟨fun h => absurd h (bAux n).2, fun h => absurd rfl h⟩⟩, top_notMem_O⟩

/-- `t_n = (∞, …, ∞)`. -/
def tAux : (n : ℕ) → {x : (tower n).S.X // (tower n).rc 0 x ∉ O}
  | 0 => ⟨⟨(⊤ : L), mem_univ _⟩, top_notMem_O⟩
  | n + 1 => ⟨⟨((tAux n).1.1, ⊤), (tAux n).1.2, mem_univ _,
      propext ⟨fun h => absurd h (tAux n).2, fun h => absurd rfl h⟩⟩, top_notMem_O⟩

def bPt (n : ℕ) : (tower n).S.X := (bAux n).1

def tPt (n : ℕ) : (tower n).S.X := (tAux n).1

/-- The first coordinate of `b_n` is the ordinal point. -/
theorem first_bPt : ∀ n, (tower n).rc n (bPt n) = ordPt w₀
  | 0 => rfl
  | n + 1 => first_bPt n

/-- The first coordinate of `t_n` is `∞`. -/
theorem first_tPt : ∀ n, (tower n).rc n (tPt n) = ⊤
  | 0 => rfl
  | n + 1 => first_tPt n

/-! ### Digital tuples -/

/-- `Z_j ⊆ Dg^ℕ`: digital tuples of length `j` with the tower constraint. -/
def Zset (j : ℕ) : Set (ℕ → Dg) :=
  {y | (∀ i, i + 1 < j → (y (i + 1) ≠ Dg.top ↔ ∃ α, y i = Dg.mid α)) ∧
    ∀ i, j ≤ i → y i = Dg.top}

/-- `Z_j` as a space. -/
abbrev Z (j : ℕ) : TopCat := TopCat.of (Zset j)

theorem continuous_coord_Z (j i : ℕ) : Continuous fun y : Zset j => y.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- Digitalization of the first `n` coordinates. -/
def rhoFun (n : ℕ) (x : (tower n).S.X) : ℕ → Dg :=
  fun i => if i < n then dig ((tower n).rc (n - i) x) else Dg.top

theorem rhoFun_mem (n : ℕ) (x : (tower n).S.X) : rhoFun n x ∈ Zset n := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h2 : i < n := by omega
    simp only [rhoFun, ite_eq_left hi, ite_eq_left h2]
    rw [ne_eq, dig_eq_top_iff, ← ne_eq, dig_mid_iff]
    have := tower_constraint n x (n - (i + 1)) (by omega)
    rwa [show n - (i + 1) + 1 = n - i by omega] at this
  · simp only [rhoFun, ite_eq_right (not_lt.mpr hi)]

/-- `ρ_n : B_n → Z_n`. -/
def rho (n : ℕ) : C(TopCat.of (tower n).S.X, Z n) :=
  ⟨fun x => ⟨rhoFun n x, rhoFun_mem n x⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_if_const _ (fun _ => continuous_dig.comp ((tower n).rc (n - i)).continuous)
      (fun _ => continuous_const)⟩

/-- Dropping the last digital coordinate. -/
def tauFun (j : ℕ) (y : ℕ → Dg) : ℕ → Dg := fun i => if i < j then y i else Dg.top

theorem tauFun_mem (j : ℕ) {y : ℕ → Dg} (hy : y ∈ Zset (j + 1)) : tauFun j y ∈ Zset j := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h2 : i < j := by omega
    simp only [tauFun, ite_eq_left hi, ite_eq_left h2]
    exact hy.1 i (by omega)
  · simp only [tauFun, ite_eq_right (not_lt.mpr hi)]

/-- `τ_j : Z_(j+1) → Z_j`. -/
def tau (j : ℕ) : C(Z (j + 1), Z j) :=
  ⟨fun y => ⟨tauFun j y.1, tauFun_mem j y.2⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_if_const _ (fun _ => continuous_coord_Z (j + 1) i)
      (fun _ => continuous_const)⟩

/-- `Z_1 → S`: finiteness of the first digital coordinate. -/
def qZ : C(Z 1, TopCat.of Prop) :=
  ⟨fun y => y.1 0 ≠ Dg.top, continuous_Prop.mpr (isOpen_ne_top.preimage (continuous_coord_Z 1 0))⟩

/-! ### Path-constancy -/

theorem rho_pathConst (n : ℕ) (x x' : TopCat.of (tower n).S.X) (h : Joined x x') :
    rho n x = rho n x' := by
  obtain ⟨p⟩ := h
  apply Subtype.ext
  funext i
  change rhoFun n x i = rhoFun n x' i
  unfold rhoFun
  split_ifs with hi
  · let γ : C(I, L) := ((tower n).rc (n - i)).comp p.toContinuousMap
    let γ' : C(I, L) := ((tower n).rc (n - i - 1)).comp p.toContinuousMap
    have hcon : ∀ t, (γ' t ≠ ⊤ ↔ γ t ∈ O) := fun t => by
      have := tower_constraint n (p t) (n - i - 1) (by omega)
      rwa [show n - i - 1 + 1 = n - i by omega] at this
    have hO : (∀ t, γ t ∈ O) ∨ (∀ t, γ t ∉ O) := by
      rcases lpath_top_or γ' with h | h
      · exact Or.inr fun t ht => ((hcon t).mpr ht) (h t)
      · exact Or.inl fun t => (hcon t).mp (h t)
    have := lpath_dig_const γ hO 0 1
    simp only [γ, ContinuousMap.comp_apply, Path.coe_toContinuousMap, Path.source,
      Path.target] at this
    exact this
  · rfl

theorem tau_pathConst (j : ℕ) (y y' : Z (j + 1)) (h : Joined y y') : tau j y = tau j y' := by
  obtain ⟨p⟩ := h
  apply Subtype.ext
  funext i
  change tauFun j y.1 i = tauFun j y'.1 i
  unfold tauFun
  split_ifs with hi
  · let c : C(I, Dg) := ⟨fun t => (p t).1 i, (continuous_coord_Z (j + 1) i).comp p.continuous⟩
    let c' : C(I, Dg) :=
      ⟨fun t => (p t).1 (i + 1), (continuous_coord_Z (j + 1) (i + 1)).comp p.continuous⟩
    have hcon : ∀ t, (c' t ≠ Dg.top ↔ ∃ α, c t = Dg.mid α) := fun t =>
      (p t).2.1 i (by omega)
    have := (show c 0 = c 1 by
      rcases dpath_top_or c' with h | h
      · exact dpath_C c (fun t α hα => (hcon t).mpr ⟨α, hα⟩ (h t)) 0 1
      · exact dpath_mid c (fun t => (hcon t).mp (h t)) 0 1)
    simp only [c, ContinuousMap.coe_mk, Path.source, Path.target] at this
    exact this
  · rfl

theorem qZ_pathConst (y y' : Z 1) (h : Joined y y') : qZ y = qZ y' := by
  obtain ⟨p⟩ := h
  let c : C(I, Dg) := ⟨fun t => (p t).1 0, (continuous_coord_Z 1 0).comp p.continuous⟩
  change (y.1 0 ≠ Dg.top) = (y'.1 0 ≠ Dg.top)
  have h0 : c 0 = y.1 0 := by simp [c]
  have h1 : c 1 = y'.1 0 := by simp [c]
  rcases dpath_top_or c with h | h
  · rw [← h0, ← h1, h 0, h 1]
  · rw [← h0, ← h1]
    exact propext ⟨fun _ => h 1, fun _ => h 0⟩

/-! ### Separation -/

theorem sepZ : ∀ (j : ℕ), 1 ≤ j → ∀ (y y' : Z j), y.1 0 ≠ Dg.top → y'.1 0 = Dg.top →
    etaIter j (Z j) y ≠ etaIter j (Z j) y'
  | 0, h, _, _, _, _ => absurd h (by norm_num)
  | 1, _, y, y', hy, hy' => by
    apply etaIter_succ_ne_of_pathConst qZ qZ_pathConst (m := 0)
    change qZ y ≠ qZ y'
    intro e
    have e' : (y.1 0 ≠ Dg.top) = (y'.1 0 ≠ Dg.top) := e
    rw [e'] at hy
    exact hy hy'
  | j + 2, _, y, y', hy, hy' => by
    apply etaIter_succ_ne_of_pathConst (tau (j + 1)) (tau_pathConst (j + 1))
    apply sepZ (j + 1) (by omega)
    · change tauFun (j + 1) y.1 0 ≠ Dg.top
      simpa [tauFun] using hy
    · change tauFun (j + 1) y'.1 0 = Dg.top
      simpa [tauFun] using hy'

/-- **`b_n` and `t_n` are separated at height `n + 1`** (for `n ≥ 1`). -/
theorem sepB (n : ℕ) (hn : 1 ≤ n) :
    etaIter (n + 1) (TopCat.of (tower n).S.X) (bPt n) ≠
      etaIter (n + 1) (TopCat.of (tower n).S.X) (tPt n) := by
  apply etaIter_succ_ne_of_pathConst (rho n) (rho_pathConst n)
  apply sepZ n hn
  · change rhoFun n (bPt n) 0 ≠ Dg.top
    simp only [rhoFun, ite_eq_left (show 0 < n by omega), Nat.sub_zero, first_bPt]
    rw [ne_eq, dig_eq_top_iff]
    exact (ordPt_lt_top w₀).ne
  · change rhoFun n (tPt n) 0 = Dg.top
    simp only [rhoFun, ite_eq_left (show 0 < n by omega), Nat.sub_zero, first_tPt, dig_top]

/-- **Unbounded depth of the tower.** -/
theorem tower_unboundedDepth :
    UnboundedDepth (Stage.towerTop fun n => (tower n).S) bPt tPt := by
  intro k
  exact ⟨k + 1, etaIter_ne_of_le (by omega : k ≤ k + 1 + 1) (sepB (k + 1) (by omega))⟩

end RealContinuity
