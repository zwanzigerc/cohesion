import Cohesion
import ToposPort
import Positive
import Counterexample
import RealContinuity
import PointlessEnd
import InternalHeight
import ContinuityChoice
import ModalForm
import Mathlib.CategoryTheory.Topos.Sheaf
import Lean.Util.CollectAxioms

/-!
# Integration audit

Run `lake env lean IntegrationAudit.lean` after `lake build`.

1. `#print axioms` for the main results of the applications and for the elementary-topos
   results used by the applications.
2. An exhaustive check of every constant declared in eleven `ToposPort` modules.
3. An exhaustive check of every constant in the project namespaces, including the
   elementary topos dependency.
4. Checked uses of the endpoints in independent universes and on stock presheaf toposes.
   This file imports the application libraries. The elementary topos library’s scripts/ClientImports.lean
   checks the generic examples using only ToposPort.Extensive, ToposPort.Adhesive and
   ToposPort.VanKampenCube.

The checks in 2 and 3 fail with an error on any axiom other than `propext`, `Classical.choice`
and `Quot.sound`.
-/

open Lean Elab Command

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-! ## 1. Main results -/

#print axioms Positive.PrecohesiveMorphism.locallyConnected_of_continuity
#print axioms Positive.CohesiveMorphism.locallyConnected
#print axioms Positive.PrecohesiveMorphism.locallyConnected_of_terminal_codiscrete_classifier
#print axioms Positive.CohesiveMorphism.open_closed_decomposition
#print axioms Positive.PrecohesiveMorphism.decomposition
#print axioms Positive.CohesiveMorphism.decomposition
#print axioms Positive.OpenClosedDecomposition.openRestriction_isQualityType
#print axioms Positive.OpenClosedDecomposition.closedRestriction
#print axioms Cohesion.counterexample_not_continuous_via_positive_theorem
#print axioms RealContinuity.main
#print axioms PointlessEnd.Chart.main
#print axioms ContinuityChoice.main
#print axioms InternalHeight.main
#print axioms ModalForm.LongRay.main
#print axioms ModalForm.PointlessEndModel.main

/-! Endpoints for further elementary-topos clients -/

#print axioms ToposPort.elementaryTopos_adhesive
#print axioms ToposPort.elementaryTopos_finitaryExtensive
#print axioms ToposPort.elementaryTopos_mono_pushout
#print axioms ToposPort.elementaryTopos_isPullback_of_mono_pushout
#print axioms ToposPort.strictInitialObjects
#print axioms ToposPort.isPullback_coprod_initial

/-! Discharged inputs, regularity, and the client closed reflection -/

#print axioms ToposPort.elementaryTopos_hasFiniteColimits
#print axioms ToposPort.elementaryTopos_sliceClosed
#print axioms ToposPort.elementaryTopos_slicesCartesianClosed
#print axioms ToposPort.isPullback_coequalizer_unop
#print axioms ToposPort.elementaryTopos_pullback_isLeftAdjoint
#print axioms ToposPort.elementaryTopos_epis_stable_under_base_change
#print axioms ToposPort.elementaryTopos_regular
#print axioms ToposPort.ClosedSubtopos.closedClassifier
#print axioms ToposPort.ClosedSubtopos.closed_hasSubobjectClassifier
#print axioms ToposPort.ClosedSubtopos.elementaryClosedClassifier
#print axioms ToposPort.ClosedSubtopos.functor_preservesFiniteLimits
#print axioms ToposPort.ClosedSubtopos.reflector_leftExact

/-! ## 2. Every constant of the selected modules -/

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let newModules : List Name :=
    [`ToposPort.Adhesive, `ToposPort.ClassifierLogic, `ToposPort.ClosedClassifier,
     `ToposPort.ClosedEqualizers, `ToposPort.CoreflexivePullback, `ToposPort.Extensive,
     `ToposPort.PullbackAdjoints, `ToposPort.Regular, `ToposPort.UniversalCoproducts,
     `ToposPort.LibraryInputs, `ToposPort.ElementaryResults]
  let mut count : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if newModules.contains env.header.moduleNames[idx.toNat]! then
        count := count + 1
        let axs ← Lean.collectAxioms n
        for a in axs do
          unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
  logInfo m!"Audited {count} constants declared in the 11 selected modules: \
    only propext, Classical.choice, Quot.sound."

/-! ## 3. Every constant of the project namespaces -/

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let prefixes : List Name :=
    [`ElementaryToposes, `ToposPort, `Cohesion, `Positive, `Counterexample, `Precohesion,
     `RealContinuity, `PointlessEnd, `InternalHeight, `ContinuityChoice, `ModalForm]
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    if prefixes.any (·.isPrefixOf n) then
      let axs ← Lean.collectAxioms n
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
      count := count + 1
  logInfo m!"Audited {count} project constants: only propext, Classical.choice, Quot.sound."

/-! ## 4. The endpoints for further elementary-topos clients -/

namespace IntegrationAudit

open CategoryTheory CategoryTheory.Limits

universe v₁ u₁ w₁ w₂

section

variable {E : Type u₁} [Category.{v₁} E] [CartesianMonoidalCategory E] [MonoidalClosed E]
  [HasSubobjectClassifier E] [HasFiniteLimits E]

example : Adhesive E := ToposPort.elementaryTopos_adhesive
example : FinitaryExtensive E := ToposPort.elementaryTopos_finitaryExtensive
example : HasStrictInitialObjects E := ToposPort.strictInitialObjects

/- A mono `m : A ⟶ B` pushed out along any `f : A ⟶ C` yields a mono out of `C`, and the square
is a pullback. -/
example {A B C D : E} (m : A ⟶ B) [Mono m] (f : A ⟶ C) (i : B ⟶ D) (n : C ⟶ D)
    (h : IsPushout m f i n) : Mono n ∧ IsPullback m f i n :=
  ⟨ToposPort.elementaryTopos_mono_pushout h, ToposPort.elementaryTopos_isPullback_of_mono_pushout h⟩

/- The coproduct inclusions intersect in the initial object. -/
example [HasInitial E] [HasBinaryCoproducts E] (X Y : E) :
    IsPullback (initial.to X) (initial.to Y) (coprod.inl : X ⟶ X ⨿ Y) coprod.inr :=
  ToposPort.isPullback_coprod_initial X Y

/- With the pushouts supplied by the topos itself (Paré's theorem). -/
example {A B C : E} (m : A ⟶ B) [Mono m] (f : A ⟶ C) :
    letI := ToposPort.elementaryTopos_hasFiniteColimits (C := E)
    Mono (pushout.inr m f) :=
  letI := ToposPort.elementaryTopos_hasFiniteColimits (C := E)
  ToposPort.elementaryTopos_mono_pushout (IsPushout.of_hasPushout m f)

/- Universality for diagrams indexed in independent universes. -/
example {J : Type w₁} [Category.{w₂} J] {F : J ⥤ E} (c : Cocone F) (hc : IsColimit c) :
    IsUniversalColimit c :=
  ToposPort.elementaryTopos_isUniversalColimit c hc

/- Pushouts along monomorphisms are van Kampen. -/
example {A B C D : E} {m : A ⟶ B} [Mono m] {f : A ⟶ C} {i : B ⟶ D} {n : C ⟶ D}
    (h : IsPushout m f i n) : h.IsVanKampen :=
  ToposPort.elementaryTopos_monoPushout_isVanKampen h

end

/- The stock presheaf toposes satisfy the hypotheses. -/
example {I : Type} [SmallCategory I] : Adhesive (Iᵒᵖ ⥤ Type) := ToposPort.elementaryTopos_adhesive
example {I : Type} [SmallCategory I] : FinitaryExtensive (Iᵒᵖ ⥤ Type) :=
  ToposPort.elementaryTopos_finitaryExtensive

end IntegrationAudit
