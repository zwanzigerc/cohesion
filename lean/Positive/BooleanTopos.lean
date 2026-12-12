import Positive.BooleanBase
import ToposPort.UniversalCoproducts

/-! # Local connectedness over a Boolean elementary topos

This removes the separate extensivity hypotheses from the categorical
Boolean-base argument. Booleanity is stated by requiring every monomorphism
to be an inclusion of a binary coproduct summand.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits

universe v u₁ u₂
namespace Positive
variable {E : Type u₁} {S : Type u₂} [Category.{v} E] [Category.{v} S]
  [HasFiniteLimits E] [HasFiniteLimits S]
  [CartesianMonoidalCategory E] [CartesianMonoidalCategory S]
  [MonoidalClosed E] [MonoidalClosed S]
  [HasSubobjectClassifier E] [HasSubobjectClassifier S]

/-- Over a Boolean elementary topos, pre-cohesion implies local connectedness. -/
theorem locallyConnected_of_boolean_elementaryTopos
    (p : Cohesion.PrecohesiveMorphism E S)
    (hBoolean : ∀ {A B : S} (m : A ⟶ B) [Mono m], IsComplementedInclusion m) :
    p.LocallyConnected := by
  let := ToposPort.elementaryTopos_finitaryExtensive (C := E)
  let := ToposPort.elementaryTopos_finitaryExtensive (C := S)
  apply locallyConnected_of_complementedMonomorphisms p
  exact hBoolean

end Positive
