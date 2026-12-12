import ModalForm

/-!
# The final statements of `ModalForm`, printed

`lake env lean ModalFormStatements.lean` prints the main theorems of the two models in modal
form, the generic theorems connecting the modal and the adjoint forms, the model-level
identifications, and the definitions.
-/

open CategoryTheory Limits MonoidalCategory ModalForm

set_option pp.proofs false

-- The main theorems.
#check @ModalForm.LongRay.main
#check @ModalForm.PointlessEndModel.main

-- The generic theorems.
#check @ModalForm.shapeMonad_toFunctor
#check @ModalForm.shapeMonad_η
#check @ModalForm.flatComonad_toFunctor
#check @ModalForm.flatComonad_ε
#check @ModalForm.sharpMonad_toFunctor
#check @ModalForm.sharpMonad_η
#check @ModalForm.isIso_shapeMonad_μ
#check @ModalForm.isIso_flatComonad_δ
#check @ModalForm.isIso_sharpMonad_μ
#check @ModalForm.shapeFlatAdj
#check @ModalForm.flatSharpAdj
#check @ModalForm.sharp_preservesFiniteLimits
#check @ModalForm.isDiscrete_iff_exists_iso
#check @ModalForm.isDiscrete_iff_isIso_shapeUnit
#check @ModalForm.flat_lift_transpose
#check @ModalForm.discrete_map_theta
#check @ModalForm.epi_flatCounit_shapeUnit
#check @ModalForm.isDiscrete_ihom
#check @ModalForm.shapeUnit_comp_shapeComparison
#check @ModalForm.shapeComparison_unique
#check @ModalForm.shapeComparison_discrete
#check @ModalForm.isIso_shapeComparison_discrete_iff
#check @ModalForm.mono_shapeComparison_discrete_iff
#check @ModalForm.shapeContinuity_iff

-- The model-level identifications.
#check @ModalForm.LongRay.isIso_shapeUnit_iff_rdNull
#check @ModalForm.LongRay.sharpObj_eq
#check @ModalForm.LongRay.sharpOver_eq
#check @ModalForm.LongRay.points_map_shapeUnit
#check @ModalForm.LongRay.gptOf_shapeUnit_eq_iff
#check @ModalForm.PointlessEndModel.isIso_shapeUnit_iff_rdNull
#check @ModalForm.PointlessEndModel.sharpObj_eq
#check @ModalForm.PointlessEndModel.sharpOver_eq

-- The definitions.
#print ModalForm.shape
#print ModalForm.shapeUnit
#print ModalForm.flat
#print ModalForm.flatCounit
#print ModalForm.sharp
#print ModalForm.sharpUnit
#print ModalForm.shapeMonad
#print ModalForm.flatComonad
#print ModalForm.sharpMonad
#print ModalForm.IsDiscrete
#print ModalForm.shapeComparison
#print ModalForm.ShapeContinuity
#print Cohesion.PrecohesiveMorphism.continuityComparison
#print Cohesion.continuityComparison
#print Cohesion.PrecohesiveMorphism.Continuity
#print InternalHeight.etaIt
#print InternalHeight.gptOf
