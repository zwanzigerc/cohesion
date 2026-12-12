import ContinuityChoice

/-!
# The final statements of the continuity-model sharp-choice addition, printed

`lake env lean ContinuityChoiceStatements.lean` prints the main theorem of `ContinuityChoice` (the
continuity countermodel of `RealContinuity` satisfies `R♭`, crisp excluded middle and sharp
choice, and refutes continuity) and the definitions it uses.
-/

open CategoryTheory Limits MonoidalCategory RealContinuity RealContinuity.Stage InternalHeight
  ContinuityChoice

set_option pp.proofs false

-- The main theorem.
#check @ContinuityChoice.main

-- Supporting statements.
#check @ContinuityChoice.sharpChoice_eq_top
#check @ContinuityChoice.scAnte_eq
#check @ContinuityChoice.scAnte_le_scCons
#check @ContinuityChoice.smem_scConsUnsharp
#check @ContinuityChoice.scCons_eq
#check @ContinuityChoice.sharpChoiceUnsharp_eq_top
#check @ContinuityChoice.exists_sharpOverπ_arrow
#check @ContinuityChoice.piHomEquiv
#check @ContinuityChoice.piUnlift_natural
#check @ContinuityChoice.exists_piπ_arrow
#check @ContinuityChoice.smem_sharpSub
#check @ContinuityChoice.sharpSub_eq_negneg
#check @ContinuityChoice.pointAt_mem
#check @ContinuityChoice.sharpSub_sharpSub
#check @ContinuityChoice.pullback_sharpSub
#check @ContinuityChoice.sharpRec_over
#check @ContinuityChoice.sharpCrispInd_over
#check @ContinuityChoice.crisp_em_inf
#check @ContinuityChoice.smem_disc_iff
#check @RealContinuity.Stage.rdNull_iff_constant
#check @RealContinuity.kappa_not_mono

-- The definitions.
#print RealContinuity.Stage.Sh
#print RealContinuity.Stage.topology
#print RealContinuity.Stage.Covers
#print RealContinuity.Stage.codisc
#print RealContinuity.Stage.points
#print RealContinuity.Stage.adjPointsCodisc
#print RealContinuity.Stage.RD
#print RealContinuity.Stage.constPath
#print RealContinuity.A
#print RealContinuity.eltB
#print RealContinuity.eltT
#print InternalHeight.neg
#print ContinuityChoice.sharpSub
#print ContinuityChoice.sharpObj
#print ContinuityChoice.sharpUnit
#print ContinuityChoice.sharpRec
#print ContinuityChoice.sharpCrispInd
#print ContinuityChoice.sharpOver
#print ContinuityChoice.sharpOverπ
#print ContinuityChoice.sharpOverUnit
#print ContinuityChoice.Fam
#print ContinuityChoice.PiSec
#print ContinuityChoice.piPre
#print ContinuityChoice.PiSh
#print ContinuityChoice.piπ
#print ContinuityChoice.trunc
#print ContinuityChoice.scAnte
#print ContinuityChoice.scConsUnsharp
#print ContinuityChoice.scCons
#print ContinuityChoice.sharpChoice
#print ContinuityChoice.sharpChoiceUnsharp
#print ContinuityChoice.pointwiseFam
#print ContinuityChoice.baseSubset
#print ContinuityChoice.discSub
#print RealContinuity.Cuts.forallAlong
