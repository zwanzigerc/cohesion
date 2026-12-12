import InternalHeight

/-!
# The final statements of the continuity-model addition, printed

`lake env lean InternalHeightStatements.lean` prints the main theorem of `InternalHeight` (the
readings of the hypotheses of Agda's `FiniteHeightContinuity` in the continuity model) and the
definitions it uses.
-/

open CategoryTheory Limits MonoidalCategory RealContinuity RealContinuity.Stage InternalHeight

set_option pp.proofs false

-- The main theorem.
#check @InternalHeight.main

-- Supporting statements.
#check @InternalHeight.finiteHeight
#check @InternalHeight.finiteHeight'
#check @InternalHeight.sfh_all
#check @InternalHeight.exists_factor
#check @InternalHeight.eta_path
#check @InternalHeight.eta_homotopic
#check @InternalHeight.etaIt_natural
#check @InternalHeight.etaIt_succ'
#check @InternalHeight.etaIt_kappa
#check @InternalHeight.evAt_Tmap_eta
#check @InternalHeight.etaIt_ne_of_etaIter_ne
#check @InternalHeight.tower_sep
#check @InternalHeight.unboundedDepth
#check @InternalHeight.eqSub_eq_bot
#check @InternalHeight.countableChoice
#check @InternalHeight.subterminal_eq_bot_or_top
#check @RealContinuity.sepB

-- The definitions.
#print InternalHeight.realR
#print InternalHeight.evAt
#print InternalHeight.Q
#print InternalHeight.eta
#print InternalHeight.Qmap
#print InternalHeight.Qit
#print InternalHeight.etaIt
#print InternalHeight.QmapIt
#print InternalHeight.shiftIt
#print InternalHeight.gpt
#print InternalHeight.FH
#print InternalHeight.SFH
#print InternalHeight.Tsh
#print InternalHeight.Tmap
#print InternalHeight.kappa1
#print InternalHeight.kappa
#print InternalHeight.bGl
#print InternalHeight.tGl
#print InternalHeight.eqSub
#print InternalHeight.neg
#print RealContinuity.Stage.RD
#print RealContinuity.Stage.rdIso
#print RealContinuity.towerB
#print RealContinuity.tower
#print RealContinuity.bPt
#print RealContinuity.tPt
#print RealContinuity.Qiter
#print RealContinuity.etaIter
