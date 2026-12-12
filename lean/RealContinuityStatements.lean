import RealContinuity

/-!
# The final statements, printed

`lake env lean RealContinuityStatements.lean` prints the main theorem of the ordinary
real-cohesion countermodel, the real-object and real-null statements, and the
definitions of the concrete objects they mention.
-/

open CategoryTheory Limits MonoidalCategory RealContinuity RealContinuity.Stage

set_option pp.proofs false

-- The main theorem.
#check @RealContinuity.main

-- The real object and the real-null classification.
#check @RealContinuity.realObject_iso
#check @RealContinuity.realNull_iff_constant
#check @RealContinuity.Stage.rdNull_iff_constant
#check @RealContinuity.Stage.isNull_real_iff_rinv
#check @RealContinuity.Stage.triv_all

-- Non-vacuity: both kinds of instances of the classification, a nondegenerate topology,
-- and TypeTopology's form of disjointness for the generalized cuts of the model.
#check @RealContinuity.yreal_not_constant
#check @RealContinuity.yreal_not_rdNull
#check @RealContinuity.discNat_rdNull
#check @RealContinuity.bot_not_cover
#check @RealContinuity.Stage.GenCut.lt_of_mem

-- The concrete objects named in the statements.
#print RealContinuity.Stage.Sh
#print RealContinuity.Stage.topology
#print RealContinuity.Stage.Covers
#print RealContinuity.Stage.IsH
#print RealContinuity.Stage.IsPbProj
#print RealContinuity.IsStage
#print RealContinuity.GIdx
#print RealContinuity.Prim
#print RealContinuity.Stage.precohesive
#print RealContinuity.Stage.Qs
#print RealContinuity.Stage.ltQ
#print RealContinuity.Cuts.cutObject
#print RealContinuity.Cuts.IsGenCut
#print RealContinuity.Stage.constPath
#print RealContinuity.Stage.RInv
#print RealContinuity.towerB
#print RealContinuity.tower
#print RealContinuity.bPt
#print RealContinuity.tPt
#print RealContinuity.towerPts
#print RealContinuity.A
#print RealContinuity.eltB
#print RealContinuity.eltT
#print Cohesion.PrecohesiveMorphism.continuityComparison
#print Cohesion.PrecohesiveMorphism.MonicContinuity
#print Cohesion.PrecohesiveMorphism.Continuity
#print Cohesion.PrecohesiveMorphism.LocallyConnected

#print axioms RealContinuity.main
