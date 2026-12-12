import PointlessEnd

/-!
# The final statements of the pointless-end model, printed

`lake env lean PointlessEndStatements.lean` prints the main theorem of the pointless-end model
(the readings of the Agda hypotheses of nLab 2–3, and full continuity) and the definitions of
the concrete objects it mentions.
-/

open CategoryTheory Limits MonoidalCategory PointlessEnd PointlessEnd.Chart

set_option pp.proofs false

-- The main theorem.
#check @PointlessEnd.Chart.main

-- Supporting statements.
#check @PointlessEnd.Chart.cohesive
#check @PointlessEnd.Chart.FiveConditions.dense
#check @PointlessEnd.Chart.neg_root_eq_bot_of_bar
#check @PointlessEnd.Chart.sharpChoice_eq_top
#check @PointlessEnd.Chart.scAnte_eq
#check @PointlessEnd.Chart.exists_sharpOverπ_arrow
#check @PointlessEnd.Chart.piHomEquiv
#check @PointlessEnd.Chart.exists_piπ_arrow
#check @PointlessEnd.Chart.theta_eq_iff_path
#check @PointlessEnd.Chart.continuityComparison_bijective
#check @PointlessEnd.Chart.cantorIso
#check @PointlessEnd.Chart.discExpIso_ev
#check @PointlessEnd.Chart.rdIso
#check @PointlessEnd.Chart.contr_zero
#check @PointlessEnd.Chart.contr_one_factor
#check @PointlessEnd.Chart.smem_ltZero
#check @PointlessEnd.Chart.smem_leZero
#check @PointlessEnd.Chart.smem_sharpSub
#check @PointlessEnd.Chart.posT_ne_top
#check @PointlessEnd.P.bot_ne_top
#check @PointlessEnd.no_point

-- The concrete objects named in the statements.
#print PointlessEnd.Chart.Sh
#print PointlessEnd.Chart.topology
#print PointlessEnd.Chart.coverage
#print PointlessEnd.Chart
#print PointlessEnd.Chart.O
#print PointlessEnd.Chart.precohesive
#print PointlessEnd.Chart.RD
#print PointlessEnd.Chart.ltZero
#print PointlessEnd.Chart.leZero
#print PointlessEnd.Chart.Xc
#print PointlessEnd.Chart.X
#print PointlessEnd.Chart.u
#print PointlessEnd.Chart.t
#print PointlessEnd.Chart.posT
#print PointlessEnd.Chart.nonposT
#print PointlessEnd.Chart.Bopen
#print PointlessEnd.Chart.BPred
#print PointlessEnd.Chart.B
#print PointlessEnd.Chart.fib
#print PointlessEnd.Chart.barInner
#print PointlessEnd.Chart.barSub
#print PointlessEnd.Chart.uniformInner
#print PointlessEnd.Chart.uniformSub
#print PointlessEnd.Chart.allPos
#print PointlessEnd.Chart.Dense
#print PointlessEnd.Chart.ampBody
#print PointlessEnd.Chart.AMP
#print PointlessEnd.Chart.fanBody
#print PointlessEnd.Chart.FAN
#print PointlessEnd.Chart.sharpSub
#print PointlessEnd.Chart.sharpObj
#print PointlessEnd.Chart.sharpUnit
#print PointlessEnd.Chart.sharpRec
#print PointlessEnd.Chart.sharpCrispInd
#print PointlessEnd.Chart.sharpOver
#print PointlessEnd.Chart.axiomTBody
#print PointlessEnd.Chart.AxiomT
#print PointlessEnd.Chart.Fam
#print PointlessEnd.Chart.PiSh
#print PointlessEnd.Chart.scAnte
#print PointlessEnd.Chart.scCons
#print PointlessEnd.Chart.sharpChoice
#print PointlessEnd.Chart.FiveConditions
#print PointlessEnd.Chart.constPath
#print PointlessEnd.Chart.discSub
#print PointlessEnd.Chart.baseSubset
#print PointlessEnd.Chart.neg
#print Cohesion.PrecohesiveMorphism.continuityComparison
#print Cohesion.PrecohesiveMorphism.Continuity
#print Cohesion.CohesiveMorphism
