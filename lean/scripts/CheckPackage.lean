import ElementaryToposes
import ToposPort
import Cohesion
import Positive
import RealContinuity
import Counterexample
import PointlessEnd
import ContinuityChoice
import ModalForm
import InternalHeight
import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 10000
open Lean in
run_cmd do
  let env ← getEnv
  let expected : List Name := [
    `Cohesion,
    `Cohesion.Cohesive,
    `Cohesion.Continuity,
    `Cohesion.Precohesive,
    `Cohesion.Pullbacks,
    `Cohesion.Quality,
    `Cohesion.Results,
    `ContinuityChoice,
    `ContinuityChoice.CrispEM,
    `ContinuityChoice.DepProd,
    `ContinuityChoice.Main,
    `ContinuityChoice.Sharp,
    `ContinuityChoice.SharpChoice,
    `Counterexample,
    `Counterexample.Continuity,
    `Counterexample.ContinuityWitness,
    `Counterexample.Groups,
    `Counterexample.IndexCategories,
    `Counterexample.Main,
    `Counterexample.NonFiniteComplete,
    `Counterexample.NullstellensatzCriterion,
    `Counterexample.Precohesive,
    `Counterexample.PresheafReflection,
    `Counterexample.ProductTransfer,
    `Counterexample.PullbackObstruction,
    `ElementaryToposes,
    `ElementaryToposes.Basic,
    `ElementaryToposes.Closed.Boundary,
    `ElementaryToposes.Closed.Classifier,
    `ElementaryToposes.Closed.LeftExact,
    `ElementaryToposes.Closed.Objects,
    `ElementaryToposes.Closed.Products,
    `ElementaryToposes.Closed.ReflectedMono,
    `ElementaryToposes.Closed.Reflector,
    `ElementaryToposes.Closed.Topos,
    `ElementaryToposes.DependentProduct,
    `ElementaryToposes.EqualizerPullback,
    `ElementaryToposes.Extensive,
    `ElementaryToposes.Main,
    `ElementaryToposes.MonoPushout,
    `ElementaryToposes.Predicates,
    `ElementaryToposes.Regular,
    `ElementaryToposes.Tests,
    `ElementaryToposes.Unions,
    `ElementaryToposes.Universal,
    `InternalHeight,
    `InternalHeight.Comparison,
    `InternalHeight.FiniteHeight,
    `InternalHeight.Main,
    `InternalHeight.Quotient,
    `InternalHeight.StageBounds,
    `InternalHeight.TwoValued,
    `ModalForm,
    `ModalForm.Generic,
    `ModalForm.LongRay,
    `ModalForm.PointlessEndModel,
    `PointlessEnd,
    `PointlessEnd.Adjoints,
    `PointlessEnd.CartesianCore,
    `PointlessEnd.Charts,
    `PointlessEnd.Cohen,
    `PointlessEnd.Contraction,
    `PointlessEnd.DepProd,
    `PointlessEnd.Exponential,
    `PointlessEnd.FanTheorem,
    `PointlessEnd.FullContinuity,
    `PointlessEnd.Glued,
    `PointlessEnd.Logic,
    `PointlessEnd.Main,
    `PointlessEnd.ModelCuts,
    `PointlessEnd.Paths,
    `PointlessEnd.Principles,
    `PointlessEnd.RFlat,
    `PointlessEnd.RealCuts,
    `PointlessEnd.RealObject,
    `PointlessEnd.RealOrder,
    `PointlessEnd.SharpChoice,
    `PointlessEnd.Site,
    `PointlessEnd.SpatialCore,
    `PointlessEnd.Subobjects,
    `PointlessEnd.Witness,
    `PointlessEnd.Words,
    `Positive,
    `Positive.Audit,
    `Positive.BooleanBase,
    `Positive.BooleanTopos,
    `Positive.ClosedBoolean,
    `Positive.ClosedClassifierShape,
    `Positive.ClosedGluing,
    `Positive.ClosedRestriction,
    `Positive.ClosedShapeTransfer,
    `Positive.Codiscrete,
    `Positive.CodiscreteInterval,
    `Positive.Cohesive,
    `Positive.Continuity,
    `Positive.Decomposition,
    `Positive.ElementaryLocalSections,
    `Positive.ExponentialComparison,
    `Positive.Gluing,
    `Positive.IntervalCohesion,
    `Positive.IntervalConstruction,
    `Positive.IntervalCover,
    `Positive.IntervalImages,
    `Positive.IntervalObstruction,
    `Positive.LocalIntervalCover,
    `Positive.LocalSections,
    `Positive.Main,
    `Positive.NaturalInterval,
    `Positive.OpenPart,
    `Positive.OpenQuality,
    `Positive.OpenRestriction,
    `Positive.OpenSupport,
    `Positive.PrincipalFilter,
    `Positive.Subterminals,
    `RealContinuity,
    `RealContinuity.Adjoints,
    `RealContinuity.ConnectedPower,
    `RealContinuity.Coverage,
    `RealContinuity.DedekindCuts,
    `RealContinuity.Designated,
    `RealContinuity.EndpointCharts,
    `RealContinuity.FiniteHeight,
    `RealContinuity.GoodSpaces,
    `RealContinuity.Instances,
    `RealContinuity.LongRay,
    `RealContinuity.LongRayChart,
    `RealContinuity.LongRayGood,
    `RealContinuity.LongRayMaps,
    `RealContinuity.Main,
    `RealContinuity.ModelCuts,
    `RealContinuity.OrderHomotopy,
    `RealContinuity.PathQuotient,
    `RealContinuity.Precohesive,
    `RealContinuity.RNull,
    `RealContinuity.RNullChar,
    `RealContinuity.RealObject,
    `RealContinuity.Separator,
    `RealContinuity.SheafLogic,
    `RealContinuity.SheafSeparator,
    `RealContinuity.Stage,
    `RealContinuity.StageInduction,
    `RealContinuity.StageTriv,
    `RealContinuity.Tower,
    `ToposPort,
    `ToposPort.AbstractPower,
    `ToposPort.AbstractPowerColimits,
    `ToposPort.AbstractPowerImages,
    `ToposPort.Adhesive,
    `ToposPort.ClassifierLogic,
    `ToposPort.ClosedClassifier,
    `ToposPort.ClosedConservativity,
    `ToposPort.ClosedEqualizers,
    `ToposPort.ClosedKernelPair,
    `ToposPort.ClosedLimits,
    `ToposPort.ClosedLocalMaps,
    `ToposPort.ClosedSubtopos,
    `ToposPort.ClosedTopos,
    `ToposPort.ComplementDescent,
    `ToposPort.ComplementedInclusion,
    `ToposPort.CoreflexivePullback,
    `ToposPort.DoublePushout,
    `ToposPort.Elementary,
    `ToposPort.ElementaryResults,
    `ToposPort.Extensive,
    `ToposPort.FullSlicePower,
    `ToposPort.Heyting,
    `ToposPort.LibraryInputs,
    `ToposPort.PowerClosed,
    `ToposPort.PowerColimits,
    `ToposPort.PowerImages,
    `ToposPort.PowerObjects,
    `ToposPort.PowerStar,
    `ToposPort.PullbackAdjoints,
    `ToposPort.Regular,
    `ToposPort.SliceClassifier,
    `ToposPort.SliceClosed,
    `ToposPort.StarProducts,
    `ToposPort.SubobjectOver,
    `ToposPort.SubobjectQuantification,
    `ToposPort.SubterminalSlice,
    `ToposPort.UniversalCoproducts,
    `ToposPort.VanKampen,
    `ToposPort.VanKampenCube]
  for name in expected do
    unless env.header.moduleNames.contains name do
      throwError "Missing module {name}"
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`ElementaryToposes, `ToposPort, `Cohesion, `Positive, `RealContinuity, `Counterexample, `PointlessEnd, `ContinuityChoice, `ModalForm, `InternalHeight].any (fun k => k.isPrefixOf mod) do continue
    modules := modules + 1
    logInfo m!"{mod} has {data.constNames.size} declarations"
    for name in data.constNames do
      count := count + 1
      for axName in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axName do
          throwError "{name} depends on {axName}"
        used := used.insert axName
  unless modules == expected.length do throwError "Unexpected module coverage: {modules}"
  if count == 0 then throwError "No library declarations found"
  logInfo m!"Checked {count} declarations in {modules} modules using {used.toList}"

#print axioms ToposPort.elementaryTopos_adhesive
#print axioms ToposPort.elementaryTopos_finitaryExtensive
#print axioms ToposPort.elementaryTopos_regular
#print axioms ToposPort.elementaryTopos_pullback_isLeftAdjoint
#print axioms Positive.CohesiveMorphism.locallyConnected
#print axioms Positive.CohesiveMorphism.open_closed_decomposition
#print axioms PointlessEnd.Chart.main
#print axioms RealContinuity.main
#print axioms ContinuityChoice.main
