import SSSP.Auxiliary.ActivationBuckets
import SSSP.Auxiliary.AtomLocalSetup
import SSSP.Auxiliary.Chronology
import SSSP.Auxiliary.FamilySchedule
import SSSP.Auxiliary.OwnerCellSemantics
import SSSP.Auxiliary.OwnerDistances
import SSSP.Auxiliary.OwnerExitCorrectness
import SSSP.Auxiliary.OwnerExits
import SSSP.Auxiliary.OwnerFamilyCursorMetadata
import SSSP.Auxiliary.OwnerFamilyFuel
import SSSP.Auxiliary.OwnerFamilyInvariant
import SSSP.Auxiliary.OwnerFamilyPieces
import SSSP.Auxiliary.OwnerFamilyScan
import SSSP.Auxiliary.OwnerFamilySchedule
import SSSP.Auxiliary.OwnerFamilyStructural
import SSSP.Auxiliary.OwnerFamilyTermination
import SSSP.Auxiliary.OwnerLocalFeasibility
import SSSP.Auxiliary.OwnerPendingInvariant
import SSSP.Auxiliary.OwnerSchedulerCore
import SSSP.Auxiliary.OwnerSchedulerFeasibility
import SSSP.Auxiliary.OwnerSchedulerInvariants
import SSSP.Auxiliary.OwnerSchedulerStructural
import SSSP.Auxiliary.RadiusClassification
import SSSP.Evaluation.ChildAvailability
import SSSP.Evaluation.ClippedSemantics
import SSSP.Evaluation.LeafFeasibility
import SSSP.Evaluation.LoggedCost
import SSSP.Evaluation.LoggedCoverage
import SSSP.Evaluation.LoggedEvaluator
import SSSP.Evaluation.LoggedEvents
import SSSP.Evaluation.LoggedFeasibility
import SSSP.Evaluation.LoggedInvariant
import SSSP.Evaluation.LoggedProjection
import SSSP.Evaluation.PortionTopology
import SSSP.Evaluation.RootSemantics
import SSSP.Evaluation.RunAvailability
import SSSP.Evaluation.SlotCorrectness
import SSSP.Evaluation.SlotEvaluator
import SSSP.Evaluation.TemporalPosting
import SSSP.Evaluation.TightFrontier
import SSSP.Evaluation.TightPathDecomposition
import SSSP.Evaluation.TightRelaxation
import SSSP.External.ForestTreeQueries
import SSSP.External.StaticTreeQueries
import SSSP.Local.OwnerAssignmentConstruction
import SSSP.Local.OwnerCorridorConstruction
import SSSP.Local.OwnerDecompositionConstruction
import SSSP.Local.OwnerForestLabeling
import SSSP.Local.OwnerLabelPropagation
import SSSP.Local.OwnerPivotConstruction
import SSSP.Local.OwnerRetainedEdges
import SSSP.Local.OwnerRootValues
import SSSP.Local.SeededOwnerLabels
import SSSP.Local.StateArcEnumeration
import SSSP.Outer.BlockEdgeScan
import SSSP.Outer.BlockMSTConstruction
import SSSP.Outer.BottleneckPropagation
import SSSP.Outer.DAGPropagation
import SSSP.Outer.FinalCorrectness
import SSSP.Outer.OuterBottleneckConstruction
import SSSP.Outer.OuterEvaluationSemantics
import SSSP.Outer.QuotientConstruction
import SSSP.Outer.SeedInitialization
import SSSP.Outer.ShortestPaths
import SSSP.Outer.TheoremMain
import SSSP.Outer.TreeBottleneckPropagation
import SSSP.Outer.TreeEdgeWeights
import SSSP.Outer.TreeNetworkConstruction
import SSSP.Outer.TreeParentEdges
import SSSP.Outer.TreeRootValues
import SSSP.Outer.TreeRooting
import SSSP.Primitives.AdjacencyConstruction
import SSSP.Primitives.BinarySearch
import SSSP.Primitives.BucketConstruction
import SSSP.Primitives.DirectedAdjacency
import SSSP.Primitives.EdgeSearchNetwork
import SSSP.Primitives.ParentOrder

/-!
Public entry point for the SSSP formalization and its implementation modules.

`SSSP.theorem_main` and `SSSP.paper_main` assemble correctness and expected
recorded work in the project trace model. The declaration dependency audit
inspects the elaborated type and value closures of these entry points.
-/
