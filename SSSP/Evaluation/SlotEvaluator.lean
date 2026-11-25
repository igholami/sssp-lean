import SSSP.Evaluation.SlotCost
import SSSP.Evaluation.SlotCorrectness

/-!
Compatibility entry point for the slot evaluator.

The implementation and proofs are split across SlotDefs, SlotInvariants,
SlotPotential, ScanZipper, VisitSlots, VisitNode, SlotCost, and SlotCorrectness.
This module reexports that development without redeclaring its constants.
-/
