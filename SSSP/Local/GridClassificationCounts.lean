import SSSP.Local.GridClassification
import SSSP.Local.WindowClassifiedEvents
import SSSP.Model.AlgorithmOperationCounts

/-! Separate real-addition and real-comparison bounds for the implemented grid
search. Every tested grid entry is read, doubled once and compared once. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

/-- Counting each arithmetic tag by the complete executed trace also includes
all newly counted setup and control operations in the public upper bound. -/
theorem classifyStoredGrid_arithmeticBound (grid : DoublingGrid) (lo hi : ℕ) (x : ℝ) :
    Comp.ArithmeticBound (classifyStoredGrid grid lo hi x)
      (32*(Nat.clog 2 (hi-lo+2)+1)+16) (32*(Nat.clog 2 (hi-lo+2)+1)+16) :=
  Comp.arithmeticBound_of_cost (classifyStoredGrid_cost grid lo hi x)

theorem classifyWindowedJoinRecord_arithmeticBound {n : ℕ} (grid : DoublingGrid)
    (input : WindowedJoinRecord grid n) :
    Comp.ArithmeticBound (classifyWindowedJoinRecord grid input)
      (27+32*(Nat.clog 2 (input.hi-input.lo+2)+1))
      (27+32*(Nat.clog 2 (input.hi-input.lo+2)+1)) :=
  Comp.arithmeticBound_of_cost (classifyWindowedJoinRecord_cost grid input)

end SSSP.Local
