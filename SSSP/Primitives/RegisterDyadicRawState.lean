import SSSP.Primitives.RegisterDyadicAllocation
import SSSP.Primitives.SFMStorageViews

/-! Group the actual initialized scalar columns into the SFM's fixed register
frame. Only proof permissions change inventory indices; no cell is copied or
released, and descriptor contents still have an empty initialized prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
-- Omit optional editor premise indexing for the large fixed storage frame;
-- elaboration and kernel checking remain unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "rawState"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "memorySpans_disjoint"
namespace SSSP.Primitives
namespace RegisterDyadicAllocation

abbrev inventory {capacity slots k nodes padded words : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)}
    (allocation : RegisterDyadicAllocation slots k nodes padded words before live) :=
  allocation.flags.table.span::allocation.finish.inventory

def freshSpans {capacity slots k nodes padded words : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)}
    (a : RegisterDyadicAllocation slots k nodes padded words before live) := [
  a.flags.table.span,a.finish.raw.table.span,a.begin.raw.table.span,a.contents.raw.table.span,
  a.minimum.indices.table.span,a.minimum.negative.table.span,a.minimum.positive.table.span,a.minimum.flags.table.span,
  a.high.raw.table.span,a.nodeOwner.raw.table.span,
  a.nodeMinimum.indices.table.span,a.nodeMinimum.negative.table.span,a.nodeMinimum.positive.table.span,a.nodeMinimum.flags.table.span,
  a.nodeOf.raw.table.span,a.routing.right.raw.table.span,a.routing.left.raw.table.span,
  a.routing.upper.raw.table.span,a.routing.lower.raw.table.span]

theorem inventory_eq {capacity slots k nodes padded words : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)}
    (a : RegisterDyadicAllocation slots k nodes padded words before live) :
    a.inventory=a.freshSpans++live := rfl

def memorySpans {capacity slots k nodes padded words : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)}
    (a : RegisterDyadicAllocation slots k nodes padded words before live)
    (keys : RegisterKeyColumns capacity slots k live) := [
  a.routing.lower.raw.table.span,a.routing.upper.raw.table.span,a.routing.left.raw.table.span,a.routing.right.raw.table.span,
  keys.finite.span,keys.positive.span,keys.negative.span,keys.index.span,a.nodeOf.raw.table.span,
  a.nodeMinimum.flags.table.span,a.nodeMinimum.positive.table.span,a.nodeMinimum.negative.table.span,a.nodeMinimum.indices.table.span,
  a.nodeOwner.raw.table.span,a.high.raw.table.span,
  a.minimum.flags.table.span,a.minimum.positive.table.span,a.minimum.negative.table.span,a.minimum.indices.table.span,
  a.contents.raw.table.span,a.begin.raw.table.span,a.finish.raw.table.span,a.flags.table.span]

theorem memorySpans_disjoint {capacity slots k nodes padded words : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)}
    (a : RegisterDyadicAllocation slots k nodes padded words before live)
    (keys : RegisterKeyColumns capacity slots k live) :
    (a.memorySpans keys).Pairwise ScalarSpan.Disjoint := by
  classical
  have ambient : (a.freshSpans++live).Pairwise ScalarSpan.Disjoint := by
    rw [←a.inventory_eq]
    exact a.flags.owned.2
  have hd := List.pairwise_append.mp ambient
  let keySpans := [keys.finite.span,keys.positive.span,keys.negative.span,keys.index.span]
  have together : (a.freshSpans++keySpans).Pairwise ScalarSpan.Disjoint := by
    apply List.pairwise_append.mpr
    refine ⟨hd.1,keys.disjoint,?_⟩
    intro span member key keyMember
    apply hd.2.2 span member key
    simp only [keySpans,List.mem_cons,List.not_mem_nil,or_false] at keyMember
    rcases keyMember with rfl|rfl|rfl|rfl
    · exact keys.finite_owned.1
    · exact keys.positive_owned.1
    · exact keys.negative_owned.1
    · exact keys.index_owned.1
  have reordered : (a.freshSpans++keySpans).Perm (a.memorySpans keys) := by
    apply List.perm_iff_count.mpr
    intro span
    simp only [freshSpans,keySpans,memorySpans,List.count_append,List.count_cons,List.count_nil]
    omega
  exact together.perm reordered (fun h=>h.elim Or.inr Or.inl)

/-- The raw frame has allocated scalar storage but no valid descriptor yet.
The subsequent initialization pass populates routing, minima, and owners. -/
@[inline] def rawState {capacity slots k nodes padded words : ℕ} {before : ScalarArena capacity}
    {live : List (ScalarSpan capacity)}
    (a : RegisterDyadicAllocation slots k nodes padded words before live)
    (inputKeys : RegisterKeyColumns capacity slots k live)
    (paddedPositive : 0<padded) (covered : slots≤padded) (paddedLinear : padded≤2*slots)
    (nodesPositive : 0<nodes) (nodesLinear : nodes≤4*slots) :
    RegisterDyadicState capacity slots k a.inventory := by
  have disjoint : a.inventory.Pairwise ScalarSpan.Disjoint := a.flags.owned.2
  let routing : DyadicRoutingColumns capacity nodes padded a.inventory := a.routing.columns.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member)))))))))))))))) disjoint
  let keys : RegisterKeyColumns capacity slots k a.inventory := inputKeys.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member)))))))))))))))))))) disjoint
  let nodeOf : SFMHandleColumn capacity slots nodes a.inventory := a.nodeOf.column.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member))))))))))))))) disjoint
  let nodeMinimum : RegisterKeyColumns capacity nodes k a.inventory := a.nodeMinimum.columns.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member))))))))))) disjoint
  let nodeOwner : SFMHandleColumn capacity nodes slots a.inventory := a.nodeOwner.column.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member)))))))))) disjoint
  let high : SFMHandleColumn capacity slots (slots+1) a.inventory := a.high.column.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member))))))))) disjoint
  let minimum : RegisterKeyColumns capacity slots k a.inventory := a.minimum.columns.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member))))) disjoint
  let contents : SFMNodePrefixColumn capacity words nodes a.inventory := a.contents.column.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member)))) disjoint
  let begin : SFMHandleColumn capacity slots (words+1) a.inventory := a.begin.column.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (member))) disjoint
  let finish : SFMHandleColumn capacity slots (words+1) a.inventory := a.finish.column.inInventory (by
      intro span member
      exact List.mem_cons_of_mem _ (member)) disjoint
  let arena : RegisterDescriptorArena capacity slots nodes words a.inventory := {
    contents := contents
    begin := begin
    finish := finish
    interval := by
      intro i hi
      change a.begin.raw.table.cells[i]'_≤a.finish.raw.table.cells[i]'_ ∧
        a.finish.raw.table.cells[i]'_≤a.contents.raw.table.written
      rw [a.beginZero ⟨i,hi⟩,a.finishZero ⟨i,hi⟩,a.contents.empty]
      exact ⟨le_rfl,le_rfl⟩ }
  exact {
    layout := { padded := padded
                padded_positive := paddedPositive
                covered := covered
                padded_linear := paddedLinear
                nodes := nodes
                nodes_positive := nodesPositive
                nodes_linear := nodesLinear
                routing := routing }
    keys := keys
    nodeOf := nodeOf
    nodeMinimum := nodeMinimum
    nodeOwner := nodeOwner
    descriptorHigh := high
    descriptorMinimum := minimum
    arenaCapacity := words
    arena := arena
    cutFlag := a.flags.table
    cutFlag_owned := a.flags.owned
    memory_disjoint := a.memorySpans_disjoint inputKeys }

end RegisterDyadicAllocation
end SSSP.Primitives
