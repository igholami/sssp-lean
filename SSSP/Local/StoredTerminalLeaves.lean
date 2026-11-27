import SSSP.Primitives.TerminalForestPruningConstruction
import SSSP.Primitives.PackedVertexReads

/-! Materialize final terminal IDs through the actual packed-index lookup.
Both the old leaf ID and the packed identifier are read; callers may then use
one array read for a terminal ID without hiding the composed lookup. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical
variable {rawK states : ℕ} {F : RootedForest rawK} {terminal : Fin states→Fin rawK}
    {height : Fin rawK→ℝ} (data : TerminalPrunedForest F terminal height)

noncomputable def readStoredTerminalLeaf (v : Fin states) :
    Comp {id : Fin data.size //id=data.terminalLeaf v} := by
  let leaf := Comp.emit .arrayRead (terminal v)
  have hm : leaf.val∈data.packing.vertices := by
    change terminal v∈data.packing.vertices
    rw [data.packing.vertices_eq]
    exact List.mem_filter.mpr ⟨List.mem_finRange _,data.packing.terminal_retained v⟩
  let packed := readPackedVertex data.packing.packed leaf.val hm
  let stored := Comp.emit .arrayWrite packed.val.val
  exact {
    val:=⟨stored.val,by
      change packed.val.val=data.packing.packed.identifier leaf.val hm
      exact packed.val.property⟩
    trace:=leaf.trace++packed.trace++stored.trace }

@[simp] theorem readStoredTerminalLeaf_cost (v : Fin states) :
    (readStoredTerminalLeaf data v).cost=5 := by
  unfold readStoredTerminalLeaf
  simp only [Comp.cost,List.length_append]
  change (Comp.emit .arrayRead _).cost+(readPackedVertex _ _ _).cost+(Comp.emit .arrayWrite _).cost=5
  rw [Comp.emit_cost,readPackedVertex_cost,Comp.emit_cost]

noncomputable def buildStoredTerminalLeaves :
    Comp {leaves : Fin states→Fin data.size //∀v,leaves v=data.terminalLeaf v} :=
  let table := buildDependentTable (readStoredTerminalLeaf data)
  {val:=⟨fun v =>(table.val v).val,by
      intro v
      exact (table.val v).property⟩,
    trace:=table.trace}

@[simp] theorem buildStoredTerminalLeaves_cost : (buildStoredTerminalLeaves data).cost=7*states := by
  change (buildDependentTable _).cost=_
  rw [buildDependentTable_cost]
  simp only [readStoredTerminalLeaf_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega

end SSSP.Primitives.TerminalForestPruning
