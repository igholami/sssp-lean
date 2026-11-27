import SSSP.Local.HierarchyLinkProjection
import SSSP.Evaluation.Normalization
import SSSP.Primitives.EulerTourConstruction

/-! Read each physical link once, project it to its unique sibling group,
and retain both the original link array and the actual projected records. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable {m states k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
 (height : Fin k→ℝ) (leaf : Fin states→Fin k)
 (src dst : Fin m→Fin states) (weight : Fin m→ℝ)

noncomputable def scanHierarchyLinkRecords : List (Fin m)→Comp (List (HierarchyRankRecord m k))
 | [] =>Comp.pure []
 | e::es =>Comp.bind (projectHierarchyLink F queries height leaf src dst weight e) fun row =>
   Comp.bind (Comp.emit .branch row) fun row =>
   Comp.bind (scanHierarchyLinkRecords es) fun tail =>match row with
   | none =>Comp.pure tail
   | some row =>Comp.emit .arrayWrite (row::tail)

theorem scanHierarchyLinkRecords_val (es : List (Fin m)) :
 (scanHierarchyLinkRecords F queries height leaf src dst weight es).val=
 es.filterMap (hierarchyLinkProjectionSpec F height leaf src dst weight) := by
 induction es with
 | nil =>rfl
 | cons e es ih =>
   simp only [scanHierarchyLinkRecords,Comp.bind_val',Comp.emit_val,projectHierarchyLink_val,ih,List.filterMap_cons]
   cases hierarchyLinkProjectionSpec F height leaf src dst weight e <;> rfl

theorem scanHierarchyLinkRecords_cost (es : List (Fin m)) :
 (scanHierarchyLinkRecords F queries height leaf src dst weight es).cost≤(50*treeQueryOverhead+35)*es.length := by
 induction es with
 | nil =>rfl
 | cons e es ih =>
   have hp := projectHierarchyLink_cost F queries height leaf src dst weight e
   simp only [scanHierarchyLinkRecords,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
   cases (projectHierarchyLink F queries height leaf src dst weight e).val <;>
     simp [Comp.pure_cost,Comp.emit_cost,List.length_cons,Nat.mul_add] <;> omega

structure HierarchyLinkData {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D) where
 links : Array (PhysLink D)
 links_eq : links.toList=H.links
 records : Array (HierarchyRankRecord links.size H.K)
 records_eq : records.toList=(List.finRange links.size).filterMap
  (hierarchyLinkProjectionSpec H.toForest H.height H.leaf
   (fun i =>links[i.val].x) (fun i =>links[i.val].y) (fun i =>links[i.val].weight))

noncomputable def buildHierarchyLinkData {phys : Multigraph} {D : StateGraph phys}
 (H : OrderedHierarchy D) : Comp (HierarchyLinkData H) := by
 let links := copyWordListToArray H.links #[]
 have hlinks : links.val.toList=H.links := by simpa only [List.nil_append] using copyWordListToArray_val H.links #[]
 let queries := buildTreeQueries H.toForest
 let stream := scanHierarchyLinkRecords H.toForest queries.val H.height H.leaf
   (fun i : Fin links.val.size =>links.val[i.val].x) (fun i =>links.val[i.val].y) (fun i =>links.val[i.val].weight)
   (List.finRange links.val.size)
 let records := copyWordListToArray stream.val #[]
 have hr : records.val.toList=(List.finRange links.val.size).filterMap
  (hierarchyLinkProjectionSpec H.toForest H.height H.leaf
   (fun i =>links.val[i.val].x) (fun i =>links.val[i.val].y) (fun i =>links.val[i.val].weight)) := by
   have hc : records.val.toList=stream.val := by
     simpa only [List.nil_append] using copyWordListToArray_val stream.val #[]
   exact hc.trans (scanHierarchyLinkRecords_val _ _ _ _ _ _ _ _)
 exact {val:=⟨links.val,hlinks,records.val,hr⟩,trace:=links.trace++queries.trace++stream.trace++records.trace}

theorem buildHierarchyLinkData_cost {phys : Multigraph} {D : StateGraph phys} (H : OrderedHierarchy D) :
 (buildHierarchyLinkData H).cost≤1100*treeQueryOverhead*(H.K+1)+(50*treeQueryOverhead+39)*H.links.length := by
 let links := copyWordListToArray H.links #[]
 let queries := buildTreeQueries H.toForest
 let stream := scanHierarchyLinkRecords H.toForest queries.val H.height H.leaf
   (fun i : Fin links.val.size =>links.val[i.val].x) (fun i =>links.val[i.val].y) (fun i =>links.val[i.val].weight)
   (List.finRange links.val.size)
 let records := copyWordListToArray stream.val #[]
 have hl := copyWordListToArray_cost H.links (#[] : Array (PhysLink D))
 have hq := buildTreeQueries_cost_le H.toForest
 have hs := scanHierarchyLinkRecords_cost H.toForest queries.val H.height H.leaf
   (fun i : Fin links.val.size =>links.val[i.val].x) (fun i =>links.val[i.val].y) (fun i =>links.val[i.val].weight)
   (List.finRange links.val.size)
 have hsize : links.val.size=H.links.length := by
   have hh := copyWordListToArray_val H.links (#[] : Array (PhysLink D))
   have he := congrArg List.length hh
   simpa only [Array.length_toList,List.length_append,List.length_nil,Nat.zero_add] using he
 have hlength : stream.val.length≤links.val.size := by
   rw [scanHierarchyLinkRecords_val]
   exact (List.length_filterMap_le _ _).trans_eq (List.length_finRange (n:=links.val.size))
 have hr := copyWordListToArray_cost stream.val (#[] : Array (HierarchyRankRecord links.val.size H.K))
 change links.cost=2*H.links.length at hl
 change records.cost=2*stream.val.length at hr
 change queries.cost≤_ at hq
 change stream.cost≤_ at hs
 simp only [List.length_finRange] at hs
 have hc : (buildHierarchyLinkData H).cost=links.cost+queries.cost+stream.cost+records.cost := by
   simp only [buildHierarchyLinkData,Comp.cost,List.length_append]
   rfl
 rw [hc]
 conv at hs =>rhs;rw [hsize]
 conv at hlength =>rhs;rw [hsize]
 have hpad : (50*treeQueryOverhead+35)*H.links.length+4*H.links.length=(50*treeQueryOverhead+39)*H.links.length := by ring
 omega
end SSSP.Local
