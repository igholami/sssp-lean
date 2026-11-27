import SSSP.Local.SmallMSTRecords
import SSSP.Local.RecordedForestHeightOrder

/-! Selected-edge records retain exact MST threshold connectivity. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
namespace SmallMSTRecords
variable {G : PosGraph} (data : SmallMSTRecords G)

 theorem isMST : data.selection.tree.IsMST := by
  rw [data.selection.tree_eq]
  exact buildMST_isMST G.toMultigraph G.connected G.n_pos

 theorem connectivity (W : ℝ) (hW : 0≤W) (x y : Fin G.n) :
    Relation.ReflTransGen (symmetricThresholdRecordEdge data.records W) x y ↔ b_T data.selection.tree x y≤W := by
  constructor
  · intro hconn
    induction hconn with
    | refl=>simpa only [b_T_self] using hW
    | @tail v w hpath hedge ih=>
      obtain ⟨e,he,hstep,hweight⟩ := (data.edge W v w).mp hedge
      exact (b_T_triangle data.selection.tree x v w).trans
        (max_le ih ((mst_bottleneck_le_edge data.isMST hstep).trans hweight))
  · intro hbound
    have hpath := treeWalk_thresholdConnected data.selection.tree W (treePath data.selection.tree x y)
      (treePath_usesOnly data.selection.tree x y) hbound
    exact Relation.ReflTransGen.mono (fun u v h=>(data.edge W u v).mpr h) x y hpath

 theorem raw_threshold (raw : RecordedJoinForest G.n) (hrecords : raw.records=data.records)
    (W : ℝ) (hW : 0≤W) (x y : Fin G.n) :
    forestBottleneckValue raw.forest raw.merges.height
      (enumeratedKruskalLeaf (sortLocalJoinRecords raw.records).val) x y≤(W:WithTop ℝ) ↔
      StateDirSCC (singleCopyStateGraph G) (fun e=>(singleCopyStateGraph G).len e≤W) x y := by
  have hn : ∀r∈raw.records,0≤r.2.2 := by
    rw [hrecords]
    exact fun r hr=>le_of_lt (data.positive r hr)
  rw [raw.threshold hn x y W hW]
  have hconn : Relation.ReflTransGen (symmetricThresholdRecordEdge raw.records W) x y ↔
      b_T data.selection.tree x y≤W := by
    rw [hrecords]
    exact data.connectivity W hW x y
  exact hconn.trans (singleCopy_scc_iff_b_T G data.selection.tree data.isMST hW (fun h h'=>h.trans h') x y).symm
end SmallMSTRecords
end SSSP.Local
