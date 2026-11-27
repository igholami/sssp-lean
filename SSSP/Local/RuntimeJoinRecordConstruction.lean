import SSSP.Local.RuntimeSelectedTreeRecords
import SSSP.Local.RuntimeJoinConnectivity
import SSSP.Local.RuntimeThresholdBundle

/-! Join records consume the same retained runtime MST selections and computed
threshold array, with exact threshold SCC semantics. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

 def RuntimeTreeRecordJoin (trees : List (StateTreeRecord (localRadialParams G T D))) (W : ℝ) :
    JoinVertex G T D → JoinVertex G T D → Prop
  | .inl x,.inl y => treeRecordThresholdStep (localRadialParams G T D) trees W x y
  | _,_ => False

 theorem storedTreeJoin_threshold {k : ℕ} (joinIndex : JoinVertex G T D ≃ Fin k)
    (trees : List (StateTreeRecord (localRadialParams G T D))) (W : ℝ) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D joinIndex (buildTreeJoinRecords G T D joinIndex trees).val (fun w=>w≤W) a b ↔
      RuntimeTreeRecordJoin G T D trees W a b := by
  constructor
  · rintro ⟨w,(hm|hm),hw⟩
    · obtain ⟨x,y,he,ha,hb⟩ := (treeJoinRecord_mem G T D joinIndex trees _ _ _).mp hm
      have ha := joinIndex.injective ha
      have hb := joinIndex.injective hb
      subst a; subst b
      exact ⟨w,Or.inl he,hw⟩
    · obtain ⟨x,y,he,hb,ha⟩ := (treeJoinRecord_mem G T D joinIndex trees _ _ _).mp hm
      have ha := joinIndex.injective ha
      have hb := joinIndex.injective hb
      subst a; subst b
      exact ⟨w,Or.inr he,hw⟩
  · intro h
    cases a with
    | inl x =>
      cases b with
      | inr p => exact False.elim h
      | inl y =>
        obtain ⟨w,(he|he),hw⟩ := h
        · exact ⟨w,Or.inl ((treeJoinRecord_mem G T D joinIndex trees _ _ _).mpr ⟨x,y,he,rfl,rfl⟩),hw⟩
        · exact ⟨w,Or.inr ((treeJoinRecord_mem G T D joinIndex trees _ _ _).mpr ⟨y,x,he,rfl,rfl⟩),hw⟩
    | inr p => cases b <;> exact False.elim h

variable {n : ℕ} (index : StateVertex (localRadialParams G T D) ≃ Fin n)
  (partition : RuntimeBlockPartition (localRadialParams G T D) index)
  (arcs : List (RadialArcRecord (localRadialParams G T D)))
  (ha : ∀x y kind,(x,y,kind)∈arcs ↔ (localRadialParams G T D).HasArc x y kind)

noncomputable def buildRuntimeJoinRecords {k : ℕ} (joinIndex : JoinVertex G T D ≃ Fin k)
    (bundle : Comp ((∀B,RuntimeSelectedTreeBlock (localRadialParams G T D) index partition arcs B) ×
      LocalPropagationTables (localRadialParams G T D)))
    (states : List (StateVertex (localRadialParams G T D))) (cuts : List (Fin (reducedGraph G T).m)) :
    Comp (List (LocalJoinRecord k)) :=
  let trees := buildRuntimeSelectedTreeRecords (localRadialParams G T D) index partition arcs bundle.val.1
    (List.finRange partition.size)
  let records := buildLocalJoinRecords G T D joinIndex bundle.val.2.threshold trees.val states cuts
  ⟨records.val,bundle.trace++trees.trace++records.trace⟩

 theorem buildRuntimeJoinRecords_exact {k : ℕ} (joinIndex : JoinVertex G T D ≃ Fin k)
    (bundle : Comp ((∀B,RuntimeSelectedTreeBlock (localRadialParams G T D) index partition arcs B) ×
      LocalPropagationTables (localRadialParams G T D)))
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀z,z∈states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀e,e∈cuts ↔ e∈D.cutEdges)
    (W : ℝ) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D joinIndex (buildRuntimeJoinRecords G T D index partition arcs joinIndex bundle states cuts).val
      (fun w=>w≤W) a b ↔ RuntimeJoinEdge G T D index partition arcs (fun B=>(bundle.val.1 B).block) W a b := by
  change StoredJoinEdge G T D joinIndex (buildLocalJoinRecords G T D joinIndex bundle.val.2.threshold
    (buildRuntimeSelectedTreeRecords (localRadialParams G T D) index partition arcs bundle.val.1 _).val states cuts).val _ a b ↔ _
  rw [buildLocalJoinRecords_val,storedJoinEdge_append,storedJoinEdge_append,storedTreeJoin_threshold,
    thetaStoredJoinEdge_iff G T D joinIndex _ (congrFun bundle.val.2.threshold_eq) states hs,
    corridorStoredJoinEdge_iff G T D joinIndex cuts hc]
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      simp only [RuntimeTreeRecordJoin,ThetaJoinEdge,CorridorJoinEdge,or_false,RuntimeJoinEdge]
      exact runtimeSelectedRecords_threshold (localRadialParams G T D) index partition arcs bundle.val.1
        (List.finRange partition.size) (fun B=>List.mem_finRange B) W x y
    | inr p => simp [RuntimeTreeRecordJoin,ThetaJoinEdge,CorridorJoinEdge,RuntimeJoinEdge,JoinEdge]
  | inr p => cases b <;> simp [RuntimeTreeRecordJoin,ThetaJoinEdge,CorridorJoinEdge,RuntimeJoinEdge,JoinEdge]

end SSSP.Local
