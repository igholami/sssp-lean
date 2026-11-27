import SSSP.Local.RuntimeAlignedJoinClasses

/-! Execute the aligned significant-edge scan and bounded per-name searches.
The alignment flag, retained name and selected edge IDs are all read from the
computed caches; every retained event contains its original weighted endpoints. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
  {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
  {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
  (p : RuntimeNamedSupportPrelude G T data computed) (prelude : StoredLocalTypeIData p)
  {k : ℕ} (endpoint : Fin computed.prepared.packing.arrays.inverse.size → Fin k)

 theorem alignedRuntimeBlock_named (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i) : p.blockNames B≠none := by
  have hactive := (prelude.cutoffs.2 B).active
  rw [hclass] at hactive
  have hboth : (decide (2≤(computed.trees B).block.graph.n)&&prelude.cutoffs.1.val B)=true := hactive.symm
  obtain ⟨key,hkey⟩ := (prelude.cutoffs.1.property B).mp (Bool.and_eq_true_iff.mp hboth).2
  have hn := p.alignment.named key B true hkey
  intro hnone
  rw [hnone] at hn
  cases hn

noncomputable def classifyRuntimeAlignedJoinList (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key)) :
    List (RuntimeMiddleJoinSource p prelude B) → Comp (List (ClassifiedJoinRecord p.grid.grid k))
  | [] => Comp.pure []
  | source::rest =>
    Comp.bind (classifyRuntimeAlignedJoin p prelude endpoint hmst hlarge B i hclass record name key hname source) fun head =>
    Comp.bind (classifyRuntimeAlignedJoinList hmst hlarge B i hclass record name key hname rest) fun tail =>
      Comp.emit .arrayWrite (head::tail)

 theorem classifyRuntimeAlignedJoinList_cost (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (sources : List (RuntimeMiddleJoinSource p prelude B)) :
    (classifyRuntimeAlignedJoinList p prelude endpoint hmst hlarge B i hclass record name key hname sources).cost ≤
      (38+32*(Nat.clog 2 (26*L G.n+2)+1))*sources.length := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    have hc := classifyRuntimeAlignedJoin_cost p prelude endpoint hmst hlarge B i hclass record name key hname source
    simp only [classifyRuntimeAlignedJoinList,Comp.bind_cost',Comp.emit_cost,List.length_cons]
    nlinarith

@[simp] theorem classifyRuntimeAlignedJoinList_length (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (sources : List (RuntimeMiddleJoinSource p prelude B)) :
    (classifyRuntimeAlignedJoinList p prelude endpoint hmst hlarge B i hclass record name key hname sources).val.length =
      sources.length := by
  induction sources with
  | nil => rfl
  | cons source rest ih => simp only [classifyRuntimeAlignedJoinList,Comp.bind_val',Comp.emit_val,List.length_cons,ih]

 theorem classifyRuntimeAlignedJoinList_originals (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (i : Fin p.grid.grid.len)
    (hclass : (prelude.cutoffs.2 B).classID=some i)
    (record : ArgminOriginRecord computed.prepared.packing.arrays.inverse.size (reducedGraph G T).m)
    (name : Fin p.index.size) (key : ℝ) (hname : p.blockNames B=some (record,name,key))
    (sources : List (RuntimeMiddleJoinSource p prelude B)) :
    ((classifyRuntimeAlignedJoinList p prelude endpoint hmst hlarge B i hclass record name key hname sources).val.map
      ClassifiedJoinRecord.original) = sources.map (fun source => (endpoint source.source,endpoint source.target,source.weight)) := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [classifyRuntimeAlignedJoinList,Comp.bind_val',Comp.emit_val,List.map_cons,
      classifyRuntimeAlignedJoin_original,ih]

noncomputable def buildRuntimeAlignedBlockEvents (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) : Comp (List (ClassifiedJoinRecord p.grid.grid k)) := by
  let classRead := Comp.emit .arrayRead ((prelude.cutoffs.2 B).classID)
  let branch := Comp.emit .branch classRead.val
  let run : Comp (List (ClassifiedJoinRecord p.grid.grid k)) := match hc : branch.val with
    | none => Comp.pure []
    | some i => by
      have hclass : (prelude.cutoffs.2 B).classID=some i := hc
      let nameRead := Comp.emit .arrayRead (p.blockNames B)
      let nameBranch := Comp.emit .branch nameRead.val
      let named : Comp (List (ClassifiedJoinRecord p.grid.grid k)) := match hn : nameBranch.val with
        | none => False.elim ((alignedRuntimeBlock_named p prelude B i hclass) hn)
        | some (record,name,key) => by
          have hname : p.blockNames B=some (record,name,key) := hn
          exact Comp.bind (readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h => h))
            (classifyRuntimeAlignedJoinList p prelude endpoint hmst hlarge B i hclass record name key hname)
      exact ⟨named.val,nameRead.trace++nameBranch.trace++named.trace⟩
  exact ⟨run.val,classRead.trace++branch.trace++run.trace⟩

 theorem buildRuntimeAlignedBlockEvents_length (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) :
    (buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge B).val.length ≤
      (computed.trees B).selected.length := by
  unfold buildRuntimeAlignedBlockEvents
  simp only [Comp.emit_val]
  split
  · exact Nat.zero_le _
  · rename_i i hc
    split
    · rename_i hn
      exact False.elim ((alignedRuntimeBlock_named p prelude B i hc) hn)
    · rename_i record name key hn
      simp only [Comp.bind_val']
      change (classifyRuntimeAlignedJoinList p prelude endpoint hmst hlarge B i hc record name key hn
        (readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h => h)).val).val.length ≤ _
      rw [classifyRuntimeAlignedJoinList_length]
      exact readRuntimeMiddleJoinSources_length p prelude B _ _

 theorem buildRuntimeAlignedBlockEvents_cost (hmst : T.IsMST) (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) :
    (buildRuntimeAlignedBlockEvents p prelude endpoint hmst hlarge B).cost ≤
      4+(53+32*(Nat.clog 2 (26*L G.n+2)+1))*(computed.trees B).selected.length := by
  unfold buildRuntimeAlignedBlockEvents
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split
  · change 1+1+0 ≤ _
    omega
  · rename_i i hc
    split
    · rename_i hn
      exact False.elim ((alignedRuntimeBlock_named p prelude B i hc) hn)
    · rename_i record name key hn
      let sources := readRuntimeMiddleJoinSources p prelude B (computed.trees B).selected (fun _ h => h)
      have hs := readRuntimeMiddleJoinSources_cost p prelude B (computed.trees B).selected (fun _ h => h)
      have hl := readRuntimeMiddleJoinSources_length p prelude B (computed.trees B).selected (fun _ h => h)
      have hf := classifyRuntimeAlignedJoinList_cost p prelude endpoint hmst hlarge B i hc record name key hn sources.val
      change sources.cost ≤ _ at hs
      change sources.val.length ≤ _ at hl
      have hm := Nat.mul_le_mul_left (38+32*(Nat.clog 2 (26*L G.n+2)+1)) hl
      simp only [Comp.bind_trace',List.length_append,List.length_cons,List.length_nil]
      dsimp only [sources] at hs hl hf hm
      simp only [Comp.cost] at hs hf
      nlinarith

end SSSP.Local
