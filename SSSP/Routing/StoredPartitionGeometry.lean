import SSSP.Routing.PartitionParentSpecification
import SSSP.Primitives.StoredBlockRouting
import SSSP.Primitives.WordMultiply
import SSSP.Primitives.StoredForestRows

/-! Parent/depth rows for the routing partition forest. General division and
remainder occur only in the specification; execution reads the retained block
routing columns and uses additions/subtractions. The small scalar blocks are
inlined. The caller materializes each returned parent tag, parent ID and depth
in its three scalar columns. -/
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives


noncomputable def readStoredPartitionGeometry (v L : ℕ) (hv : 0<v) (hL : 0<L)
    (partId parId : Fin L → Fin v → Fin v)
    (routing : StoredBlockRouting ((L+1)*v) v)
    (node : Fin ((L+1)*v)) : Comp (Option (Fin ((L+1)*v))×ℕ) :=by
  let position:=Comp.emitN .arrayRead 3
    (routing.positions[node.val]'(by rw [routing.size_eq];exact node.isLt))
  have hp : position.val=(node.val/v,node.val%v,(node.val/v)*v) :=routing.entry_eq _ _
  let depth:=position.val.1
  let offset:=position.val.2.1
  let start:=position.val.2.2
  have hoff : offset<v :=by rw [show offset=node.val%v from congrArg (fun p=>p.2.1) hp];exact Nat.mod_lt _ hv
  have hdepth : depth≤L :=by
    have hd : node.val/v<L+1 :=(Nat.div_lt_iff_lt_mul hv).mpr node.isLt
    dsimp only [depth]
    rw [congrArg Prod.fst hp]
    omega
  have hstart : start≤L*v :=by
    change position.val.2.2≤L*v
    rw [congrArg (fun p=>p.2.2) hp]
    have hd : node.val/v≤L :=by
      change position.val.1≤L at hdepth
      simpa only [hp] using hdepth
    exact Nat.mul_le_mul_right v hd
  let zero:=Comp.emit .wordCmp (decide (depth=0))
  let dispatchZero:=Comp.emit .branch zero.val
  let result : Comp (Option (Fin ((L+1)*v))×ℕ) := if hz : dispatchZero.val=true then
    Comp.pure (none,depth)
  else
    let inside:=Comp.emit .wordCmp (decide (depth<L))
    let dispatchInside:=Comp.emit .branch inside.val
    let selected : Comp (Fin v):=if hi : dispatchInside.val=true then
      let row : Fin L:=⟨depth,of_decide_eq_true hi⟩
      Comp.bind (Comp.emit .arrayRead (parId row)) fun ids =>
        Comp.emit .arrayRead (ids ⟨offset,hoff⟩)
    else
      (Comp.emit .wordSub (L-1)).bindCertified fun last hlast =>
      Comp.bind (Comp.emit .arrayRead (partId ⟨last,by rw [hlast];change L-1<L;omega⟩)) fun ids =>
        Comp.emit .arrayRead (ids ⟨offset,hoff⟩)
    let previous:=Comp.emit .wordSub (start-v)
    let parent:=Comp.emit .wordAdd (previous.val+selected.val.val)
    have parentBound : parent.val<(L+1)*v :=by
      have selectedBound:=selected.val.isLt
      change start-v+selected.val.val<(L+1)*v
      simp only [Nat.add_mul,Nat.one_mul]
      omega
    ⟨(some ⟨parent.val,parentBound⟩,depth),inside.trace++dispatchInside.trace++selected.trace++previous.trace++parent.trace⟩
  exact ⟨result.val,position.trace++zero.trace++dispatchZero.trace++result.trace⟩

@[simp] theorem readStoredPartitionGeometry_val (v L : ℕ) (hv : 0<v) (hL : 0<L)
    (partId parId : Fin L → Fin v → Fin v)
    (routing : StoredBlockRouting ((L+1)*v) v) (node : Fin ((L+1)*v)) :
    (((readStoredPartitionGeometry v L hv hL partId parId routing node).val.1.map Fin.val),
      (readStoredPartitionGeometry v L hv hL partId parId routing node).val.2)=
      (partitionParentWord v L hv hL partId parId node.val,node.val/v) :=by
  have route:=routing.entry_eq node.val (by rw [routing.size_eq];exact node.isLt)
  have hdepth : node.val/v<L+1 :=(Nat.div_lt_iff_lt_mul hv).mpr node.isLt
  unfold readStoredPartitionGeometry partitionParentWord
  simp only [Comp.emitN_val,Comp.emit_val,Comp.bind_val',Comp.bindCertified]
  simp only [route,decide_eq_true_eq]
  split_ifs with zero inside
  · rfl
  · dsimp only [Comp.bind,Comp.emit,Comp.pure,Option.map]
    congr 1
    congr 1
    rw [Nat.sub_mul]
    simp only [Nat.one_mul]
  · have layer : node.val/v=L :=by omega
    dsimp only [Comp.bind,Comp.emit,Comp.pure,Option.map]
    simp only [layer]
    congr 1
    congr 1
    rw [Nat.sub_mul]
    simp only [Nat.one_mul]

theorem readStoredPartitionGeometry_cost (v L : ℕ) (hv : 0<v) (hL : 0<L)
    (partId parId : Fin L → Fin v → Fin v)
    (routing : StoredBlockRouting ((L+1)*v) v) (node : Fin ((L+1)*v)) :
    (readStoredPartitionGeometry v L hv hL partId parId routing node).cost≤12 :=by
  unfold readStoredPartitionGeometry
  dsimp only [Comp.emitN,Comp.emit,Comp.bind,Comp.bindCertified,Comp.pure,Comp.cost]
  split_ifs <;> simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate] <;> omega

/-- Operational dimensions are computed once and their returned value is the
bound consumed by the block-routing constructor. The cast changes only the
erased specification index. -/
noncomputable def buildStoredPartitionRouting (v L : ℕ) (hv : 0<v) :
    Comp (StoredBlockRouting ((L+1)*v) v) :=by
  let layers:=Comp.emit .wordAdd (L+1)
  let size:=wordMultiply layers.val v
  let run:=buildStoredBlockRouting size.val v (by omega)
  have sizeEq : size.val=(L+1)*v :=by rw [wordMultiply_val];rfl
  exact ⟨sizeEq ▸ run.val,layers.trace++size.trace++run.trace⟩

theorem buildStoredPartitionRouting_cost (v L : ℕ) (hv : 0<v) :
    (buildStoredPartitionRouting v L hv).cost≤
      12*((L+1)*v)+18*Nat.clog 2 (v+1)+14 :=by
  have hm:=wordMultiply_cost (L+1) v
  have hr:=buildStoredBlockRouting_cost ((L+1)*v) v (by omega)
  unfold buildStoredPartitionRouting
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_singleton]
  change 1+(wordMultiply (L+1) v).cost+
    (buildStoredBlockRouting (wordMultiply (L+1) v).val v _).cost≤_
  rw [wordMultiply_val]
  omega

/-- A caller's canonical index is proof-only: the actual retained count is the
loop bound used by the materializer. -/
private noncomputable def storePartitionRowsAtSize {n : ℕ} (count : ℕ) (countEq : count=n)
    (F : RootedForest n) (rows : Fin n → Comp (Option (Fin n)×ℕ))
    (correct : ∀node,(rows node).val=(F.parent node,F.depth node)) :
    Comp {out : RootedForest n //out=F} :=by
  subst n
  exact buildStoredForestRows F rows correct

private theorem storePartitionRowsAtSize_cost {n : ℕ} (count : ℕ) (countEq : count=n)
    (F : RootedForest n) (rows : Fin n → Comp (Option (Fin n)×ℕ))
    (correct : ∀node,(rows node).val=(F.parent node,F.depth node)) :
    (storePartitionRowsAtSize count countEq F rows correct).cost=
      2*n+((List.finRange n).map fun node=>(rows node).cost).sum :=by
  subst n
  exact buildStoredForestRows_cost F rows correct

noncomputable def buildStoredPartitionForest (v L : ℕ) (hv : 0<v) (hL : 0<L)
    (partId parId : Fin L → Fin v → Fin v) (F : RootedForest ((L+1)*v))
    (parent : ∀node,(F.parent node).map Fin.val=partitionParentWord v L hv hL partId parId node.val)
    (depth : ∀node,F.depth node=node.val/v) :
    Comp (StoredBlockRouting ((L+1)*v) v×{out : RootedForest ((L+1)*v) //out=F}) :=by
  let routing:=buildStoredPartitionRouting v L hv
  let count:=Comp.emit .arrayRead routing.val.positions.size
  have countEq : count.val=(L+1)*v :=routing.val.size_eq
  let rows : Fin ((L+1)*v) → Comp (Option (Fin ((L+1)*v))×ℕ):=fun node =>
    Comp.bind (readStoredPartitionGeometry v L hv hL partId parId routing.val node) fun fields =>
      Comp.emitN .arrayWrite 3 fields
  have correct (node : Fin ((L+1)*v)) : (rows node).val=(F.parent node,F.depth node) :=by
    have actual:=readStoredPartitionGeometry_val v L hv hL partId parId routing.val node
    apply Prod.ext
    · apply (Option.map_inj_right (fun a b h=>Fin.ext h)).mp
      change (readStoredPartitionGeometry v L hv hL partId parId routing.val node).val.1.map Fin.val=_
      exact (congrArg Prod.fst actual).trans (parent node).symm
    · change (readStoredPartitionGeometry v L hv hL partId parId routing.val node).val.2=F.depth node
      exact (congrArg Prod.snd actual).trans (depth node).symm
  let stored:=storePartitionRowsAtSize count.val countEq F rows correct
  exact ⟨(routing.val,stored.val),routing.trace++count.trace++stored.trace⟩

@[simp] theorem buildStoredPartitionForest_val (v L : ℕ) (hv : 0<v) (hL : 0<L)
    (partId parId : Fin L → Fin v → Fin v) (F : RootedForest ((L+1)*v))
    (parent : ∀node,(F.parent node).map Fin.val=partitionParentWord v L hv hL partId parId node.val)
    (depth : ∀node,F.depth node=node.val/v) :
    (buildStoredPartitionForest v L hv hL partId parId F parent depth).val.2.val=F :=
  (buildStoredPartitionForest v L hv hL partId parId F parent depth).val.2.property

theorem buildStoredPartitionForest_cost (v L : ℕ) (hv : 0<v) (hL : 0<L)
    (partId parId : Fin L → Fin v → Fin v) (F : RootedForest ((L+1)*v))
    (parent : ∀node,(F.parent node).map Fin.val=partitionParentWord v L hv hL partId parId node.val)
    (depth : ∀node,F.depth node=node.val/v) :
    (buildStoredPartitionForest v L hv hL partId parId F parent depth).cost≤
      29*((L+1)*v)+18*Nat.clog 2 (v+1)+15 :=by
  have routingCost:=buildStoredPartitionRouting_cost v L hv
  have rowSum : ∀todo : List (Fin ((L+1)*v)),
      (todo.map fun node =>
        (readStoredPartitionGeometry v L hv hL partId parId
          (buildStoredPartitionRouting v L hv).val node).cost+3).sum≤15*todo.length :=by
    intro todo
    induction todo with
    | nil =>simp
    | cons node todo ih =>
      have entry:=readStoredPartitionGeometry_cost v L hv hL partId parId
        (buildStoredPartitionRouting v L hv).val node
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have total:=rowSum (List.finRange ((L+1)*v))
  simp only [List.length_finRange] at total
  unfold buildStoredPartitionForest
  dsimp only [Comp.emit]
  simp only [Comp.cost,List.length_append,List.length_cons,List.length_nil]
  change (buildStoredPartitionRouting v L hv).cost+1+
    (storePartitionRowsAtSize _ _ _ _ _).cost≤_
  rw [storePartitionRowsAtSize_cost]
  simp only [Comp.bind_cost',Comp.emitN_cost]
  omega

/-- Read the real scale bound for a retained forest row. No general division
is executed: its layer is supplied by the materialized block-routing column. -/
noncomputable def readStoredPartitionBound (v L : ℕ) (hL : 0<L)
    (routing : StoredBlockRouting ((L+1)*v) v) (bounds : Fin L→ℝ) (index : Fin (L*v)) : Comp ℝ :=by
  have hv : 0<v :=by
    apply Nat.pos_of_ne_zero
    intro zero
    have impossible:=index.isLt
    simp only [zero,Nat.mul_zero,Nat.not_lt_zero] at impossible
  have positionBound : index.val<routing.positions.size :=by
    rw [routing.size_eq]
    exact index.isLt.trans_le (Nat.mul_le_mul_right v (by omega))
  let layer:=Comp.emit .arrayRead (routing.positions[index.val]'positionBound).1
  have layerEq : layer.val=index.val/v :=congrArg Prod.fst (routing.entry_eq index.val positionBound)
  let last:=Comp.emit .wordSub (L-1)
  let row:=Comp.emit .wordSub (last.val-layer.val)
  have rowBound : row.val<L :=by
    change L-1-layer.val<L
    omega
  let result:=Comp.emit .arrayRead (bounds ⟨row.val,rowBound⟩)
  exact ⟨result.val,layer.trace++last.trace++row.trace++result.trace⟩

@[simp] theorem readStoredPartitionBound_cost (v L : ℕ) (hL : 0<L)
    (routing : StoredBlockRouting ((L+1)*v) v) (bounds : Fin L→ℝ) (index : Fin (L*v)) :
    (readStoredPartitionBound v L hL routing bounds index).cost=4 :=rfl

@[simp] theorem readStoredPartitionBound_val (v L : ℕ) (hL : 0<L)
    (routing : StoredBlockRouting ((L+1)*v) v) (bounds : Fin L→ℝ) (index : Fin (L*v)) :
    (readStoredPartitionBound v L hL routing bounds index).val=
      bounds ⟨L-1-index.val/v,by
        exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt hL (by omega))⟩ :=by
  unfold readStoredPartitionBound
  simp only [Comp.emit_val]
  congr 2
  exact congrArg (fun depth : ℕ=>L-1-depth) (congrArg Prod.fst (routing.entry_eq index.val _))

end SSSP.Routing
