import SSSP.Primitives.ComponentFloodLabels
import SSSP.Primitives.PackedVertexEquiv
import SSSP.Primitives.DependentTableValues

/-! Linear contraction metadata from endpoint scatter, a shared DFS, and dense
IDs obtained by packing the returned component roots. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 def insertEndpointNeighbors {n m : ℕ} (src dst : Fin m→Fin n) (e : Fin m)
    (adj : Fin n→List (Fin n)) : Comp (Fin n→List (Fin n)) :=
  Comp.bind (Comp.emit .arrayRead (src e)) fun u =>
  Comp.bind (Comp.emit .arrayRead (dst e)) fun v =>
  Comp.bind (Comp.emit .arrayRead (adj u)) fun us =>
  Comp.bind (Comp.emit .arrayWrite (Function.update adj u (v::us))) fun first =>
  Comp.bind (Comp.emit .arrayRead (first v)) fun vs =>
    Comp.emit .arrayWrite (Function.update first v (u::vs))

 theorem insertEndpointNeighbors_val {n m : ℕ} (src dst : Fin m→Fin n) (e : Fin m)
    (adj : Fin n→List (Fin n)) (z : Fin n) :
    (insertEndpointNeighbors src dst e adj).val z=
      (if src e=z then [dst e] else [])++(if dst e=z then [src e] else [])++adj z :=by
  simp only [insertEndpointNeighbors,Comp.bind_val',Comp.emit_val,Function.update_apply]
  by_cases he : src e=dst e
  · by_cases hs : src e=z <;> simp_all [eq_comm]
  · by_cases hs : src e=z <;> by_cases ht : dst e=z <;> simp_all [eq_comm]

 @[simp] theorem insertEndpointNeighbors_cost {n m : ℕ} (src dst : Fin m→Fin n)
    (e : Fin m) (adj : Fin n→List (Fin n)) : (insertEndpointNeighbors src dst e adj).cost=6 :=rfl

 def buildEndpointNeighbors {n m : ℕ} (src dst : Fin m→Fin n) :
    List (Fin m)→Comp (Fin n→List (Fin n))
  | [] =>Comp.emitN .arrayWrite n (fun _=>[])
  | e::rest =>Comp.bind (buildEndpointNeighbors src dst rest) (insertEndpointNeighbors src dst e)

 theorem buildEndpointNeighbors_val {n m : ℕ} (src dst : Fin m→Fin n)
    (edges : List (Fin m)) (z : Fin n) :
    (buildEndpointNeighbors src dst edges).val z=
      edges.flatMap (fun e =>(if src e=z then [dst e] else [])++(if dst e=z then [src e] else [])) :=by
  induction edges with
  | nil =>rfl
  | cons e rest ih =>
    simp only [buildEndpointNeighbors,Comp.bind_val',insertEndpointNeighbors_val,ih,List.flatMap_cons,List.append_assoc]

 theorem buildEndpointNeighbors_mem {n m : ℕ} (src dst : Fin m→Fin n)
    (edges : List (Fin m)) (u v : Fin n) :
    v∈(buildEndpointNeighbors src dst edges).val u ↔
      ∃e∈edges,(src e=u ∧dst e=v)∨(dst e=u ∧src e=v) :=by
  rw [buildEndpointNeighbors_val,List.mem_flatMap]
  constructor
  · rintro ⟨e,he,h⟩
    refine ⟨e,he,?_⟩
    by_cases hs : src e=u <;> by_cases ht : dst e=u <;> simp_all
  · rintro ⟨e,he,h⟩
    refine ⟨e,he,?_⟩
    rcases h with ⟨hs,ht⟩|⟨hs,ht⟩ <;> simp [hs,ht]

 theorem insertEndpointNeighbors_total {n m : ℕ} (src dst : Fin m→Fin n)
    (e : Fin m) (adj : Fin n→List (Fin n)) :
    (∑z : Fin n,((insertEndpointNeighbors src dst e adj).val z).length)=
      2+∑z : Fin n,(adj z).length :=by
  have point : ∀z : Fin n,((insertEndpointNeighbors src dst e adj).val z).length=
      (if src e=z then 1 else 0)+(if dst e=z then 1 else 0)+(adj z).length :=by
    intro z
    rw [insertEndpointNeighbors_val]
    by_cases hs : src e=z <;> by_cases ht : dst e=z <;> simp [hs,ht] <;>omega
  simp_rw [point]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp

 theorem buildEndpointNeighbors_total {n m : ℕ} (src dst : Fin m→Fin n)
    (edges : List (Fin m)) :
    (∑z : Fin n,((buildEndpointNeighbors src dst edges).val z).length)=2*edges.length :=by
  induction edges with
  | nil =>simp [buildEndpointNeighbors]
  | cons e rest ih =>
    simp only [buildEndpointNeighbors,Comp.bind_val',insertEndpointNeighbors_total,ih,List.length_cons]
    omega

 theorem buildEndpointNeighbors_cost {n m : ℕ} (src dst : Fin m→Fin n)
    (edges : List (Fin m)) : (buildEndpointNeighbors src dst edges).cost=n+6*edges.length :=by
  induction edges with
  | nil =>simp [buildEndpointNeighbors]
  | cons e rest ih =>simp only [buildEndpointNeighbors,Comp.bind_cost',insertEndpointNeighbors_cost,ih,List.length_cons];omega

 def endpointNeighborGraph {n m : ℕ} (src dst : Fin m→Fin n) (edges : List (Fin m)) : Digraph where
  k:=n
  l:=2*edges.length
  adj:=(buildEndpointNeighbors src dst edges).val
  adj_sum_len:=(buildEndpointNeighbors_total src dst edges).le

 def collectFixedRoots {n : ℕ} (root : Fin n→Fin n) : List (Fin n)→Comp (List (Fin n))
  | [] =>Comp.pure []
  | v::rest =>Comp.bind (Comp.emit .arrayRead (root v)) fun r =>
    Comp.bind (Comp.emit .wordCmp (decide (r=v))) fun fixed =>
    Comp.bind (collectFixedRoots root rest) fun tail =>
      if fixed then Comp.emit .arrayWrite (v::tail) else Comp.pure tail

 theorem collectFixedRoots_val {n : ℕ} (root : Fin n→Fin n) (vs : List (Fin n)) :
    (collectFixedRoots root vs).val=vs.filter (fun v=>decide (root v=v)) :=by
  induction vs with
  | nil=>rfl
  | cons v rest ih=>simp only [collectFixedRoots,Comp.bind_val',Comp.emit_val,ih,List.filter_cons];split_ifs <;>rfl

 theorem collectFixedRoots_cost {n : ℕ} (root : Fin n→Fin n) (vs : List (Fin n)) :
    (collectFixedRoots root vs).cost≤3*vs.length :=by
  induction vs with
  | nil=>simp [collectFixedRoots]
  | cons v rest ih=>
    simp only [collectFixedRoots,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    split_ifs <;>simp only [Comp.emit_cost,Comp.pure_cost] <;>omega

structure StoredFloodPartition (H : Digraph) (R : FloodRelation H) where
  size : ℕ
  part : Fin H.k→Fin size
  representative : Fin size→Fin H.k
  representative_part : ∀p,part (representative p)=p
  same_iff : ∀u v,part u=part v ↔R.related u v
  size_le : size≤H.k

noncomputable def buildStoredFloodPartition (H : Digraph) (R : FloodRelation H) :
    Comp (StoredFloodPartition H R) :=by
  let roots:=buildRootedFloodComponents H R
  let reps:=collectFixedRoots roots.val.root (List.finRange H.k)
  have fixed : ∀v,v∈reps.val ↔roots.val.root v=v :=by
    intro v
    simp only [reps,collectFixedRoots_val,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  have idempotent : ∀v,roots.val.root (roots.val.root v)=roots.val.root v :=by
    intro v
    exact ((roots.val.same_iff v (roots.val.root v)).mpr (roots.val.related v)).symm
  have member : ∀v,roots.val.root v∈reps.val :=fun v=>(fixed _).mpr (idempotent v)
  have nodup : reps.val.Nodup :=by
    rw [collectFixedRoots_val]
    exact (List.nodup_finRange _).filter _
  let packed:=packVertices reps.val nodup
  let equiv:=packed.val.equivSubtype nodup
  let readID:=fun v : Fin H.k =>
    let root:=Comp.emit .arrayRead (roots.val.root v)
    let id:=Comp.emit .arrayRead (equiv ⟨root.val,member v⟩)
    (⟨id.val,root.trace++id.trace⟩ : Comp (Fin packed.val.inverse.size))
  let table:=buildDependentTable readID
  have values : ∀v,table.val v=equiv ⟨roots.val.root v,member v⟩ :=buildDependentTable_val readID
  have repPart : ∀p,table.val packed.val.inverse[p.val]=p :=by
    intro p
    rw [values]
    have hr : roots.val.root packed.val.inverse[p.val]=packed.val.inverse[p.val] :=
      (fixed _).mp (packed.val.inverse_mem p)
    have he : (⟨roots.val.root packed.val.inverse[p.val],member _⟩ : {v : Fin H.k //v∈reps.val})=equiv.symm p :=
      Subtype.ext hr
    rw [he,Equiv.apply_symm_apply]
  have size_eq : packed.val.inverse.size=reps.val.length :=by
    simpa only [Array.length_toList] using congrArg List.length packed.val.inverse_eq
  exact {
    val:={
      size:=packed.val.inverse.size
      part:=table.val
      representative:=fun p=>packed.val.inverse[p.val]
      representative_part:=repPart
      same_iff:=by
        intro u v
        rw [values,values,equiv.injective.eq_iff,Subtype.ext_iff]
        exact roots.val.same_iff u v
      size_le:=by rw [size_eq];simpa only [Fintype.card_fin] using nodup.length_le_card }
    trace:=roots.trace++reps.trace++packed.trace++table.trace }

 theorem buildStoredFloodPartition_cost (H : Digraph) (R : FloodRelation H) :
    (buildStoredFloodPartition H R).cost≤27*H.k+3*H.l :=by
  let roots:=buildRootedFloodComponents H R
  let reps:=collectFixedRoots roots.val.root (List.finRange H.k)
  have hr:=buildRootedFloodComponents_cost H R
  have hc:=collectFixedRoots_cost roots.val.root (List.finRange H.k)
  simp only [List.length_finRange] at hc
  change roots.cost≤14*H.k+3*H.l at hr
  change reps.cost≤3*H.k at hc
  have nodup : reps.val.Nodup :=by rw [collectFixedRoots_val];exact (List.nodup_finRange _).filter _
  have count : reps.val.length≤H.k :=by simpa only [Fintype.card_fin] using nodup.length_le_card
  have hp:=packVertices_cost reps.val nodup
  have tableCost : ∀readID : Fin H.k→Comp (Fin (packVertices reps.val nodup).val.inverse.size),
      (∀v,(readID v).cost=2)→(buildDependentTable readID).cost=4*H.k :=by
    intro readID cost
    rw [buildDependentTable_cost]
    simp only [cost,List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul]
    omega
  unfold buildStoredFloodPartition
  simp only [Comp.cost,List.length_append]
  change roots.cost+reps.cost+(packVertices reps.val nodup).cost+(buildDependentTable _).cost≤_
  rw [tableCost _ (fun _=>rfl)]
  omega

end SSSP.Primitives
