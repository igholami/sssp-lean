import SSSP.Outer.StoredAugmentedStateGraph
import SSSP.Primitives.ComponentLabels
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {ordinary : DenseStatePacking (outerRadialParams D cert hmst)}
  {data : StoredAugmentedStatePacking D cert hmst ordinary}
  (network : StoredAugmentedNetwork data)

noncomputable def readStoredAugmentedBlockPairs :
    List (Fin network.arcs.size)→Comp (List (Fin data.size×Fin data.size))
  | []=>Comp.pure []
  | e::rest=>Comp.bind (Comp.emit .arrayRead network.arcs[e.val].kind) fun kind=>
      Comp.bind (Comp.emitN .wordCmp 2 kind.isIntrastate) fun take=>
      Comp.bind (Comp.emit .branch take) fun take=>
      Comp.bind (readStoredAugmentedBlockPairs rest) fun tail=>
        if take then Comp.bind (Comp.emitN .arrayRead 2 (network.arcs[e.val].source,network.arcs[e.val].target)) fun endpoints=>
          Comp.emitN .arrayWrite 3 (endpoints::tail)
        else Comp.pure tail

 theorem readStoredAugmentedBlockPairs_val (edges : List (Fin network.arcs.size)) :
    (readStoredAugmentedBlockPairs network edges).val=edges.filterMap (fun e=>
      if network.arcs[e.val].kind.isIntrastate then some (network.arcs[e.val].source,network.arcs[e.val].target) else none) := by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
    simp only [readStoredAugmentedBlockPairs,Comp.bind_val',Comp.emit_val,Comp.emitN_val,List.filterMap_cons,ih]
    cases network.arcs[e.val].kind.isIntrastate <;> rfl

 theorem readStoredAugmentedBlockPairs_cost (edges : List (Fin network.arcs.size)) :
    (readStoredAugmentedBlockPairs network edges).cost≤9*edges.length := by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
    simp only [readStoredAugmentedBlockPairs,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_val,Comp.emitN_cost]
    cases network.arcs[e.val].kind.isIntrastate <;>
      simp only [Bool.false_eq_true,↓reduceIte,Comp.pure_cost,Comp.bind_cost',Comp.emitN_cost,List.length_cons] <;> omega

 theorem readStoredAugmentedBlockPairs_mem (edges : List (Fin network.arcs.size)) (u v : Fin data.size) :
    (u,v)∈(readStoredAugmentedBlockPairs network edges).val ↔
      ∃e∈edges,∃i : Fin (outerPrunedGraph D cert hmst).m,
        network.arcs[e.val].kind=.ord (.intrastate i) ∧u=network.arcs[e.val].source ∧v=network.arcs[e.val].target := by
  rw [readStoredAugmentedBlockPairs_val,List.mem_filterMap]
  constructor
  · rintro ⟨e,he,hpair⟩
    cases hk:network.arcs[e.val].kind with
    | ord kind=>
      cases kind with
      | intrastate i=>
        simp only [hk,AugArcKind.isIntrastate,ArcKind.isIntrastate,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at hpair
        exact ⟨e,he,i,hk,hpair.1.symm,hpair.2.symm⟩
      | _=>simp [hk,AugArcKind.isIntrastate,ArcKind.isIntrastate] at hpair
    | _=>simp [hk,AugArcKind.isIntrastate] at hpair
  · rintro ⟨e,he,i,hk,hu,hv⟩
    exact ⟨e,he,by simp [hk,AugArcKind.isIntrastate,ArcKind.isIntrastate,hu,hv]⟩

 theorem storedAugmentedBlockUnion_iff (u v : Fin data.size) :
    ufEquiv ((readStoredAugmentedBlockPairs network (List.finRange network.arcs.size)).val.map
      (fun p=>UFOp.union p.1 p.2)) u v ↔ AugInSameBlock D cert hmst (data.index.symm u) (data.index.symm v) := by
  constructor
  · intro h
    induction h with
    | rel a b hab=>
      obtain ⟨⟨s,t⟩,hm,he⟩:=List.mem_map.mp hab
      simp only [UFOp.union.injEq] at he
      obtain ⟨e,_,i,hkind,hs,ht⟩:=(readStoredAugmentedBlockPairs_mem network _ s t).mp hm
      have hsa : network.arcs[e.val].source=a:=hs.symm.trans he.1
      have htb : network.arcs[e.val].target=b:=ht.symm.trans he.2
      have ha:=network.arcs[e.val].valid
      rw [hsa,htb,hkind] at ha
      obtain ⟨ox,oy,hx,hy,hord⟩:=ha
      exact Relation.ReflTransGen.single ⟨ox,oy,i,hx,hy,hord⟩
    | refl a=>exact augInSameBlock_refl D cert hmst _
    | symm a b hab ih=>exact augInSameBlock_symm D cert hmst ih
    | trans a b c hab hbc ih1 ih2=>exact augInSameBlock_trans D cert hmst ih1 ih2
  · intro h
    have lift : ∀{x y : AugState D cert hmst},AugInSameBlock D cert hmst x y→
        ufEquiv ((readStoredAugmentedBlockPairs network (List.finRange network.arcs.size)).val.map
          (fun p=>UFOp.union p.1 p.2)) (data.index x) (data.index y) := by
      intro x y hh
      induction hh with
      | refl=>exact Relation.EqvGen.refl _
      | @tail b c hab hbc ih=>
        obtain ⟨ox,oy,i,hx,hy,ha⟩:=hbc
        obtain ⟨e,hs,ht,hkind⟩:=network.complete b c (.ord (.intrastate i)) ⟨ox,oy,hx,hy,ha⟩
        have hp : (data.index b,data.index c)∈(readStoredAugmentedBlockPairs network (List.finRange network.arcs.size)).val :=
          (readStoredAugmentedBlockPairs_mem network _ _ _).mpr ⟨e,List.mem_finRange _,i,hkind,hs.symm,ht.symm⟩
        exact Relation.EqvGen.trans _ _ _ ih
          (Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨_,hp,rfl⟩))
    simpa only [Equiv.apply_symm_apply] using lift h
end SSSP.Outer
