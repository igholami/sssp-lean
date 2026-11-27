import SSSP.Local.OwnerRootValues
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

noncomputable def scanOwnerParentEdges (G : Multigraph)
    (parent : Fin G.n→Option (Fin G.n)) : List (Fin G.m)→Comp (Fin G.n→Option (Fin G.m))
  | []=>Comp.emitN .arrayWrite G.n (fun _=>none)
  | e::rest=>Comp.bind (scanOwnerParentEdges G parent rest) fun out=>
      Comp.bind (findOrientedTreeTarget G parent e) fun child=>
      Comp.bind (Comp.emit .branch child) fun child=>
        match child with
        | none=>Comp.pure out
        | some v=>Comp.emit .arrayWrite (Function.update out v (some e))

 theorem scanOwnerParentEdges_step (G : Multigraph) (parent : Fin G.n→Option (Fin G.n))
    (e : Fin G.m) (rest : List (Fin G.m)) :
    (scanOwnerParentEdges G parent (e::rest)).val=
      match orientedTreeTarget G parent e with
      | none=>(scanOwnerParentEdges G parent rest).val
      | some v=>Function.update (scanOwnerParentEdges G parent rest).val v (some e) := by
  simp only [scanOwnerParentEdges,Comp.bind_val',Comp.emit_val,findOrientedTreeTarget_val]
  cases orientedTreeTarget G parent e <;> rfl

 theorem scanOwnerParentEdges_cost (G : Multigraph) (parent : Fin G.n→Option (Fin G.n))
    (edges : List (Fin G.m)) : (scanOwnerParentEdges G parent edges).cost≤G.n+10*edges.length := by
  induction edges with
  | nil=>simp [scanOwnerParentEdges]
  | cons e rest ih=>
    have ht:=findOrientedTreeTarget_cost G parent e
    simp only [scanOwnerParentEdges,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
    cases h:(findOrientedTreeTarget G parent e).val <;>
      simp only [h,Comp.pure_cost,Comp.emit_cost,List.length_cons] <;> omega

 theorem scanOwnerParentEdges_none_iff (G : Multigraph) (parent : Fin G.n→Option (Fin G.n))
    (edges : List (Fin G.m)) (v : Fin G.n) :
    (scanOwnerParentEdges G parent edges).val v=none ↔
      ∀e∈edges,orientedTreeTarget G parent e≠some v := by
  induction edges with
  | nil=>simp [scanOwnerParentEdges,Comp.emitN_val]
  | cons e rest ih=>
    rw [scanOwnerParentEdges_step]
    cases h:orientedTreeTarget G parent e with
    | none=>simp [ih,h]
    | some u=>
      change Function.update (scanOwnerParentEdges G parent rest).val u (some e) v=none ↔ _
      by_cases he:v=u
      · subst u;simp [Function.update_self,h]
      · rw [Function.update_of_ne he,ih]
        simp [h,Ne.symm he]

 theorem scanOwnerParentEdges_some (G : Multigraph) (parent : Fin G.n→Option (Fin G.n))
    (edges : List (Fin G.m)) (v : Fin G.n) (e : Fin G.m)
    (he : (scanOwnerParentEdges G parent edges).val v=some e) :
    e∈edges ∧ orientedTreeTarget G parent e=some v := by
  induction edges with
  | nil=>simp [scanOwnerParentEdges,Comp.emitN_val] at he
  | cons f rest ih=>
    rw [scanOwnerParentEdges_step] at he
    cases ht:orientedTreeTarget G parent f with
    | none=>
      rw [ht] at he
      obtain ⟨hm,hs⟩:=ih he
      exact ⟨List.mem_cons_of_mem _ hm,hs⟩
    | some u=>
      rw [ht] at he
      dsimp only at he
      by_cases hv:v=u
      · subst u
        rw [Function.update_self] at he
        have hef:f=e:=Option.some.inj he
        subst e
        exact ⟨List.mem_cons_self,ht⟩
      · rw [Function.update_of_ne hv] at he
        obtain ⟨hm,hs⟩:=ih he
        exact ⟨List.mem_cons_of_mem _ hm,hs⟩

structure StoredOwnerParentEdges {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (assignment : OwnerAssignmentData G T b) where
  edge : Fin G.n→Option (Fin G.m)
  root_none : ∀v,assignment.parent v=none→edge v=none
  present : ∀v p,assignment.parent v=some p→
    ∃e,edge v=some e ∧ e∈assignment.retained ∧ G.toMultigraph.EdgeStep v p e
  valid : ∀v e,edge v=some e→
    e∈assignment.retained ∧ ∃p,assignment.parent v=some p ∧ G.toMultigraph.EdgeStep v p e

/-- Scan actual seeded-search forest edges and scatter each original edge ID
into its child slot. No parent or parent-edge witness is chosen semantically. -/
noncomputable def buildStoredOwnerParentEdges {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (assignment : OwnerAssignmentData G T b) : Comp (StoredOwnerParentEdges assignment) := by
  let run:=scanOwnerParentEdges G.toMultigraph assignment.parent assignment.retained
  have valid : ∀v e,run.val v=some e→
      e∈assignment.retained ∧ ∃p,assignment.parent v=some p ∧ G.toMultigraph.EdgeStep v p e := by
    intro v e he
    obtain ⟨hm,ht⟩:=scanOwnerParentEdges_some G.toMultigraph assignment.parent assignment.retained v e he
    exact ⟨hm,orientedTreeTarget_spec G.toMultigraph assignment.parent e v ht⟩
  have present : ∀v p,assignment.parent v=some p→
      ∃e,run.val v=some e ∧ e∈assignment.retained ∧ G.toMultigraph.EdgeStep v p e := by
    intro v p hp
    obtain ⟨e,he,hs⟩:=assignment.parent_step v p hp
    have ht:=orientedTreeTarget_of_parent G.toMultigraph assignment.parent
      assignment.acyclic.choose assignment.acyclic.choose_spec e v p hp hs
    have hne : run.val v≠none := by
      intro hn
      exact ((scanOwnerParentEdges_none_iff G.toMultigraph assignment.parent assignment.retained v).mp hn) e he ht
    cases hv:run.val v with
    | none=>exact False.elim (hne hv)
    | some f=>
      obtain ⟨hf,q,hq,hstep⟩:=valid v f hv
      have hqp:q=p:=Option.some.inj (hq.symm.trans hp)
      exact ⟨f,rfl,hf,hqp ▸ hstep⟩
  have root_none : ∀v,assignment.parent v=none → run.val v=none := by
    intro v hp
    apply (scanOwnerParentEdges_none_iff G.toMultigraph assignment.parent assignment.retained v).mpr
    intro e _ ht
    obtain ⟨p,hp',_⟩:=orientedTreeTarget_spec G.toMultigraph assignment.parent e v ht
    rw [hp] at hp'
    cases hp'
  exact {val:=⟨run.val,root_none,present,valid⟩,trace:=run.trace}

 theorem buildStoredOwnerParentEdges_cost {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (assignment : OwnerAssignmentData G T b) :
    (buildStoredOwnerParentEdges assignment).cost≤11*G.n := by
  have hs:=scanOwnerParentEdges_cost G.toMultigraph assignment.parent assignment.retained
  have he : assignment.retained.length≤G.n := by
    have hc:assignment.retained.toFinset.card≤T.edges.card:=by
      rw [assignment.retained_spec]
      exact Finset.card_le_card Finset.sdiff_subset
    rw [List.toFinset_card_of_nodup assignment.retained_nodup] at hc
    have ht:=T.card_edges G.n_pos
    omega
  change (scanOwnerParentEdges G.toMultigraph assignment.parent assignment.retained).cost≤_
  omega
end SSSP.Outer
