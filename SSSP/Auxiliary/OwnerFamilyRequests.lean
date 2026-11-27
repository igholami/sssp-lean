import SSSP.Auxiliary.OwnerFamilyNumerical
import SSSP.Auxiliary.WidthRowJoin

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert))
  {hmst : T.IsMST} (families : OwnerFamilyTopology data hmst)
  (headers : OwnerFamilyHeaderTable data families)

noncomputable def familyAnchor (f : Fin families.groups.size) : Fin (auxGraph D cert).n :=
  data.catalog.rep (families.familyOrder f ⟨0,families.familySize_pos f⟩)

theorem familyAnchor_firstKey (f : Fin families.groups.size) :
    familyAnchor data families f = (families.firstKey f).vertex := by
  have he := congrArg (fun xs=>xs[0]?) (families.members_toList f)
  have hpositive : 0<(families.members f).toList.length := by
    have hp : 0<families.familySize f := by have h:=families.familySize_pos f;omega
    simpa only [Array.length_toList,families.members_size] using hp
  have hkeys : 0<families.groups[f].2.length := List.length_pos_iff.mpr (families.group_nonempty f)
  have hmembers : 0<(ownerFamilyMembers data families.groups[f]).length := by
    simpa only [ownerFamilyMembers,List.length_map] using hkeys
  simp only [List.getElem?_eq_getElem hpositive,List.getElem?_eq_getElem hmembers,
    Option.some.injEq,Array.getElem_toList] at he
  unfold familyAnchor OwnerFamilyTopology.familyOrder
  rw [he]
  cases hlist : families.groups[f].2 with
  | nil=>exact False.elim (families.group_nonempty f hlist)
  | cons key rest=>
      simpa only [ownerFamilyMembers,hlist,List.map_cons,List.getElem_cons_zero,
        OwnerFamilyTopology.firstKey,List.head_cons] using key.atom_eq

structure OwnerFamilyRequest (f : Fin families.groups.size) where
  piece : Fin (auxGraph D cert).n
  piece_eq : piece=graphPieceRep D cert (familyAnchor data families f)
  q : Fin (21*(auxGraph D cert).n+1)
  q_eq : q.val=(families.familyID f).2
  width : ℝ
  width_eq : width=familyQ D cert (families.familyID f).1 (families.familyID f).2
  horizon : ℝ
  horizon_eq : horizon=familyHorizon D cert (families.familyID f).1 (families.familyID f).2

/-- Read the returned group's bounded joint key and retained numerical header.
These records can be joined to shared calendar rows without copying cells. -/
noncomputable def readOwnerFamilyRequest (f : Fin families.groups.size) :
    Comp (OwnerFamilyRequest data families f) :=
  let key := families.firstKey f
  let header := headers.get data families f
  Comp.bind (Comp.emitN .arrayRead 4
    (⟨(key.piece,key.q,header.width,header.horizon),rfl⟩ :
      {fields : Fin (auxGraph D cert).n × ℕ × ℝ × ℝ //
        fields=(key.piece,key.q,header.width,header.horizon)})) fun stored=>
  Comp.emitN .arrayWrite 4 {
    piece:=stored.val.1
    piece_eq:=by rw [stored.property,familyAnchor_firstKey];exact key.piece_eq
    q:=⟨stored.val.2.1,by rw [stored.property];exact key.q_lt⟩
    q_eq:=by
      change stored.val.2.1=(families.familyID f).2
      exact congrArg (fun fields=>fields.2.1) stored.property
    width:=stored.val.2.2.1
    width_eq:=by rw [stored.property,header.width_eq,header.id_eq]
    horizon:=stored.val.2.2.2
    horizon_eq:=by rw [stored.property,header.horizon_eq,header.id_eq] }

theorem readOwnerFamilyRequest_cost (f : Fin families.groups.size) :
    (readOwnerFamilyRequest data families headers f).cost=8 := rfl

noncomputable def populateOwnerFamilyRequests :
    List (Fin families.groups.size)→(∀f,Option (OwnerFamilyRequest data families f))→
      Comp (∀f,Option (OwnerFamilyRequest data families f))
  | [],out=>Comp.pure out
  | f::fs,out=>
      Comp.bind (readOwnerFamilyRequest data families headers f) fun request=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out f (some request))) fun next=>
        populateOwnerFamilyRequests fs next

theorem populateOwnerFamilyRequests_present (fs : List (Fin families.groups.size))
    (out : ∀f,Option (OwnerFamilyRequest data families f)) (f : Fin families.groups.size)
    (hf : f∈fs ∨ (out f).isSome=true) :
    ((populateOwnerFamilyRequests data families headers fs out).val f).isSome=true := by
  induction fs generalizing out with
  | nil=>simpa [populateOwnerFamilyRequests] using hf
  | cons g gs ih=>
      simp only [populateOwnerFamilyRequests,Comp.bind_val',Comp.emit_val]
      apply ih
      by_cases he : f=g
      · subst f;right;simp
      · rcases hf with hf|hf
        · exact Or.inl ((List.mem_cons.mp hf).resolve_left he)
        · right;rwa [Function.update_of_ne he]

theorem populateOwnerFamilyRequests_cost (fs : List (Fin families.groups.size))
    (out : ∀f,Option (OwnerFamilyRequest data families f)) :
    (populateOwnerFamilyRequests data families headers fs out).cost=9*fs.length := by
  induction fs generalizing out with
  | nil=>rfl
  | cons f fs ih=>
      simp only [populateOwnerFamilyRequests,Comp.bind_cost',readOwnerFamilyRequest_cost,
        Comp.emit_cost,Comp.bind_val',Comp.emit_val,ih,List.length_cons]
      omega

structure OwnerFamilyRequestTable where
  entries : ∀f,Option (OwnerFamilyRequest data families f)
  present : ∀f,(entries f).isSome=true

noncomputable def buildOwnerFamilyRequestTable : Comp (OwnerFamilyRequestTable data families) :=
  Comp.bind (Comp.emitN .arrayWrite families.groups.size
    (fun f=>(none : Option (OwnerFamilyRequest data families f)))) fun initial=>
    let run:=populateOwnerFamilyRequests data families headers (List.finRange families.groups.size) initial
    {val:=⟨run.val,fun f=>populateOwnerFamilyRequests_present data families headers _ initial f
      (Or.inl (List.mem_finRange f))⟩,trace:=run.trace}

noncomputable def OwnerFamilyRequestTable.get (table : OwnerFamilyRequestTable data families)
    (f : Fin families.groups.size) : OwnerFamilyRequest data families f :=
  (table.entries f).get (table.present f)

theorem buildOwnerFamilyRequestTable_cost :
    (buildOwnerFamilyRequestTable data families headers).cost≤10*(auxGraph D cert).n := by
  have hn : families.groups.size≤(auxGraph D cert).n := by
    have h:=(ownerFamilyGroups_count_le_members data hmst).trans (ownerFamilyGroups_member_total data hmst)
    simpa only [←families.groups_eq,Array.length_toList] using h
  unfold buildOwnerFamilyRequestTable
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change families.groups.size+(populateOwnerFamilyRequests data families headers
    (List.finRange families.groups.size) (fun f=>(none : Option (OwnerFamilyRequest data families f)))).cost≤_
  rw [populateOwnerFamilyRequests_cost,List.length_finRange]
  omega

theorem OwnerFamilyRequest.occupied {f : Fin families.groups.size}
    (request : OwnerFamilyRequest data families f) :
    request.q.val∈occupiedWidths D cert request.piece := by
  rw [request.piece_eq,request.q_eq]
  have hq : (families.familyID f).2=qIdx D cert (familyAnchor data families f) := by
    rw [familyAnchor_firstKey]
    exact (families.firstKey f).q_eq
  rw [hq]
  exact Finset.mem_image.mpr ⟨familyAnchor data families f,
    mem_graphPieceOf_rep D cert (familyAnchor data families f),rfl⟩

theorem OwnerFamilyRequest.piece_mem {f : Fin families.groups.size}
    (request : OwnerFamilyRequest data families f) :
    request.piece∈graphPieceReps D cert := by
  rw [request.piece_eq]
  exact Finset.mem_image.mpr ⟨familyAnchor data families f,
    (mem_nonRootVerts_iff D cert _).mpr
      (atomRep_ne_root D cert hmst (data.catalog.rep_mem _)),rfl⟩

end SSSP.Auxiliary
