import SSSP.Auxiliary.OwnerWidthKeys
import SSSP.Auxiliary.WidthCalendarRecord
import SSSP.Primitives.PairKeyGrouping
set_option autoImplicit false
set_option maxHeartbeats 1200000
attribute [local irreducible] SSSP.Auxiliary.buildOwnerWidthKeys
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (data : PhysicalAtomRuntime (D := D) (cert := cert))
def widthKeyPiece (key : OwnerWidthKey (D := D) (cert := cert)) := key.piece
def widthKeyIndex (key : OwnerWidthKey (D := D) (cert := cert)) : Fin (21*(auxGraph D cert).n+1) := ⟨key.q,key.q_lt⟩
noncomputable def buildOwnerWidthGroups :=
 Comp.bind (buildOwnerWidthKeys data) fun keys=>groupPairKeys widthKeyPiece widthKeyIndex keys

theorem ownerWidthGroup_rows
 (group : ℕ × List (OwnerWidthKey (D := D) (cert := cert)))
 (hg : group∈(buildOwnerWidthGroups data).val)
 (key : OwnerWidthKey (D := D) (cert := cert)) (hk : key∈group.2) :
 group.2=(buildOwnerWidthKeys data).val.filter (fun x=>decide (x.piece=key.piece ∧ x.q=key.q)) := by
 have hcode:=groupPairKeys_code_of_mem widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val group hg key hk
 have h:=groupPairKeys_members widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val group hg key hcode
 rw [h,List.filter_filter]
 apply List.filter_congr
 intro x hx
 apply Bool.eq_iff_iff.mpr
 dsimp only [widthKeyPiece,widthKeyIndex]
 simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.mk.injEq]
 constructor
 · rintro ⟨hq,hp⟩;exact ⟨of_decide_eq_true hp,hq⟩
 · rintro ⟨hp,hq⟩;exact ⟨hq,decide_eq_true hp⟩

noncomputable def readOwnerWidthGroup
 (group : {g : ℕ × List (OwnerWidthKey (D := D) (cert := cert)) // g∈(buildOwnerWidthGroups data).val}) :
 Comp (WidthCalendarRecord D cert) :=
 have hne : group.val.2≠[] := groupPairKeys_nonempty widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val group.val group.property
 let first:=group.val.2.head hne
 have hfirst : first∈group.val.2 := List.head_mem hne
 have hfix : graphPieceRep D cert first.piece=first.piece := by
   rw [first.piece_eq];exact graphPieceRep_idemp D cert _
 have hn : first.piece≠auxRoot D cert := by
   rw [first.piece_eq]
   exact mem_graphPieceOf_ne_root D cert first.nonroot (graphPieceRep_mem D cert first.vertex)
 let run:=buildWidthGroupCellCount (buildOwnerWidthKeys data).val (buildOwnerWidthKeys_vertices data)
   first.piece hfix hn first.q group.val.2 (ownerWidthGroup_rows data group.val group.property first hfirst) hne
 Comp.bind (Comp.emitN .arrayRead 3 (⟨first,rfl⟩ : {key : OwnerWidthKey (D := D) (cert := cert) // key=first})) fun stored=>
 Comp.bind run fun count=>
 have hpiece : stored.val.piece∈graphPieceReps D cert := by
   rw [stored.property,first.piece_eq]
   exact Finset.mem_image.mpr ⟨first.vertex,(mem_nonRootVerts_iff D cert _).mpr first.nonroot,rfl⟩
 have hoccupied : stored.val.q∈occupiedWidths D cert stored.val.piece := by
   rw [stored.property]
   apply Finset.mem_image.mpr
   refine ⟨first.vertex,?_,first.q_eq.symm⟩
   exact (graphPieceRep_eq_iff D cert first.piece first.vertex).mp (hfix.trans first.piece_eq)
 Comp.pure ⟨stored.val.piece,hpiece,stored.val.q,hoccupied,stored.val.width,by
     rw [stored.property,first.width_eq]
     unfold qVal
     rw [←first.piece_eq,←first.q_eq],count.val,by rw [stored.property];exact count.property⟩

theorem readOwnerWidthGroup_key
 (group : {g : ℕ × List (OwnerWidthKey (D := D) (cert := cert)) // g∈(buildOwnerWidthGroups data).val})
 (key : OwnerWidthKey (D := D) (cert := cert)) (hk : key∈group.val.2) :
 ((readOwnerWidthGroup data group).val.piece,(readOwnerWidthGroup data group).val.q)=(key.piece,key.q) := by
 have hne:=groupPairKeys_nonempty widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val group.val group.property
 let first:=group.val.2.head hne
 have hf : first∈group.val.2 := List.head_mem hne
 have hc1:=groupPairKeys_code_of_mem widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val group.val group.property first hf
 have hc2:=groupPairKeys_code_of_mem widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val group.val group.property key hk
 have hpair:=(pairKeyCode_eq_iff widthKeyPiece widthKeyIndex _ (Nat.le_pow_clog (by decide : 1<2) (21*(auxGraph D cert).n+1)) first key).mp (hc1.symm.trans hc2)
 apply Prod.ext
 · exact hpair.1
 · exact congrArg Fin.val hpair.2

noncomputable def collectOwnerWidthRecords :
 List {g : ℕ × List (OwnerWidthKey (D := D) (cert := cert)) // g∈(buildOwnerWidthGroups data).val} →
 Comp (List (WidthCalendarRecord D cert))
 | []=>Comp.pure []
 | group::groups=>Comp.bind (readOwnerWidthGroup data group) fun record=>
   Comp.bind (collectOwnerWidthRecords groups) fun tail=>
   Comp.emit .arrayWrite (record::tail)

noncomputable def buildOwnerWidthCalendarRecords : Comp (List (WidthCalendarRecord D cert)) :=
 let groups:=buildOwnerWidthGroups data
 Comp.bind (⟨⟨groups.val,rfl⟩,groups.trace⟩ : Comp {gs : List (ℕ × List (OwnerWidthKey (D := D) (cert := cert))) // gs=groups.val}) fun actual=>
 let retained:=actual.val.attach.map (fun g=>⟨g.val,(congrArg (fun xs=>g.val∈xs) actual.property).mp g.property⟩)
 collectOwnerWidthRecords data retained

theorem collectOwnerWidthRecords_val
 (groups : List {g : ℕ × List (OwnerWidthKey (D := D) (cert := cert)) //
   g∈(buildOwnerWidthGroups data).val}) :
 (collectOwnerWidthRecords data groups).val = groups.map (fun group => (readOwnerWidthGroup data group).val) := by
 induction groups with
 | nil => rfl
 | cons group groups ih =>
   simp only [collectOwnerWidthRecords,Comp.bind_val',Comp.emit_val,ih,List.map_cons]

theorem buildOwnerWidthCalendarRecords_val :
 (buildOwnerWidthCalendarRecords data).val =
   (buildOwnerWidthGroups data).val.attach.map (fun group => (readOwnerWidthGroup data group).val) := by
 simp only [buildOwnerWidthCalendarRecords,Comp.bind_val',collectOwnerWidthRecords_val,List.map_map]
 apply List.map_congr_left
 intro group hg
 rfl

theorem ownerWidthKey_group_coverage
 (key : OwnerWidthKey (D := D) (cert := cert)) (hk : key∈(buildOwnerWidthKeys data).val) :
 ∃group∈(buildOwnerWidthGroups data).val,key∈group.2 := by
 have hp : key∈(pairCountingSort widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val).val :=
   (pairCountingSort_perm _ _ _).mem_iff.mpr hk
 have hf : key∈(buildOwnerWidthGroups data).val.flatMap Prod.snd := by
   change key∈(groupPairKeys widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val).val.flatMap Prod.snd
   rw [groupPairKeys_flatten]
   exact hp
 exact List.mem_flatMap.mp hf

/-- All and only occupied width classes are represented by returned records. -/
theorem buildOwnerWidthCalendarRecords_complete
 (piece : Fin (auxGraph D cert).n) (hp : piece∈graphPieceReps D cert) (q : ℕ) :
 q∈occupiedWidths D cert piece ↔
   ∃row∈(buildOwnerWidthCalendarRecords data).val,row.piece=piece ∧ row.q=q := by
 constructor
 · intro hq
   obtain ⟨v,hv,hq⟩ := Finset.mem_image.mp hq
   have hpn : piece≠auxRoot D cert := (mem_nonRootVerts_iff D cert piece).mp (graphPieceReps_subset_nonRoot D cert hp)
   have hvn : v≠auxRoot D cert := mem_graphPieceOf_ne_root D cert hpn hv
   have hvertices : v∈(buildOwnerWidthKeys data).val.map OwnerWidthKey.vertex := by
     rw [buildOwnerWidthKeys_vertices]
     simp [hvn]
   obtain ⟨key,hkey,hvertex⟩ := List.mem_map.mp hvertices
   obtain ⟨group,hgroup,hmember⟩ := ownerWidthKey_group_coverage data key hkey
   let retained : {g : ℕ × List (OwnerWidthKey (D := D) (cert := cert)) //
     g∈(buildOwnerWidthGroups data).val} := ⟨group,hgroup⟩
   refine ⟨(readOwnerWidthGroup data retained).val,?_,?_⟩
   · rw [buildOwnerWidthCalendarRecords_val]
     exact List.mem_map.mpr ⟨retained,List.mem_attach _ _,rfl⟩
   · have hr := readOwnerWidthGroup_key data retained key hmember
     have hfix : graphPieceRep D cert piece=piece := by
       obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
       exact graphPieceRep_idemp D cert w
     have hpiece : key.piece=piece := by
       rw [key.piece_eq,hvertex]
       exact (graphPieceRep_eq_of_mem D cert hv).trans hfix
     have hwidth : key.q=q := by rw [key.q_eq,hvertex];exact hq
     exact ⟨(congrArg Prod.fst hr).trans hpiece,(congrArg Prod.snd hr).trans hwidth⟩
 · rintro ⟨row,hrow,hpiece,hq⟩
   rw [←hpiece,←hq]
   exact row.occupied

theorem readOwnerWidthGroup_key_injective
 (left right : {g : ℕ × List (OwnerWidthKey (D := D) (cert := cert)) //
   g∈(buildOwnerWidthGroups data).val})
 (he : ((readOwnerWidthGroup data left).val.piece,(readOwnerWidthGroup data left).val.q)=
   ((readOwnerWidthGroup data right).val.piece,(readOwnerWidthGroup data right).val.q)) : left=right := by
 let l := left.val.2.head (groupPairKeys_nonempty widthKeyPiece widthKeyIndex _ _ left.property)
 let r := right.val.2.head (groupPairKeys_nonempty widthKeyPiece widthKeyIndex _ _ right.property)
 have hl : l∈left.val.2 := List.head_mem _
 have hr : r∈right.val.2 := List.head_mem _
 have hpair := (readOwnerWidthGroup_key data left l hl).symm.trans
   (he.trans (readOwnerWidthGroup_key data right r hr))
 have hc1 := groupPairKeys_code_of_mem widthKeyPiece widthKeyIndex
   (buildOwnerWidthKeys data).val left.val left.property l hl
 have hc2 := groupPairKeys_code_of_mem widthKeyPiece widthKeyIndex
   (buildOwnerWidthKeys data).val right.val right.property r hr
 have hcode : left.val.1=right.val.1 := by
   rw [hc1,hc2]
   have hp : l.piece=r.piece := congrArg Prod.fst hpair
   have hq : l.q=r.q := congrArg Prod.snd hpair
   simp only [pairKeyCode,widthKeyPiece,widthKeyIndex,hp,hq]
 have hn := groupPairKeys_keys widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val
 have hleft := filter_groups_key (buildOwnerWidthGroups data).val hn left.val left.property
 have hright := filter_groups_key (buildOwnerWidthGroups data).val hn right.val right.property
 rw [hcode] at hleft
 apply Subtype.ext
 exact (List.cons.inj (hleft.symm.trans hright)).1

theorem buildOwnerWidthCalendarRecords_nodup :
 ((buildOwnerWidthCalendarRecords data).val.map (fun row=>(row.piece,row.q))).Nodup := by
 rw [buildOwnerWidthCalendarRecords_val,List.map_map]
 have hn := groupPairKeys_keys widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val
 have hg : (buildOwnerWidthGroups data).val.Nodup := hn.of_map
 apply hg.attach.map_on
 intro left hl right hr he
 exact readOwnerWidthGroup_key_injective data left right he

theorem ownerWidthRecord_q_lt (row : WidthCalendarRecord D cert) :
 row.q<21*(auxGraph D cert).n+1 := by
 obtain ⟨v,hv,hq⟩ := Finset.mem_image.mp row.occupied
 have hp : row.piece≠auxRoot D cert :=
   (mem_nonRootVerts_iff D cert row.piece).mp (graphPieceReps_subset_nonRoot D cert row.piece_mem)
 have hn : v≠auxRoot D cert := mem_graphPieceOf_ne_root D cert hp hv
 rw [←hq]
 exact (ownerGridIndex_bounds v hn).1

theorem buildOwnerWidthGroups_cost :
 (buildOwnerWidthGroups data).cost≤300*((auxGraph D cert).n+1) := by
 let keys := buildOwnerWidthKeys data
 have hk := buildOwnerWidthKeys_cost data
 have hn : (keys.val.map OwnerWidthKey.vertex).Nodup := by
   rw [show keys.val.map OwnerWidthKey.vertex =
     (List.finRange (auxGraph D cert).n).filter (fun v=>decide (v≠auxRoot D cert)) from
       buildOwnerWidthKeys_vertices data]
   exact (List.nodup_finRange _).filter _
 have hl : keys.val.length≤(auxGraph D cert).n := by
   simpa only [List.length_map,Fintype.card_fin] using hn.length_le_card
 have hg := groupPairKeys_cost widthKeyPiece widthKeyIndex keys.val
 have hlog : Nat.clog 2 (21*(auxGraph D cert).n+1) ≤ (auxGraph D cert).n+5 := by
   apply Nat.clog_le_of_le_pow
   have hp : (auxGraph D cert).n+1 ≤ 2^(auxGraph D cert).n := Nat.lt_two_pow_self
   calc
     21*(auxGraph D cert).n+1 ≤ 32*((auxGraph D cert).n+1) := by omega
     _ ≤ 32*2^(auxGraph D cert).n := Nat.mul_le_mul_left 32 hp
     _ = 2^((auxGraph D cert).n+5) := by rw [pow_add];norm_num;omega
 simp only [buildOwnerWidthGroups,Comp.bind_cost']
 change keys.cost+(groupPairKeys widthKeyPiece widthKeyIndex keys.val).cost≤_
 change keys.cost≤13*(auxGraph D cert).n at hk
 omega

theorem ownerWidthGroups_member_total :
 (((buildOwnerWidthGroups data).val.map fun group=>group.2.length).sum)≤(auxGraph D cert).n := by
 have he := congrArg List.length (groupPairKeys_flatten widthKeyPiece widthKeyIndex
   (buildOwnerWidthKeys data).val)
 have hs := (pairCountingSort_perm widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val).length_eq
 have hn : ((buildOwnerWidthKeys data).val.map OwnerWidthKey.vertex).Nodup := by
   rw [buildOwnerWidthKeys_vertices]
   exact (List.nodup_finRange _).filter _
 have hl : (buildOwnerWidthKeys data).val.length≤(auxGraph D cert).n := by
   simpa only [List.length_map,Fintype.card_fin] using hn.length_le_card
 rw [hs] at he
 change ((groupPairKeys widthKeyPiece widthKeyIndex (buildOwnerWidthKeys data).val).val.map
   fun group=>group.2.length).sum≤_
 simpa only [List.length_flatMap,List.map_map,Function.comp_def] using he.le.trans hl

theorem readOwnerWidthGroup_cost
 (group : {g : ℕ × List (OwnerWidthKey (D := D) (cert := cert)) // g∈(buildOwnerWidthGroups data).val}) :
 (readOwnerWidthGroup data group).cost=4*group.val.2.length+5 := by
 simp only [readOwnerWidthGroup,Comp.bind_cost',Comp.emitN_cost,Comp.pure_cost,
   add_zero,buildWidthGroupCellCount_cost]
 omega

theorem collectOwnerWidthRecords_cost
 (groups : List {g : ℕ × List (OwnerWidthKey (D := D) (cert := cert)) //
   g∈(buildOwnerWidthGroups data).val}) :
 (collectOwnerWidthRecords data groups).cost=
   4*(groups.map fun group=>group.val.2.length).sum+6*groups.length := by
 induction groups with
 | nil => simp [collectOwnerWidthRecords]
 | cons group groups ih =>
   simp only [collectOwnerWidthRecords,Comp.bind_cost',readOwnerWidthGroup_cost,
     Comp.emit_cost,ih,List.map_cons,List.sum_cons,List.length_cons]
   omega
end SSSP.Auxiliary
