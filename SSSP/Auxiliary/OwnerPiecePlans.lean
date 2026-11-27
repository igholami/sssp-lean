import SSSP.Auxiliary.OwnerWidthGrouping
import SSSP.Auxiliary.SharedPieceCalendarConstruction

/-! Actual bounded-key sorting and stable grouping of retained width records
into the coarse-to-fine piece plans consumed by shared calendar construction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

def ownerCalendarPieceKey (row : WidthCalendarRecord D cert) := row.piece
def ownerCalendarWidthKey (row : WidthCalendarRecord D cert) : Fin (21*(auxGraph D cert).n+1) :=
  ⟨row.q,ownerWidthRecord_q_lt row⟩
def ownerCalendarOneKey (_row : WidthCalendarRecord D cert) : Fin 1 := 0

noncomputable def ownerCalendarDescending (rows : List (WidthCalendarRecord D cert)) :
    List (WidthCalendarRecord D cert) :=
  (pairCountingSort ownerCalendarPieceKey ownerCalendarWidthKey rows).val.reverse

noncomputable def buildOwnerCalendarPieceGroups (rows : List (WidthCalendarRecord D cert)) :
    Comp (List (ℕ × List (WidthCalendarRecord D cert))) :=
  Comp.bind (pairCountingSort ownerCalendarPieceKey ownerCalendarWidthKey rows) fun sorted =>
  Comp.bind (reverseComp sorted) fun descending =>
    groupPairKeys ownerCalendarPieceKey ownerCalendarOneKey descending

theorem ownerCalendarDescending_perm (rows : List (WidthCalendarRecord D cert)) :
    (ownerCalendarDescending rows).Perm rows :=
  (List.reverse_perm _).trans (pairCountingSort_perm ownerCalendarPieceKey ownerCalendarWidthKey rows)

theorem ownerCalendarPieceGroup_rows (rows : List (WidthCalendarRecord D cert))
    (group : ℕ × List (WidthCalendarRecord D cert))
    (hg : group ∈ (buildOwnerCalendarPieceGroups rows).val)
    (first : WidthCalendarRecord D cert) (hf : first ∈ group.2) :
    group.2 = (ownerCalendarDescending rows).filter (fun row => decide (row.piece=first.piece)) := by
  change group∈(groupPairKeys ownerCalendarPieceKey ownerCalendarOneKey (ownerCalendarDescending rows)).val at hg
  have hc := groupPairKeys_code_of_mem ownerCalendarPieceKey ownerCalendarOneKey
    (ownerCalendarDescending rows) group hg first hf
  have hm := groupPairKeys_members ownerCalendarPieceKey ownerCalendarOneKey
    (ownerCalendarDescending rows) group hg first hc
  simp only [ownerCalendarPieceKey,ownerCalendarOneKey,decide_true,List.filter_true] at hm
  refine hm.trans ?_
  apply List.filter_congr
  intro row hr
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have hp : row.piece=first.piece := of_decide_eq_true h
    exact decide_eq_true hp
  · intro h
    have hp : row.piece=first.piece := of_decide_eq_true h
    exact decide_eq_true hp

theorem ownerCalendarPieceGroup_nonempty (rows : List (WidthCalendarRecord D cert))
    (group : ℕ × List (WidthCalendarRecord D cert))
    (hg : group ∈ (buildOwnerCalendarPieceGroups rows).val) : group.2≠[] := by
  exact groupPairKeys_nonempty ownerCalendarPieceKey ownerCalendarOneKey
    (ownerCalendarDescending rows) group hg

theorem ownerCalendarPieceGroup_order (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (group : ℕ × List (WidthCalendarRecord D cert))
    (hg : group ∈ (buildOwnerCalendarPieceGroups rows).val)
    (first : WidthCalendarRecord D cert) (hf : first ∈ group.2) :
    group.2.Pairwise (fun a b => b.q<a.q) := by
  have he := ownerCalendarPieceGroup_rows rows group hg first hf
  have hsort := (pairCountingSort_sorted ownerCalendarPieceKey ownerCalendarWidthKey rows).reverse
  have hpw : (ownerCalendarDescending rows).Pairwise (fun a b =>
      b.piece≤a.piece ∧ (b.piece=a.piece → ownerCalendarWidthKey b≤ownerCalendarWidthKey a)) := hsort
  have hgroup : group.2.Pairwise (fun a b =>
      b.piece≤a.piece ∧ (b.piece=a.piece → ownerCalendarWidthKey b≤ownerCalendarWidthKey a)) := by
    rw [he]
    exact hpw.filter _
  have hnd : ((ownerCalendarDescending rows).map (fun row=>(row.piece,row.q))).Nodup :=
    ((ownerCalendarDescending_perm rows).map _).nodup_iff.mpr hn
  have hndg : (group.2.map (fun row=>(row.piece,row.q))).Nodup := by
    rw [he]
    exact hnd.sublist (List.Sublist.map _ List.filter_sublist)
  have hpiece : ∀row∈group.2,row.piece=first.piece := by
    intro row hr
    rw [he] at hr
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hpair := List.pairwise_iff_getElem.mp hgroup i j hi hj hij
  have hiMem := List.getElem_mem hi
  have hjMem := List.getElem_mem hj
  have hsame := (hpiece _ hjMem).trans (hpiece _ hiMem).symm
  have hle : group.2[j].q≤group.2[i].q := hpair.2 hsame
  have hneq : group.2[j].q≠group.2[i].q := by
    intro hq
    have hh := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hndg)
      i j (by simpa using hi) (by simpa using hj) hij
    apply hh
    simp only [List.getElem_map]
    exact Prod.ext hsame.symm hq.symm
  omega

/-- The complete returned width records are the only input to this stage.
Completeness and uniqueness are proof certificates, never runtime searches. -/
noncomputable def buildOwnerPiecePlan (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q)
    (group : {g : ℕ × List (WidthCalendarRecord D cert) // g∈(buildOwnerCalendarPieceGroups rows).val}) :
    Comp (PieceCalendarPlan (D := D) (cert := cert)) :=
  let first := group.val.2.head (ownerCalendarPieceGroup_nonempty rows group.val group.property)
  have hf : first∈group.val.2 := List.head_mem _
  have hrows := ownerCalendarPieceGroup_rows rows group.val group.property first hf
  let plan : PieceCalendarPlan (D := D) (cert := cert) := {
    piece := first.piece
    piece_mem := first.piece_mem
    levels := group.val.2
    level_piece := fun row hr => by
      rw [hrows] at hr
      exact of_decide_eq_true (List.mem_filter.mp hr).2
    coarse_to_fine := ownerCalendarPieceGroup_order rows hn group.val group.property first hf
    complete := fun q => by
      constructor
      · intro hq
        obtain ⟨row,hr,hpiece,hwidth⟩ := (complete first.piece first.piece_mem q).mp hq
        refine ⟨row,?_,hwidth⟩
        rw [hrows]
        exact List.mem_filter.mpr ⟨(ownerCalendarDescending_perm rows).mem_iff.mpr hr,
          decide_eq_true hpiece⟩
      · rintro ⟨row,hr,hwidth⟩
        have hpiece : row.piece=first.piece := by
          rw [hrows] at hr
          exact of_decide_eq_true (List.mem_filter.mp hr).2
        rw [←hwidth,←hpiece]
        exact row.occupied }
  Comp.bind (Comp.emitN .arrayRead 2
    (⟨(first.piece,group.val.2),rfl⟩ :
      {fields : Fin (auxGraph D cert).n × List (WidthCalendarRecord D cert) //
        fields=(first.piece,group.val.2)})) fun stored =>
    Comp.emitN .arrayWrite 3
      { piece := stored.val.1
        piece_mem := by rw [stored.property]; exact plan.piece_mem
        levels := stored.val.2
        level_piece := by rw [stored.property]; exact plan.level_piece
        coarse_to_fine := by rw [stored.property]; exact plan.coarse_to_fine
        complete := by rw [stored.property]; exact plan.complete }

theorem buildOwnerPiecePlan_cost (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q)
    (group : {g : ℕ × List (WidthCalendarRecord D cert) // g∈(buildOwnerCalendarPieceGroups rows).val}) :
    (buildOwnerPiecePlan rows hn complete group).cost=5 := by
  rfl

theorem buildOwnerPiecePlan_piece (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q)
    (group : {g : ℕ × List (WidthCalendarRecord D cert) // g∈(buildOwnerCalendarPieceGroups rows).val}) :
    (buildOwnerPiecePlan rows hn complete group).val.piece =
      (group.val.2.head (ownerCalendarPieceGroup_nonempty rows group.val group.property)).piece := rfl

noncomputable def collectOwnerPiecePlans (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q) :
    List {g : ℕ × List (WidthCalendarRecord D cert) // g∈(buildOwnerCalendarPieceGroups rows).val} →
      Comp (List (PieceCalendarPlan (D := D) (cert := cert)))
  | [] => Comp.pure []
  | group :: groups =>
      Comp.bind (buildOwnerPiecePlan rows hn complete group) fun plan =>
      Comp.bind (collectOwnerPiecePlans rows hn complete groups) fun remaining =>
        Comp.emit .arrayWrite (plan :: remaining)

theorem collectOwnerPiecePlans_val (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q)
    (groups : List {g : ℕ × List (WidthCalendarRecord D cert) // g∈(buildOwnerCalendarPieceGroups rows).val}) :
    (collectOwnerPiecePlans rows hn complete groups).val =
      groups.map (fun group => (buildOwnerPiecePlan rows hn complete group).val) := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
      simp only [collectOwnerPiecePlans,Comp.bind_val',Comp.emit_val,ih,List.map_cons]

theorem collectOwnerPiecePlans_cost (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q)
    (groups : List {g : ℕ × List (WidthCalendarRecord D cert) // g∈(buildOwnerCalendarPieceGroups rows).val}) :
    (collectOwnerPiecePlans rows hn complete groups).cost = 6*groups.length := by
  induction groups with
  | nil => rfl
  | cons group groups ih =>
      simp only [collectOwnerPiecePlans,Comp.bind_cost',buildOwnerPiecePlan_cost,
        Comp.emit_cost,ih,List.length_cons]
      omega

noncomputable def buildOwnerPiecePlans (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q) :
    Comp (List (PieceCalendarPlan (D := D) (cert := cert))) :=
  let run := buildOwnerCalendarPieceGroups rows
  Comp.bind (⟨⟨run.val,rfl⟩,run.trace⟩ : Comp {groups : List (ℕ × List (WidthCalendarRecord D cert)) //
    groups=run.val}) fun actual =>
    collectOwnerPiecePlans rows hn complete (actual.val.attach.map fun group =>
      ⟨group.val,(congrArg (fun groups=>group.val∈groups) actual.property).mp group.property⟩)

theorem buildOwnerPiecePlans_val (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q) :
    (buildOwnerPiecePlans rows hn complete).val =
      (buildOwnerCalendarPieceGroups rows).val.attach.map
        (fun group => (buildOwnerPiecePlan rows hn complete group).val) := by
  simp only [buildOwnerPiecePlans,Comp.bind_val',collectOwnerPiecePlans_val,List.map_map]
  apply List.map_congr_left
  intro group hg
  rfl

theorem ownerCalendarPieceGroup_coverage (rows : List (WidthCalendarRecord D cert))
    (row : WidthCalendarRecord D cert) (hr : row∈rows) :
    ∃group∈(buildOwnerCalendarPieceGroups rows).val,row∈group.2 := by
  have hd : row∈ownerCalendarDescending rows := (ownerCalendarDescending_perm rows).mem_iff.mpr hr
  have hp : row∈(pairCountingSort ownerCalendarPieceKey ownerCalendarOneKey
      (ownerCalendarDescending rows)).val := (pairCountingSort_perm _ _ _).mem_iff.mpr hd
  have hf : row∈(buildOwnerCalendarPieceGroups rows).val.flatMap Prod.snd := by
    change row∈(groupPairKeys ownerCalendarPieceKey ownerCalendarOneKey
      (ownerCalendarDescending rows)).val.flatMap Prod.snd
    rw [groupPairKeys_flatten]
    exact hp
  exact List.mem_flatMap.mp hf

theorem buildOwnerPiecePlans_complete (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q)
    (piece : Fin (auxGraph D cert).n) :
    piece∈((buildOwnerPiecePlans rows hn complete).val.map PieceCalendarPlan.piece) ↔
      piece∈graphPieceReps D cert := by
  constructor
  · intro hp
    obtain ⟨plan,hplan,rfl⟩ := List.mem_map.mp hp
    exact plan.piece_mem
  · intro hp
    have hq : qIdx D cert piece∈occupiedWidths D cert piece :=
      Finset.mem_image.mpr ⟨piece,self_mem_graphPieceOf D cert piece,rfl⟩
    obtain ⟨row,hr,hpiece,hwidth⟩ := (complete piece hp _).mp hq
    obtain ⟨group,hg,hmember⟩ := ownerCalendarPieceGroup_coverage rows row hr
    let attached : {g : ℕ × List (WidthCalendarRecord D cert) //
      g∈(buildOwnerCalendarPieceGroups rows).val} := ⟨group,hg⟩
    let first := group.2.head (ownerCalendarPieceGroup_nonempty rows group hg)
    have hfirst : first∈group.2 := List.head_mem _
    have hrow := ownerCalendarPieceGroup_rows rows group hg first hfirst
    have hpf : row.piece=first.piece := by
      rw [hrow] at hmember
      exact of_decide_eq_true (List.mem_filter.mp hmember).2
    rw [buildOwnerPiecePlans_val,List.map_map]
    exact List.mem_map.mpr ⟨attached,List.mem_attach _ _,
      (buildOwnerPiecePlan_piece rows hn complete attached).trans (hpf.symm.trans hpiece)⟩

theorem buildOwnerPiecePlan_piece_injective (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q)
    (left right : {g : ℕ × List (WidthCalendarRecord D cert) // g∈(buildOwnerCalendarPieceGroups rows).val})
    (he : (buildOwnerPiecePlan rows hn complete left).val.piece =
      (buildOwnerPiecePlan rows hn complete right).val.piece) : left=right := by
  let l := left.val.2.head (ownerCalendarPieceGroup_nonempty rows left.val left.property)
  let r := right.val.2.head (ownerCalendarPieceGroup_nonempty rows right.val right.property)
  have hl : l∈left.val.2 := List.head_mem _
  have hr : r∈right.val.2 := List.head_mem _
  have hp : l.piece=r.piece := he
  have hc1 := groupPairKeys_code_of_mem ownerCalendarPieceKey ownerCalendarOneKey
    (ownerCalendarDescending rows) left.val left.property l hl
  have hc2 := groupPairKeys_code_of_mem ownerCalendarPieceKey ownerCalendarOneKey
    (ownerCalendarDescending rows) right.val right.property r hr
  have hcode : left.val.1=right.val.1 := by
    rw [hc1,hc2]
    simp only [pairKeyCode,ownerCalendarPieceKey,ownerCalendarOneKey,hp]
  have hgnd := groupPairKeys_keys ownerCalendarPieceKey ownerCalendarOneKey (ownerCalendarDescending rows)
  have hleft := filter_groups_key (buildOwnerCalendarPieceGroups rows).val hgnd left.val left.property
  have hright := filter_groups_key (buildOwnerCalendarPieceGroups rows).val hgnd right.val right.property
  rw [hcode] at hleft
  apply Subtype.ext
  exact (List.cons.inj (hleft.symm.trans hright)).1

theorem buildOwnerPiecePlans_nodup (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q) :
    ((buildOwnerPiecePlans rows hn complete).val.map PieceCalendarPlan.piece).Nodup := by
  rw [buildOwnerPiecePlans_val,List.map_map]
  have hgnd := groupPairKeys_keys ownerCalendarPieceKey ownerCalendarOneKey (ownerCalendarDescending rows)
  have hgroups : (buildOwnerCalendarPieceGroups rows).val.Nodup := hgnd.of_map
  apply hgroups.attach.map_on
  intro left hl right hr he
  exact buildOwnerPiecePlan_piece_injective rows hn complete left right he

theorem buildOwnerCalendarPieceGroups_cost (rows : List (WidthCalendarRecord D cert)) :
    (buildOwnerCalendarPieceGroups rows).cost ≤ 200*((auxGraph D cert).n+rows.length+1) := by
  have hs := pairCountingSort_cost ownerCalendarPieceKey ownerCalendarWidthKey rows
  have hg := groupPairKeys_cost ownerCalendarPieceKey ownerCalendarOneKey (ownerCalendarDescending rows)
  have hlength : (ownerCalendarDescending rows).length=rows.length :=
    (ownerCalendarDescending_perm rows).length_eq
  have hsortedlength := (pairCountingSort_perm ownerCalendarPieceKey ownerCalendarWidthKey rows).length_eq
  simp only [buildOwnerCalendarPieceGroups,Comp.bind_cost',Comp.bind_val',reverseComp,
    Comp.emitN_cost,Comp.emitN_val]
  change (pairCountingSort ownerCalendarPieceKey ownerCalendarWidthKey rows).cost +
    ((pairCountingSort ownerCalendarPieceKey ownerCalendarWidthKey rows).val.length +
      (groupPairKeys ownerCalendarPieceKey ownerCalendarOneKey (ownerCalendarDescending rows)).cost) ≤ _
  rw [hsortedlength]
  simp only [hlength,Nat.clog_one_right] at hg
  omega

theorem ownerCalendarPieceGroups_count_le (rows : List (WidthCalendarRecord D cert)) :
    (buildOwnerCalendarPieceGroups rows).val.length ≤ rows.length := by
  have hflat := congrArg List.length (groupPairKeys_flatten ownerCalendarPieceKey ownerCalendarOneKey
    (ownerCalendarDescending rows))
  have hsort := (pairCountingSort_perm ownerCalendarPieceKey ownerCalendarOneKey
    (ownerCalendarDescending rows)).length_eq
  rw [hsort,(ownerCalendarDescending_perm rows).length_eq] at hflat
  have aux : ∀groups : List (ℕ × List (WidthCalendarRecord D cert)),
      (∀g∈groups,g.2≠[]) → groups.length≤(groups.map fun g=>g.2.length).sum := by
    intro groups
    induction groups with
    | nil => simp
    | cons g gs ih =>
        intro hg
        have hp := List.length_pos_iff.mpr (hg g List.mem_cons_self)
        have ht := ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg'))
        simp only [List.length_cons,List.map_cons,List.sum_cons]
        omega
  have hcount := aux (buildOwnerCalendarPieceGroups rows).val
    (ownerCalendarPieceGroup_nonempty rows)
  have hsum : ((buildOwnerCalendarPieceGroups rows).val.map fun g=>g.2.length).sum=rows.length := by
    change ((groupPairKeys ownerCalendarPieceKey ownerCalendarOneKey
      (ownerCalendarDescending rows)).val.map fun g=>g.2.length).sum=rows.length
    simpa only [List.length_flatMap,List.map_map,Function.comp_def] using hflat
  exact hcount.trans hsum.le

theorem buildOwnerPiecePlans_cost (rows : List (WidthCalendarRecord D cert))
    (hn : (rows.map (fun row=>(row.piece,row.q))).Nodup)
    (complete : ∀piece, piece∈graphPieceReps D cert → ∀q,
      q∈occupiedWidths D cert piece ↔ ∃row∈rows,row.piece=piece ∧ row.q=q) :
    (buildOwnerPiecePlans rows hn complete).cost ≤ 206*((auxGraph D cert).n+rows.length+1) := by
  have hg := buildOwnerCalendarPieceGroups_cost rows
  have hc := ownerCalendarPieceGroups_count_le rows
  unfold buildOwnerPiecePlans
  simp only [Comp.bind_cost',collectOwnerPiecePlans_cost,List.length_map,List.length_attach]
  change (buildOwnerCalendarPieceGroups rows).cost+6*(buildOwnerCalendarPieceGroups rows).val.length ≤ _
  omega

end SSSP.Auxiliary
