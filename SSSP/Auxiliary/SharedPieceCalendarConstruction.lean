import SSSP.Auxiliary.CalendarMarkerIdentifiers
import SSSP.Auxiliary.WidthCalendarRecord
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

structure PieceCalendarPlan where
  piece : Fin (auxGraph D cert).n
  piece_mem : piece∈graphPieceReps D cert
  levels : List (WidthCalendarRecord D cert)
  level_piece : ∀level∈levels,level.piece=piece
  coarse_to_fine : levels.Pairwise (fun a b=>b.q<a.q)
  complete : ∀k,k∈occupiedWidths D cert piece ↔ ∃level∈levels,level.q=k

noncomputable def readWidthCalendarLevels : List (WidthCalendarRecord D cert)→Comp (List CalendarLevel)
  | [] => Comp.pure []
  | level::rest => Comp.bind (Comp.emitN .arrayRead 2 (level.width,level.count)) fun fields =>
    Comp.bind (readWidthCalendarLevels rest) fun tail =>
      Comp.emitN .arrayWrite 2 (fields::tail)

theorem readWidthCalendarLevels_val (levels : List (WidthCalendarRecord D cert)) :
    (readWidthCalendarLevels levels).val=levels.map (fun l=>(l.width,l.count)) := by
  induction levels with
  | nil => rfl
  | cons level rest ih => simp only [readWidthCalendarLevels,Comp.bind_val',Comp.emitN_val,ih,List.map_cons]

theorem readWidthCalendarLevels_cost (levels : List (WidthCalendarRecord D cert)) :
    (readWidthCalendarLevels levels).cost=4*levels.length := by
  induction levels with
  | nil => rfl
  | cons level rest ih => simp only [readWidthCalendarLevels,Comp.bind_cost',Comp.emitN_cost,ih,List.length_cons];omega

structure SharedPieceCalendar where
  piece : Fin (auxGraph D cert).n
  calendars : List SharedWidthCalendar
  chain : List CalendarMarker
  firstID : ℕ
  stopID : ℕ

abbrev PieceCalendarCollection := List (SharedPieceCalendar (D := D) (cert := cert)) × Array ℝ

/-- Each piece shares its own marker times; the global marker register array
is append-only, so identifiers belonging to different pieces are disjoint. -/
noncomputable def buildSharedPieceCalendars :
    List (PieceCalendarPlan (D := D) (cert := cert)) → Array ℝ → Comp (PieceCalendarCollection (D := D) (cert := cert))
  | [],store => Comp.pure ([],store)
  | plan::rest,store =>
    Comp.bind (Comp.emitN .arrayRead 2 (plan.piece,store.size)) fun before =>
    Comp.bind (readWidthCalendarLevels plan.levels) fun levels =>
    Comp.bind (buildSharedWidthCalendars levels [] store) fun merged =>
    Comp.bind (Comp.emit .arrayRead merged.2.2.size) fun stop =>
    Comp.bind (buildSharedPieceCalendars rest merged.2.2) fun after =>
      Comp.emitN .arrayWrite 5
        ({piece := before.1,calendars := merged.1,chain := merged.2.1,
          firstID := before.2,stopID := stop}::after.1,after.2)

theorem buildSharedPieceCalendars_store_prefix
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    store.toList.IsPrefix (buildSharedPieceCalendars plans store).val.2.toList := by
  induction plans generalizing store with
  | nil => exact List.prefix_refl _
  | cons plan rest ih =>
    have hp := buildSharedWidthCalendars_store_prefix (readWidthCalendarLevels plan.levels).val [] store
    have hr := ih (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val.2.2
    simpa only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val] using hp.trans hr

structure SharedPieceCalendarValid (store : Array ℝ)
    (plan : PieceCalendarPlan (D := D) (cert := cert)) (out : SharedPieceCalendar (D := D) (cert := cert)) : Prop where
  piece : out.piece=plan.piece
  valid : CalendarStoreValid store out.chain
  sorted : (out.chain.map Prod.fst).Pairwise (· < ·)
  calendars : List.Forall₂ (SharedCalendarEntryValid store)
    (plan.levels.map (fun l=>(l.width,l.count))) out.calendars
  lower : ∀node∈out.chain,out.firstID≤node.2
  upper : ∀node∈out.chain,node.2<out.stopID
  count : out.stopID=out.firstID+out.chain.length


theorem WidthCalendarRecord.width_pos (row : WidthCalendarRecord D cert) : 0<row.width := by
  rw [row.width_eq]
  exact gridVal_pos D cert ((mem_nonRootVerts_iff D cert row.piece).mp
    (graphPieceReps_subset_nonRoot D cert row.piece_mem)) row.q

theorem SharedPieceCalendarValid.mono {store after : Array ℝ}
    {plan : PieceCalendarPlan (D := D) (cert := cert)}
    {out : SharedPieceCalendar (D := D) (cert := cert)}
    (hp : store.toList.IsPrefix after.toList) (h : SharedPieceCalendarValid store plan out) :
    SharedPieceCalendarValid after plan out := by
  refine ⟨h.piece,?_,h.sorted,?_,h.lower,h.upper,h.count⟩
  · intro node hn
    exact CalendarReads.mono hp _ _ (h.valid node hn)
  · exact h.calendars.imp (fun level entry hv=>SharedCalendarEntryValid.mono hp level entry hv)

theorem buildSharedPieceCalendars_correct
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    List.Forall₂ (SharedPieceCalendarValid (buildSharedPieceCalendars plans store).val.2)
      plans (buildSharedPieceCalendars plans store).val.1 := by
  induction plans generalizing store with
  | nil => exact List.Forall₂.nil
  | cons plan rest ih =>
    let levels := (readWidthCalendarLevels plan.levels).val
    let merged := (buildSharedWidthCalendars levels [] store).val
    have hpositive : ∀l∈levels,0<l.1 := by
      intro l hl
      simp only [levels,readWidthCalendarLevels_val] at hl
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hl
      exact row.width_pos
    have hm := buildSharedWidthCalendars_correct levels [] store hpositive
      List.Pairwise.nil (by intro node hn;cases hn)
    have hprefix := buildSharedPieceCalendars_store_prefix rest merged.2.2
    have hr := ih merged.2.2
    have hhead : SharedPieceCalendarValid merged.2.2 plan
        {piece := plan.piece,calendars := merged.1,chain := merged.2.1,
          firstID := store.size,stopID := merged.2.2.size} := by
      refine ⟨rfl,hm.1,hm.2.1,?_,?_,?_,?_⟩
      · simpa only [merged,levels,readWidthCalendarLevels_val] using hm.2.2.1
      · exact buildSharedWidthCalendars_ids_ge levels [] store store.size (Nat.le_refl _) (by simp)
      · intro node hn
        exact (hm.1 node hn).choose
      · have hc := hm.2.2.2
        simpa only [List.length_nil,Nat.add_zero] using hc
    have hhead' := hhead.mono hprefix
    simpa only [buildSharedPieceCalendars,Comp.bind_val',Comp.emitN_val,Comp.emit_val,
      levels,merged] using List.Forall₂.cons hhead' hr

theorem PieceCalendarPlan.levels_pos (plan : PieceCalendarPlan (D := D) (cert := cert)) :
    ∀l∈(readWidthCalendarLevels plan.levels).val,0<l.1 := by
  intro l hl
  simp only [readWidthCalendarLevels_val] at hl
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hl
  exact row.width_pos

theorem PieceCalendarPlan.levels_refine (plan : PieceCalendarPlan (D := D) (cert := cert)) :
    ((readWidthCalendarLevels plan.levels).val).Pairwise CalendarLevelRefines := by
  rw [readWidthCalendarLevels_val,List.pairwise_map]
  apply plan.coarse_to_fine.imp_of_mem
  intro a b ha hb hq
  refine ⟨2^(a.q-b.q),?_⟩
  rw [a.width_eq,b.width_eq,plan.level_piece a ha,plan.level_piece b hb]
  simp only [gridVal,Nat.cast_pow,Nat.cast_ofNat]
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hq.le]

def pieceCalendarWork (plan : PieceCalendarPlan (D := D) (cert := cert)) : ℕ :=
  (plan.levels.map (fun row=>row.count+1)).sum

theorem pieceCalendarWork_ge_length (plan : PieceCalendarPlan (D := D) (cert := cert)) :
    plan.levels.length≤pieceCalendarWork plan := by
  unfold pieceCalendarWork
  induction plan.levels with
  | nil => simp
  | cons row rest ih => simp only [List.length_cons,List.map_cons,List.sum_cons];omega

theorem buildSharedPieceCalendars_cost
    (plans : List (PieceCalendarPlan (D := D) (cert := cert))) (store : Array ℝ) :
    (buildSharedPieceCalendars plans store).cost ≤
      36*(plans.map pieceCalendarWork).sum+8*plans.length := by
  induction plans generalizing store with
  | nil => simp only [buildSharedPieceCalendars,Comp.pure_cost,List.map_nil,List.sum_nil,List.length_nil];omega
  | cons plan rest ih =>
    have hm := buildSharedWidthCalendars_cost (readWidthCalendarLevels plan.levels).val [] store
      plan.levels_pos List.Pairwise.nil plan.levels_refine (by simp)
    have hl := pieceCalendarWork_ge_length plan
    have hr := ih (buildSharedWidthCalendars (readWidthCalendarLevels plan.levels).val [] store).val.2.2
    have he : (((readWidthCalendarLevels plan.levels).val).map (fun l=>l.2+1)).sum=pieceCalendarWork plan := by
      simp only [readWidthCalendarLevels_val,List.map_map,pieceCalendarWork]
      rfl
    rw [he] at hm
    simp only [buildSharedPieceCalendars,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,
      Comp.emitN_val,Comp.emit_cost,Comp.emit_val,readWidthCalendarLevels_cost,
      List.map_cons,List.sum_cons,List.length_cons]
    omega
end SSSP.Auxiliary
