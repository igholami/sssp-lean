import SSSP.Auxiliary.OwnerWidthRowTable
import SSSP.Auxiliary.OwnerMarkerNetwork

/-! Consecutive marker arcs read from the retained per-piece merged chains. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (markers : OwnerMarkerArrays (D := D) (cert := cert))

def ownerChainNodeID (row : SharedPieceCalendar (D := D) (cert := cert))
    (hr : row ∈ markers.calendars) (node : CalendarMarker) (hn : node ∈ row.chain) : Fin markers.size :=
  ⟨node.2,(markers.calendars_labels row hr node hn).choose⟩

theorem ownerChainNodeID_label (row : SharedPieceCalendar (D := D) (cert := cert))
    (hr : row ∈ markers.calendars) (node : CalendarMarker) (hn : node ∈ row.chain) :
    markers.labels (ownerChainNodeID markers row hr node hn) = (row.piece,node.1) :=
  (markers.calendars_labels row hr node hn).choose_spec

noncomputable def readOwnerChainEdges
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hr : row ∈ markers.calendars) :
    (nodes : List CalendarMarker) → (∀node∈nodes,node∈row.chain) →
    Comp (List (Fin markers.size × Fin markers.size))
  | [], _ => Comp.pure []
  | [_], _ => Comp.pure []
  | a::b::rest, hn =>
    Comp.bind (Comp.emitN .arrayRead 2
      (ownerChainNodeID markers row hr a (hn a (by simp)),
       ownerChainNodeID markers row hr b (hn b (by simp)))) fun edge =>
    Comp.bind (readOwnerChainEdges row hr (b::rest)
      (fun n h => hn n (List.mem_cons_of_mem _ h))) fun tail =>
      Comp.emit .arrayWrite (edge::tail)

theorem readOwnerChainEdges_labels
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hr : row ∈ markers.calendars)
    (nodes : List CalendarMarker) (hn : ∀node∈nodes,node∈row.chain) :
    (readOwnerChainEdges markers row hr nodes hn).val.map
      (fun e => (markers.labels e.1,markers.labels e.2)) =
    (nodes.zip nodes.tail).map (fun e => ((row.piece,e.1.1),(row.piece,e.2.1))) := by
  induction nodes with
  | nil => rfl
  | cons a rest ih => cases rest with
    | nil => rfl
    | cons b rest =>
      simp only [readOwnerChainEdges,Comp.bind_val',Comp.emitN_val,Comp.emit_val,List.map_cons,
        ownerChainNodeID_label,ih,List.tail_cons,List.zip_cons_cons]

theorem readOwnerChainEdges_cost
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hr : row ∈ markers.calendars)
    (nodes : List CalendarMarker) (hn : ∀node∈nodes,node∈row.chain) :
    (readOwnerChainEdges markers row hr nodes hn).cost = 3*(nodes.length-1) := by
  induction nodes with
  | nil => rfl
  | cons a rest ih => cases rest with
    | nil => rfl
    | cons b rest =>
      simp only [readOwnerChainEdges,Comp.bind_cost',Comp.emitN_cost,Comp.emit_cost,ih,List.length_cons]
      omega

theorem readOwnerChainEdges_time_lt
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hr : row ∈ markers.calendars)
    (hsorted : (row.chain.map Prod.fst).Pairwise (· < ·))
    (edge : Fin markers.size × Fin markers.size)
    (he : edge ∈ (readOwnerChainEdges markers row hr row.chain (fun _ h => h)).val) :
    (markers.labels edge.1).2 < (markers.labels edge.2).2 := by
  have hm : (markers.labels edge.1,markers.labels edge.2) ∈
      (readOwnerChainEdges markers row hr row.chain (fun _ h => h)).val.map
        (fun e => (markers.labels e.1,markers.labels e.2)) := List.mem_map.mpr ⟨edge,he,rfl⟩
  rw [readOwnerChainEdges_labels] at hm
  obtain ⟨⟨a,c⟩,hac,heq⟩ := List.mem_map.mp hm
  obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hac
  have hiz := hi
  rw [List.length_zip,List.length_tail] at hiz
  have hib : i < row.chain.length := by
    omega
  have hic : i+1 < row.chain.length := by
    omega
  have ha : row.chain[i] = a := by
    simpa only [List.getElem_zip] using congrArg Prod.fst hget
  have hc : row.chain[i+1] = c := by
    simpa only [List.getElem_zip,List.getElem_tail] using congrArg Prod.snd hget
  have ht := List.pairwise_iff_getElem.mp hsorted i (i+1)
    (by simpa using hib) (by simpa using hic) (by omega)
  simp only [List.getElem_map,ha,hc] at ht
  have hl := congrArg (fun p : (Fin (auxGraph D cert).n × ℝ) × (Fin (auxGraph D cert).n × ℝ) => p.1.2) heq
  have hu := congrArg (fun p : (Fin (auxGraph D cert).n × ℝ) × (Fin (auxGraph D cert).n × ℝ) => p.2.2) heq
  exact hl ▸ hu ▸ ht

theorem ownerMarkerRow_valid
    (row : SharedPieceCalendar (D := D) (cert := cert)) (hr : row ∈ markers.calendars) :
    ∃plan∈markers.plans, SharedPieceCalendarValid markers.times plan row := by
  have h := markers.calendars_valid
  generalize markers.plans = ps at h ⊢
  generalize markers.calendars = rs at h hr
  induction h with
  | nil => cases hr
  | cons hhead htail ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_,List.mem_cons_self ..,hhead⟩
    · obtain ⟨p,hp,hvalid⟩ := ih hr
      exact ⟨p,List.mem_cons_of_mem _ hp,hvalid⟩

noncomputable def readAllOwnerChainEdges :
    (rows : List (SharedPieceCalendar (D := D) (cert := cert))) →
    (∀row∈rows,row∈markers.calendars) → Comp (List (Fin markers.size × Fin markers.size))
  | [], _ => Comp.pure []
  | row::rows, hr =>
    Comp.bind (readOwnerChainEdges markers row (hr row (List.mem_cons_self ..)) row.chain (fun _ h => h)) fun first =>
    Comp.bind (readAllOwnerChainEdges rows (fun r h => hr r (List.mem_cons_of_mem _ h))) fun tail =>
      appendOwnerRowLists first tail

theorem readAllOwnerChainEdges_time_lt
    (rows : List (SharedPieceCalendar (D := D) (cert := cert)))
    (hr : ∀row∈rows,row∈markers.calendars)
    (edge : Fin markers.size × Fin markers.size)
    (he : edge ∈ (readAllOwnerChainEdges markers rows hr).val) :
    (markers.labels edge.1).2 < (markers.labels edge.2).2 := by
  induction rows with
  | nil => cases he
  | cons row rows ih =>
    simp only [readAllOwnerChainEdges,Comp.bind_val',appendOwnerRowLists_val,List.mem_append] at he
    rcases he with he | he
    · obtain ⟨plan,_,hv⟩ := ownerMarkerRow_valid markers row (hr row (List.mem_cons_self ..))
      exact readOwnerChainEdges_time_lt markers row _ hv.sorted edge he
    · exact ih (fun r h => hr r (List.mem_cons_of_mem _ h)) he

theorem readAllOwnerChainEdges_cost
    (rows : List (SharedPieceCalendar (D := D) (cert := cert)))
    (hr : ∀row∈rows,row∈markers.calendars) :
    (readAllOwnerChainEdges markers rows hr).cost ≤ 5*(rows.map (fun r => r.chain.length)).sum := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons row rows ih =>
    have hk := congrArg List.length (readOwnerChainEdges_labels markers row
      (hr row (List.mem_cons_self ..)) row.chain (fun _ h => h))
    simp only [List.length_map,List.length_zip,List.length_tail] at hk
    have ht := ih (fun r h => hr r (List.mem_cons_of_mem _ h))
    simp only [readAllOwnerChainEdges,Comp.bind_cost',Comp.bind_val',appendOwnerRowLists_cost,
      readOwnerChainEdges_cost,List.map_cons,List.sum_cons]
    rw [hk]
    omega

theorem ownerMarkerLabels_injective : Function.Injective markers.labels := by
  obtain ⟨equiv,hlabels⟩ := markers.represents
  intro i j hij
  apply equiv.injective
  apply paperOwnerMarkerLabel_injective (D := D) (cert := cert)
  rw [hlabels,hlabels,hij]

theorem readAllOwnerChainEdges_length_le
    (rows : List (SharedPieceCalendar (D := D) (cert := cert)))
    (hr : ∀row∈rows,row∈markers.calendars) :
    (readAllOwnerChainEdges markers rows hr).val.length ≤ (rows.map (fun r => r.chain.length)).sum := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons row rows ih =>
    have hk := congrArg List.length (readOwnerChainEdges_labels markers row
      (hr row (List.mem_cons_self ..)) row.chain (fun _ h => h))
    simp only [List.length_map,List.length_zip,List.length_tail] at hk
    have ht := ih (fun r h => hr r (List.mem_cons_of_mem _ h))
    simp only [readAllOwnerChainEdges,Comp.bind_val',appendOwnerRowLists_val,List.length_append,
      List.map_cons,List.sum_cons]
    rw [hk]
    omega

end SSSP.Auxiliary
