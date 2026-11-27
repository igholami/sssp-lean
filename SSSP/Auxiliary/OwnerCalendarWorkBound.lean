import SSSP.Auxiliary.OwnerSharedMarkerPreparation
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

private theorem sumMap_mono {α : Type} (xs : List α) (f g : α→ℕ)
    (h : ∀x∈xs,f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
      have hh:=h x List.mem_cons_self
      have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons,List.sum_cons]
      omega

theorem ownerPieceCalendarWork_le (plan : PieceCalendarPlan (D := D) (cert := cert)) :
    pieceCalendarWork plan≤2*∑q∈occupiedWidths D cert plan.piece,cellCount D cert plan.piece q := by
  have horder : (plan.levels.map WidthCalendarRecord.q).Pairwise (fun a b : ℕ=>b<a) := by
    simpa only [List.pairwise_map] using plan.coarse_to_fine
  have hnd : (plan.levels.map WidthCalendarRecord.q).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (horder.imp (fun h=>Nat.ne_of_gt h))
  have hkeys : (plan.levels.map WidthCalendarRecord.q).toFinset=occupiedWidths D cert plan.piece := by
    ext q
    simp only [List.mem_toFinset,List.mem_map]
    exact (plan.complete q).symm
  have hcount : (plan.levels.map (fun row=>row.count)).sum=
      ∑q∈occupiedWidths D cert plan.piece,cellCount D cert plan.piece q := by
    rw [←hkeys,List.sum_toFinset _ hnd,List.map_map]
    simp only [Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro row hr
    exact row.count_eq.trans (by rw [plan.level_piece row hr])
  have hsum:=sumMap_mono plan.levels (fun row=>row.count+1) (fun row=>2*row.count) (by
    intro row hr
    have hpos : 1≤row.count:=by
      rw [row.count_eq]
      exact cellCount_pos_of_occupied D cert row.occupied
    omega)
  have hmul : (plan.levels.map (fun row=>2*row.count)).sum=
      2*(plan.levels.map (fun row=>row.count)).sum := by
    induction plan.levels with
    | nil=>simp
    | cons row rest ih=>simp only [List.map_cons,List.sum_cons] at *;omega
  change (plan.levels.map (fun row=>row.count+1)).sum≤_
  rw [hmul,hcount] at hsum
  exact hsum

theorem ownerCalendarPlans_work_le (plans : List (PieceCalendarPlan (D := D) (cert := cert)))
    (hn : (plans.map PieceCalendarPlan.piece).Nodup) :
    (plans.map pieceCalendarWork).sum≤1056*G.n := by
  let bound := fun piece=>2*∑q∈occupiedWidths D cert piece,cellCount D cert piece q
  have hs:=sumMap_mono plans pieceCalendarWork (fun p=>bound p.piece)
    (fun p _=>ownerPieceCalendarWork_le p)
  have he : (plans.map (fun p=>bound p.piece)).sum=
      ∑piece∈(plans.map PieceCalendarPlan.piece).toFinset,bound piece := by
    rw [List.sum_toFinset _ hn,List.map_map]
    rfl
  have hsub : (plans.map PieceCalendarPlan.piece).toFinset⊆graphPieceReps D cert := by
    intro piece hp
    obtain ⟨plan,hplan,hpiece⟩:=List.mem_map.mp (List.mem_toFinset.mp hp)
    exact hpiece ▸ plan.piece_mem
  have hb:=Finset.sum_le_sum_of_subset hsub (f:=bound)
  have ht:=total_cells_le D cert
  rw [he] at hs
  calc
    (plans.map pieceCalendarWork).sum≤∑piece∈graphPieceReps D cert,bound piece:=hs.trans hb
    _=2*(∑piece∈graphPieceReps D cert,∑q∈occupiedWidths D cert piece,cellCount D cert piece q):=by
      exact (Finset.mul_sum _ _ _).symm
    _≤1056*G.n:=by omega
end SSSP.Auxiliary
