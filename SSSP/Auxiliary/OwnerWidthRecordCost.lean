import SSSP.Auxiliary.OwnerWidthGrouping
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalAtomRuntime (D := D) (cert := cert))

theorem ownerWidthGroups_count_le : (buildOwnerWidthGroups data).val.length≤(auxGraph D cert).n := by
  have aux : ∀groups : List (ℕ × List (OwnerWidthKey (D := D) (cert := cert))),
      (∀g∈groups,g.2≠[]) → groups.length≤(groups.map fun g=>g.2.length).sum := by
    intro groups
    induction groups with
    | nil=>simp
    | cons g gs ih=>
        intro hg
        have hp:=List.length_pos_iff.mpr (hg g List.mem_cons_self)
        have ht:=ih (fun row hrow=>hg row (List.mem_cons_of_mem _ hrow))
        simp only [List.length_cons,List.map_cons,List.sum_cons]
        omega
  exact (aux (buildOwnerWidthGroups data).val (groupPairKeys_nonempty widthKeyPiece widthKeyIndex
    (buildOwnerWidthKeys data).val)).trans (ownerWidthGroups_member_total data)

theorem buildOwnerWidthCalendarRecords_length :
    (buildOwnerWidthCalendarRecords data).val.length≤(auxGraph D cert).n := by
  rw [buildOwnerWidthCalendarRecords_val,List.length_map,List.length_attach]
  exact ownerWidthGroups_count_le data

theorem buildOwnerWidthCalendarRecords_cost :
    (buildOwnerWidthCalendarRecords data).cost≤310*((auxGraph D cert).n+1) := by
  have hg:=buildOwnerWidthGroups_cost data
  have hn:=ownerWidthGroups_count_le data
  have hs:=ownerWidthGroups_member_total data
  have hm : ((buildOwnerWidthGroups data).val.attach.map
      (fun group=>group.val.2.length)) =
      (buildOwnerWidthGroups data).val.map (fun group=>group.2.length) :=
    @List.attach_map_val (ℕ × List (OwnerWidthKey (D := D) (cert := cert))) ℕ
      (buildOwnerWidthGroups data).val (fun group=>group.2.length)
  unfold buildOwnerWidthCalendarRecords
  simp only [Comp.bind_cost',collectOwnerWidthRecords_cost,List.length_map,List.length_attach,List.map_map]
  simp only [Function.comp_def]
  rw [hm]
  change (buildOwnerWidthGroups data).cost+
    (4*((buildOwnerWidthGroups data).val.map fun group=>group.2.length).sum+
      6*(buildOwnerWidthGroups data).val.length)≤_
  omega
end SSSP.Auxiliary
