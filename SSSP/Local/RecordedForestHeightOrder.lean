import SSSP.Local.RecordedJoinForest
import SSSP.Primitives.KruskalHeightMonotonicity
import SSSP.Primitives.KruskalPositiveParents
import SSSP.Local.RoundedForestHeights

/-! Parent and ancestor height order for the actual sorted-event forest. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

 theorem RecordedJoinForest.height_parent {n : ℕ} (source : RecordedJoinForest n)
    (hn : ∀r∈source.records,0≤r.2.2)
    (u p : Fin (n+(sortLocalJoinRecords source.records).val.length))
    (hp : source.forest.parent u=some p) : source.merges.height u≤source.merges.height p := by
  rw [source.parent_eq,source.merges_eq] at hp
  rw [source.merges_eq]
  have hs : ∀r∈(sortLocalJoinRecords source.records).val,0≤r.2.2 := fun r hr=>
    hn r ((SSSP.Routing.mergeSortComp_perm _ source.records).mem_iff.mp hr)
  change (buildKruskalMerges (buildEnumeratedKruskalLeaves _).val (enumerateKruskalEvents _).val).val.height u≤_
  change (buildKruskalMerges (buildEnumeratedKruskalLeaves _).val (enumerateKruskalEvents _).val).val.parent u=some p at hp
  exact buildKruskalMerges_heights_monotone _ _ (enumerateKruskalEvents_order _)
    (enumerateKruskalEvents_weight_order _ (sortLocalJoinRecords_sorted _))
    (by rw [buildEnumeratedKruskalLeaves_val];exact enumerateKruskalEvents_leaf_floor _)
    (enumerateKruskalEvents_nonneg _ hs) u p hp

 theorem RecordedJoinForest.leaf_height_zero {n : ℕ} (source : RecordedJoinForest n)
    (hn : ∀r∈source.records,0≤r.2.2) (r : Fin n) :
    source.merges.height (enumeratedKruskalLeaf (sortLocalJoinRecords source.records).val r)=0 := by
  have hh := (source.threshold hn r r 0 (le_refl 0)).mpr Relation.ReflTransGen.refl
  have hle : source.merges.height (enumeratedKruskalLeaf (sortLocalJoinRecords source.records).val r)≤0 := by
    simpa only [forestBottleneckValue,source.forest.lca_self,WithTop.coe_le_coe] using hh
  exact le_antisymm hle (source.height_nonnegative hn _)

 theorem RecordedJoinForest.parent_height_positive {n : ℕ} (source : RecordedJoinForest n)
    (hn : ∀r∈source.records,0<r.2.2)
    (u p : Fin (n+(sortLocalJoinRecords source.records).val.length))
    (hp : source.forest.parent u=some p) : 0<source.merges.height p := by
  rw [source.parent_eq,source.merges_eq] at hp
  rw [source.merges_eq]
  have hs : ∀r∈(sortLocalJoinRecords source.records).val,0<r.2.2 := fun r hr=>
    hn r ((SSSP.Routing.mergeSortComp_perm _ source.records).mem_iff.mp hr)
  change (buildKruskalMerges (buildEnumeratedKruskalLeaves _).val (enumerateKruskalEvents _).val).val.parent u=some p at hp
  change 0<(buildKruskalMerges (buildEnumeratedKruskalLeaves _).val (enumerateKruskalEvents _).val).val.height p
  apply buildKruskalMerges_parent_height_pos _ _ _ u p hp
  intro e he
  have he' : (e.src,e.dst,e.weight)∈(sortLocalJoinRecords source.records).val := by
    have hm : (e.src,e.dst,e.weight)∈((enumerateKruskalEvents (sortLocalJoinRecords source.records).val).val.map
        (fun event=>(event.src,event.dst,event.weight))) := List.mem_map.mpr ⟨e,he,rfl⟩
    simpa only [enumerateKruskalEvents_records] using hm
  exact hs _ he'

 theorem forestHeight_ancestor {k : ℕ} (F : RootedForest k) (height : Fin k→ℝ)
    (hm : ∀u p,F.parent u=some p→height u≤height p)
    (a v : Fin k) (ha : F.IsAncestor a v) : height v≤height a := by
  induction hd : F.depth v using Nat.strong_induction_on generalizing v with
  | h depth ih=>
    by_cases he : a=v
    · subst v;exact le_rfl
    · cases hp : F.parent v with
      | none=>
        have hzero := F.depth_root v hp
        have heq : F.depth a=F.depth v := by have hh:=ha.1;omega
        exact False.elim (he (F.isAncestor_of_eq_depth ha (F.isAncestor_refl v) heq))
      | some p=>
        have hdp := F.depth_parent v p hp
        have hlt : F.depth p<depth := by omega
        exact (hm v p hp).trans (ih (F.depth p) hlt p
          (F.isAncestor_of_parent_ne hp ha he) rfl)

 theorem RecordedJoinForest.height_ancestor {n : ℕ} (source : RecordedJoinForest n)
    (hn : ∀r∈source.records,0≤r.2.2)
    (a v : Fin (n+(sortLocalJoinRecords source.records).val.length))
    (ha : source.forest.IsAncestor a v) : source.merges.height v≤source.merges.height a :=
  forestHeight_ancestor source.forest source.merges.height (source.height_parent hn) a v ha

end SSSP.Local
