import SSSP.Local.HierarchyRankWitnesses

/-! Execute hierarchy-link projection through retained LCA/LA tables. Each
eligible link is assigned to its unique sibling group, with its original ID. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {m states k : ℕ} (F : RootedForest k) (queries : TreeQueryIndex F)
 (height : Fin k→ℝ) (leaf : Fin states→Fin k)
 (src dst : Fin m→Fin states) (weight : Fin m→ℝ)

noncomputable def hierarchyLinkProjectionSpec (e : Fin m) : Option (HierarchyRankRecord m k) :=
 (hierarchyRankProjectionSpec F (fun _ =>1) leaf src dst (fun _ =>0) e).bind fun record =>
   match record.group with
   | none =>none
   | some C =>if weight e≤height C+height C then some record else none

noncomputable def projectHierarchyLink (e : Fin m) : Comp (Option (HierarchyRankRecord m k)) :=
 Comp.bind (projectHierarchyRankArc F queries (fun _ =>1) leaf src dst (fun _ =>0) e) fun record =>
 Comp.bind (Comp.emit .branch record) fun record =>match record with
 | none =>Comp.pure none
 | some record =>
   Comp.bind (Comp.emit .branch record.group) fun group =>match group with
   | none =>Comp.pure none
   | some C =>
     Comp.bind (Comp.emit .arrayRead (weight e)) fun w =>
     Comp.bind (Comp.emit .arrayRead (height C)) fun h =>
     Comp.bind (Comp.realAdd h h) fun limit =>
     Comp.bind (Comp.realLe w limit) fun eligible =>
     Comp.bind (Comp.emit .branch eligible) fun eligible =>
       if eligible then Comp.emit .arrayWrite (some record) else Comp.pure none

theorem projectHierarchyLink_val (e : Fin m) :
 (projectHierarchyLink F queries height leaf src dst weight e).val=
 hierarchyLinkProjectionSpec F height leaf src dst weight e := by
 simp only [projectHierarchyLink,Comp.bind_val',Comp.emit_val,projectHierarchyRankArc_val,
   hierarchyLinkProjectionSpec]
 cases hierarchyRankProjectionSpec F (fun _ =>1) leaf src dst (fun _ =>0) e with
 | none =>rfl
 | some record =>
   cases hg : record.group with
   | none =>simp [hg,Comp.bind_val',Comp.emit_val,Comp.pure_val]
   | some C =>
     by_cases hw : weight e≤height C+height C <;>
       simp [hg,hw,Comp.bind_val',Comp.emit_val,Comp.realAdd,Comp.realLe,Comp.pure_val]

theorem projectHierarchyLink_cost (e : Fin m) :
 (projectHierarchyLink F queries height leaf src dst weight e).cost≤50*treeQueryOverhead+33 := by
 have hp := projectHierarchyRankArc_cost F queries (fun _ =>1) leaf src dst (fun _ =>0) e
 simp only [projectHierarchyLink,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
 cases (projectHierarchyRankArc F queries (fun _ =>1) leaf src dst (fun _ =>0) e).val with
 | none =>simp only [Comp.pure_cost];omega
 | some record =>
   cases hg : record.group with
   | none =>simp only [hg,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost];omega
   | some C =>
     simp only [hg,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.realAdd_cost,Comp.realAdd_val,Comp.realLe_cost]
     by_cases hw : weight e≤height C+height C <;>
       simp only [Comp.realLe,Comp.emit_val,hw,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,Comp.emit_cost,Comp.pure_cost] <;> omega

theorem hierarchyLinkProjectionSpec_witness (e : Fin m) (record : HierarchyRankRecord m k)
 (he : hierarchyLinkProjectionSpec F height leaf src dst weight e=some record) :
 ∃C,record.group=some C ∧F.parent record.source=some C ∧F.parent record.target=some C ∧
  F.IsAncestor record.source (leaf (src e)) ∧F.IsAncestor record.target (leaf (dst e)) ∧
  record.source≠record.target ∧record.origin=e ∧weight e≤height C+height C := by
 unfold hierarchyLinkProjectionSpec at he
 cases hp : hierarchyRankProjectionSpec F (fun _ =>1) leaf src dst (fun _ =>0) e with
 | none =>simp only [hp,Option.bind_none] at he;cases he
 | some candidate =>
   simp only [hp,Option.bind_some] at he
   cases hg : candidate.group with
   | none =>simp only [hg] at he;cases he
   | some C =>
     simp only [hg] at he
     split_ifs at he with hw
     · cases he
       have hs := hierarchyRankProjectionSpec_witness F (fun _ =>1) leaf src dst (fun _ =>0) e record hp
       exact ⟨C,hg,hs.1.trans hg,hs.2.1.trans hg,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2.1,hw⟩

theorem hierarchyLinkProjectionSpec_complete (e : Fin m) (C a b : Fin k)
 (ha : F.parent a=some C) (hb : F.parent b=some C) (hne : a≠b)
 (hs : F.IsAncestor a (leaf (src e))) (ht : F.IsAncestor b (leaf (dst e)))
 (hw : weight e≤height C+height C) :
 hierarchyLinkProjectionSpec F height leaf src dst weight e=some ⟨some C,a,b,e⟩ := by
 unfold hierarchyLinkProjectionSpec
 rw [hierarchyRankProjectionSpec_light F (fun _ =>1) leaf src dst (fun _ =>0) e C a b ha hb hne hs ht (by norm_num)]
 simp only [Option.bind_some,hw,ite_true]
end SSSP.Local
