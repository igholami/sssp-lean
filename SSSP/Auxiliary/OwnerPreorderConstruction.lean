import SSSP.Auxiliary.FamilySchedule
import SSSP.Primitives.DFSPreorder
import SSSP.Primitives.ParentOrder
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (children : Fin (auxGraph D cert).n → List (Fin (auxGraph D cert).n))
 (hchildren : ∀v,children v=(List.finRange (auxGraph D cert).n).filter
   (fun u=>decide ((auxRooted D cert).parent u=some v)))

include hchildren in
theorem preorderList_auxSubtree (fuel : ℕ) (v : Fin (auxGraph D cert).n) :
 preorderList children (fuel+1) v=auxSubtreeOrder D cert fuel v := by
 induction fuel generalizing v with
 | zero =>
   simp only [preorderList]
   change v::(children v).flatMap (fun _=>[])=[v]
   simp
 | succ fuel ih =>
   have hfun : preorderList children (fuel+1)=auxSubtreeOrder D cert fuel := funext ih
   change v::(children v).flatMap (preorderList children (fuel+1))=
     v::((List.finRange (auxGraph D cert).n).filter
       (fun u=>decide ((auxRooted D cert).parent u=some v))).flatMap (auxSubtreeOrder D cert fuel)
   rw [hfun,hchildren v]

noncomputable def buildOwnerPreorder : Comp {vs : List (Fin (auxGraph D cert).n) // vs=auxPreorder D cert} :=
 let run := dfsPrepend children ((auxGraph D cert).n+1) (auxRoot D cert) []
 {val := ⟨run.val,by
   have h := (dfsPrepend_val_and_cost children ((auxGraph D cert).n+1)).1 (auxRoot D cert) []
   rw [List.append_nil,preorderList_auxSubtree children hchildren] at h
   exact h.1⟩,
  trace := run.trace}

theorem buildOwnerPreorder_cost : (buildOwnerPreorder children hchildren).cost ≤ 2*(auxGraph D cert).n := by
 have h := (dfsPrepend_val_and_cost children ((auxGraph D cert).n+1)).1 (auxRoot D cert) []
 rw [preorderList_auxSubtree children hchildren] at h
 have hl : (auxPreorder D cert).length ≤ (auxGraph D cert).n := by
   simpa only [Fintype.card_fin] using (auxPreorder_nodup D cert).length_le_card
 change (dfsPrepend children ((auxGraph D cert).n+1) (auxRoot D cert) []).cost ≤ _
 exact h.2.trans (Nat.mul_le_mul_left 2 hl)

theorem parentArcChildren_list {n : ℕ} (parent : Fin n → Option (Fin n))
 (vs : List (Fin n)) (p : Fin n) :
 ((vs.filterMap (fun v=>(parent v).map (fun q=>(q,v)))).filter (fun e=>decide (e.1=p))).map Prod.snd =
 vs.filter (fun v=>decide (parent v=some p)) := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
   cases hp : parent v with
   | none => simp [hp,ih]
   | some q =>
     by_cases hq : q=p <;> simp [hp,hq,ih]

theorem buildParentGraph_children {n : ℕ} (parent : Fin n → Option (Fin n)) (p : Fin n) :
 (buildParentGraph parent).val.adj p=(List.finRange n).filter (fun v=>decide (parent v=some p)) := by
 change ((buildDirectedAdjacency Prod.fst Prod.snd
   (collectParentArcs parent (List.finRange n)).val).val p)=_
 rw [buildDirectedAdjacency_val,collectParentArcs_val]
 exact parentArcChildren_list parent _ p

noncomputable def buildOwnerPreorderFromParents
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 Comp {vs : List (Fin (auxGraph D cert).n) // vs=auxPreorder D cert} :=
 let run := buildParentGraph parent
 Comp.bind (⟨⟨run.val,buildParentGraph_children parent⟩,run.trace⟩ :
   Comp {data : ParentGraphData parent // ∀v,data.adj v=
     (List.finRange (auxGraph D cert).n).filter (fun u=>decide (parent u=some v))}) fun actual =>
 buildOwnerPreorder actual.val.adj (fun v=>(actual.property v).trans
   (congrArg (fun par : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n)=>
     (List.finRange (auxGraph D cert).n).filter (fun u=>decide (par u=some v))) hparent))

theorem buildOwnerPreorderFromParents_cost
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 (buildOwnerPreorderFromParents parent hparent).cost ≤ 9*(auxGraph D cert).n := by
 have hp := buildParentGraph_cost parent
 have hc : ∀(actual : {data : ParentGraphData parent // ∀v,data.adj v=
     (List.finRange (auxGraph D cert).n).filter (fun u=>decide (parent u=some v))}),
   (buildOwnerPreorder actual.val.adj (fun v=>(actual.property v).trans
     (congrArg (fun par : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n)=>
       (List.finRange (auxGraph D cert).n).filter (fun u=>decide (par u=some v))) hparent))).cost ≤
     2*(auxGraph D cert).n := fun actual=>buildOwnerPreorder_cost _ _
 unfold buildOwnerPreorderFromParents
 rw [Comp.bind_cost']
 exact (Nat.add_le_add hp (hc _)).trans (by omega)

end SSSP.Auxiliary
