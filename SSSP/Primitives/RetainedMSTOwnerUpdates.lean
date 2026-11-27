import SSSP.Primitives.RetainedMSTPassState
import SSSP.Primitives.MSTIncidenceDenotation

/-! Erased owner-map/termination analysis of the actual addressed owner write.
No unvisited-set cardinality is computed by the runtime algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

@[simp] theorem decodeMSTOwner_none (code : ℕ) : decodeMSTOwner code=none ↔code=0 :=by
  by_cases zero : code=0 <;>simp [decodeMSTOwner,zero]

theorem unvisitedCount_update {n : ℕ} (visited : Fin n→Option ℕ) (vertex : Fin n) (growth : ℕ)
    (unseen : visited vertex=none) :
    unvisitedCount (Function.update visited vertex (some growth))+1=unvisitedCount visited :=by
  let after:=Function.update visited vertex (some growth)
  have here : after vertex=some growth :=Function.update_self ..
  have other : ∀node,node≠vertex→after node=visited node :=fun node different=>Function.update_of_ne different ..
  unfold unvisitedCount
  have same : Finset.univ.filter (fun node=>(visited node).isNone)=
      insert vertex (Finset.univ.filter fun node=>(after node).isNone) :=by
    ext node
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    by_cases equal : node=vertex
    · subst node;simp [unseen]
    · simp [other node equal,equal]
  rw [same,Finset.card_insert_of_notMem]
  simp [here]

namespace RetainedMSTPassState
variable {capacity : ℕ} {G : Multigraph} {Q : QuotientGraph G} {live : List (ScalarSpan capacity)}

 theorem mark_owner_view (state : RetainedMSTPassState Q live) (vertex : Fin Q.H.n)
    (code growth : ℕ) (fits : code≤Q.H.n) (code_eq : code=growth+1) :
    mstOwnerView (state.mark vertex code fits).val.visited=
      Function.update (mstOwnerView state.visited) vertex (some growth) :=by
  have decoded : decodeMSTOwner code=some growth :=(decodeMSTOwner_eq _ _).mpr code_eq
  funext node
  simp only [mark,mstOwnerView,writeRetainedScalar_at]
  by_cases same : node=vertex
  · subst node;simp [decoded]
  · have reverse : vertex≠node:=Ne.symm same
    simp [same,reverse,mstOwnerView]

 theorem mark_unvisited_count (state : RetainedMSTPassState Q live) (vertex : Fin Q.H.n)
    (code growth : ℕ) (fits : code≤Q.H.n) (code_eq : code=growth+1)
    (unseen : (state.readOwner vertex).val=0) :
    unvisitedCount (mstOwnerView (state.mark vertex code fits).val.visited)+1=
      unvisitedCount (mstOwnerView state.visited) :=by
  rw [mark_owner_view state vertex code growth fits code_eq]
  apply unvisitedCount_update
  apply (decodeMSTOwner_none _).mpr
  exact (readRetainedScalar_val state.visited state.visited_owned vertex).symm.trans unseen
end RetainedMSTPassState
end SSSP.Primitives
