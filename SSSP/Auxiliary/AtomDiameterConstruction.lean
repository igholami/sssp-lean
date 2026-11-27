import SSSP.Auxiliary.PreparedAtom
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

noncomputable def sumSelectedWeights {m : ℕ} (weight : Fin m → ℝ) : List (Fin m) → Comp ℝ
 | [] => Comp.emit .realZero 0
 | e::es => Comp.bind (sumSelectedWeights weight es) fun tail =>
   Comp.bind (Comp.emit .arrayRead (weight e)) fun value => Comp.realAdd value tail

theorem sumSelectedWeights_val {m : ℕ} (weight : Fin m → ℝ) (es : List (Fin m)) :
 (sumSelectedWeights weight es).val=(es.map weight).sum := by
 induction es with
 | nil => rfl
 | cons e es ih => simp [sumSelectedWeights,Comp.bind_val',Comp.emit_val,Comp.realAdd_val,ih]

theorem sumSelectedWeights_cost {m : ℕ} (weight : Fin m → ℝ) (es : List (Fin m)) :
 (sumSelectedWeights weight es).cost=2*es.length+1 := by
 induction es with
 | nil => rfl
 | cons e es ih => simp [sumSelectedWeights,Comp.bind_cost',Comp.emit_cost,Comp.realAdd_cost,ih]; omega

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 {c : Fin (auxGraph D cert).n} (prepared : PreparedAtom (D := D) (cert := cert) c)

noncomputable def buildAtomDiameter : Comp {value : ℝ // value=atomTreeWeight D cert c} :=
 let run := sumSelectedWeights prepared.graph.w prepared.selected
 have hs : run.val=prepared.tree.totalWeight := by
   rw [sumSelectedWeights_val]
   calc
    _=∑e∈prepared.selected.toFinset,prepared.graph.w e :=
      (List.sum_toFinset prepared.graph.w prepared.selected_nodup).symm
    _=prepared.tree.totalWeight := by rw [prepared.selected_spec]; rfl
 have ht : prepared.tree.totalWeight=atomTreeWeight D cert c := by
   rcases prepared with ⟨graph,hg,proj,hp,tree,he,selected,hnd,hs,flags,hflags⟩
   cases hg
   change tree=atomSpanningTree D cert c at he
   unfold atomTreeWeight
   change tree.totalWeight=(atomSpanningTree D cert c).totalWeight
   exact congrArg SpanningTree.totalWeight he
 {val := ⟨run.val,hs.trans ht⟩,trace := run.trace}

theorem buildAtomDiameter_cost : (buildAtomDiameter prepared).cost≤2*prepared.graph.n+1 := by
 have hcard := prepared.tree.card_edges prepared.graph.n_pos
 have hlen : prepared.selected.length+1=prepared.graph.n := by
   rw [← List.toFinset_card_of_nodup prepared.selected_nodup,prepared.selected_spec]
   exact hcard
 change (sumSelectedWeights prepared.graph.w prepared.selected).cost≤_
 rw [sumSelectedWeights_cost]
 omega

end SSSP.Auxiliary
