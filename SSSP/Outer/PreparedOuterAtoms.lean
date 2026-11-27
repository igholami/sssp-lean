import SSSP.Outer.OuterAtoms
import SSSP.Primitives.PreparedPosGraph
import SSSP.Local.StoredAtomTrees

/-! Build actual atom incidence arrays and retain their returned positive graph
in the atom record. Its spanning tree is also the result of an executed MST
computation. The component/member/vertex packing is a separate shared stage. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
attribute [local irreducible] buildMST preparePosGraph
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))
    (hmst : T.IsMST) (ctx : OuterGridCtx D cert hmst)

theorem outerAtomGraph_canonicalAdj (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    ∀v,(outerAtomGraph D cert hmst ctx p hp).adj v =
      (List.finRange (outerAtomGraph D cert hmst ctx p hp).m).filter (fun e =>
        decide ((outerAtomGraph D cert hmst ctx p hp).u e = v ∨
          (outerAtomGraph D cert hmst ctx p hp).v e = v)) := by
  intro v
  exact buildIncidences_val _ _ _ v

theorem outerAtom_canonicalAdj (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p=true) :
    ∀v,(outerAtom D cert hmst ctx p hp).graph.adj v=
      (List.finRange (outerAtom D cert hmst ctx p hp).graph.m).filter (fun e =>
        decide ((outerAtom D cert hmst ctx p hp).graph.u e=v ∨
          (outerAtom D cert hmst ctx p hp).graph.v e=v)) :=
  outerAtomGraph_canonicalAdj D cert hmst ctx p hp

theorem outerAtom_spanTree_eq (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p=true) :
    (outerAtom D cert hmst ctx p hp).spanTree=
      (buildMST (outerAtom D cert hmst ctx p hp).graph.toMultigraph
        (outerAtom D cert hmst ctx p hp).graph.connected (outerAtom D cert hmst ctx p hp).graph.n_pos).val := rfl

attribute [local irreducible] outerAtomGraph outerAtom

noncomputable def preparedOuterAtomValue (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p=true)
    (prepared : {H : PosGraph //H=(outerAtom D cert hmst ctx p hp).graph})
    (tree : SpanningTree prepared.val.toMultigraph)
    (htree : tree=(buildMST prepared.val.toMultigraph prepared.val.connected prepared.val.n_pos).val) :
    ReplaceableAtom G.toMultigraph (outerAtomCutoff D cert hmst ctx p hp) :=
  (outerAtom D cert hmst ctx p hp).withStoredMST (outerAtom_spanTree_eq D cert hmst ctx p hp)
    prepared tree htree

theorem preparedOuterAtomValue_eq (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p=true)
    (prepared : {H : PosGraph //H=(outerAtom D cert hmst ctx p hp).graph})
    (tree : SpanningTree prepared.val.toMultigraph)
    (htree : tree=(buildMST prepared.val.toMultigraph prepared.val.connected prepared.val.n_pos).val) :
    preparedOuterAtomValue D cert hmst ctx p hp prepared tree htree=outerAtom D cert hmst ctx p hp :=
  (outerAtom D cert hmst ctx p hp).withStoredMST_eq (outerAtom_spanTree_eq D cert hmst ctx p hp)
    prepared tree htree

noncomputable def buildPreparedOuterAtom (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    Comp (ReplaceableAtom G.toMultigraph (outerAtomCutoff D cert hmst ctx p hp)) :=
  let original := outerAtom D cert hmst ctx p hp
  let preparation := preparePosGraph original.graph (outerAtom_canonicalAdj D cert hmst ctx p hp)
  let graph := preparation.val.val
  let tree := buildMST graph.toMultigraph graph.connected graph.n_pos
  { val := preparedOuterAtomValue D cert hmst ctx p hp preparation.val tree.val rfl
    trace := preparation.trace++tree.trace }

@[simp] theorem buildPreparedOuterAtom_val (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    (buildPreparedOuterAtom D cert hmst ctx p hp).val = outerAtom D cert hmst ctx p hp := by
  unfold buildPreparedOuterAtom
  exact preparedOuterAtomValue_eq D cert hmst ctx p hp
    (preparePosGraph (outerAtom D cert hmst ctx p hp).graph (outerAtom_canonicalAdj D cert hmst ctx p hp)).val
    (buildMST _ _ _).val rfl

 theorem buildPreparedOuterAtom_cost (p : Fin (outerNumParts D cert hmst ctx))
    (hp : outerIsAtom D cert hmst ctx p = true) :
    ((buildPreparedOuterAtom D cert hmst ctx p hp).cost : ℝ) ≤
      2010*(((outerAtom D cert hmst ctx p hp).graph.m : ℝ)+
        (outerAtom D cert hmst ctx p hp).graph.n*tau (outerAtom D cert hmst ctx p hp).graph.n) := by
  let A := outerAtom D cert hmst ctx p hp
  have ha := preparePosGraph_cost A.graph (outerAtom_canonicalAdj D cert hmst ctx p hp)
  have hMstCost := buildMST_cost A.graph.toMultigraph A.graph.connected A.graph.n_pos
  have he : (buildPreparedOuterAtom D cert hmst ctx p hp).cost =
      (preparePosGraph A.graph (outerAtom_canonicalAdj D cert hmst ctx p hp)).cost+
        (buildMST A.graph.toMultigraph A.graph.connected A.graph.n_pos).cost := by
    let run := preparePosGraph A.graph (outerAtom_canonicalAdj D cert hmst ctx p hp)
    have hc := congrArg (fun H : PosGraph => (buildMST H.toMultigraph H.connected H.n_pos).cost)
      run.val.property
    unfold buildPreparedOuterAtom
    simp only [Comp.cost,List.length_append]
    change run.cost+(buildMST run.val.val.toMultigraph run.val.val.connected run.val.val.n_pos).cost = _
    rw [hc]
    rfl
  have haR : ((preparePosGraph A.graph (outerAtom_canonicalAdj D cert hmst ctx p hp)).cost : ℝ) ≤
      (A.graph.n : ℝ)+7*(A.graph.m : ℝ) := by exact_mod_cast ha
  rw [he,Nat.cast_add]
  have hn0 : (0 : ℝ) ≤ A.graph.n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ A.graph.m := Nat.cast_nonneg _
  have hτ := tau_ge_two A.graph.n
  have hnt := mul_le_mul_of_nonneg_left hτ hn0
  change _ ≤ 2010*((A.graph.m : ℝ)+(A.graph.n : ℝ)*tau A.graph.n)
  nlinarith

noncomputable def buildPreparedOuterAtomEntry (p : Fin (outerNumParts D cert hmst ctx)) :
    Comp ((hp : outerIsAtom D cert hmst ctx p = true) →
      ReplaceableAtom G.toMultigraph (outerAtomCutoff D cert hmst ctx p hp)) := by
  let flag := Comp.emit .arrayRead (outerIsAtom D cert hmst ctx p)
  let branch := Comp.emit .branch flag.val
  let run : Comp ((hp : outerIsAtom D cert hmst ctx p = true) →
      ReplaceableAtom G.toMultigraph (outerAtomCutoff D cert hmst ctx p hp)) :=
    if hp : flag.val = true then
      Comp.bind (buildPreparedOuterAtom D cert hmst ctx p hp) fun atom => Comp.pure (fun _ => atom)
    else Comp.pure (fun hp' => False.elim (hp hp'))
  exact ⟨run.val,flag.trace++branch.trace++run.trace⟩

noncomputable def buildPreparedOuterAtoms :
    Comp ((p : Fin (outerNumParts D cert hmst ctx)) → (hp : outerIsAtom D cert hmst ctx p = true) →
      ReplaceableAtom G.toMultigraph (outerAtomCutoff D cert hmst ctx p hp)) :=
  buildDependentTable (buildPreparedOuterAtomEntry D cert hmst ctx)

@[simp] theorem buildPreparedOuterAtoms_val :
    (buildPreparedOuterAtoms D cert hmst ctx).val = outerAtom D cert hmst ctx := by
  funext p hp
  simp only [buildPreparedOuterAtoms,buildDependentTable_val,buildPreparedOuterAtomEntry,
    Comp.emit_val,hp,↓reduceDIte,Comp.bind_val',Comp.pure_val,buildPreparedOuterAtom_val]

 theorem buildPreparedOuterAtomEntry_cost (p : Fin (outerNumParts D cert hmst ctx)) :
    (buildPreparedOuterAtomEntry D cert hmst ctx p).cost =
      2+(if hp : outerIsAtom D cert hmst ctx p = true then
        (buildPreparedOuterAtom D cert hmst ctx p hp).cost else 0) := by
  unfold buildPreparedOuterAtomEntry
  simp only [Comp.emit_val]
  split_ifs <;>
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil,
      Comp.bind_trace',Comp.pure_trace,List.append_nil] <;> rfl

 theorem buildPreparedOuterAtoms_cost :
    (buildPreparedOuterAtoms D cert hmst ctx).cost =
      4*outerNumParts D cert hmst ctx+
        ((List.finRange (outerNumParts D cert hmst ctx)).map (fun p =>
          if hp : outerIsAtom D cert hmst ctx p = true then
            (buildPreparedOuterAtom D cert hmst ctx p hp).cost else 0)).sum := by
  unfold buildPreparedOuterAtoms
  rw [buildDependentTable_cost]
  simp_rw [buildPreparedOuterAtomEntry_cost]
  rw [List.sum_map_add]
  simp only [List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
  omega

end SSSP.Outer
