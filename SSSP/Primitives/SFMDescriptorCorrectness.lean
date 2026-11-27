import SSSP.Primitives.SFMDescriptorConstruction
import SSSP.Primitives.SFMStoredRoutingTree

/-! Mathematical sequence view of the actual append-only descriptor builder.
These lists are proof references only; the executed algorithm retains node IDs
in the scalar prefix and never constructs this list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

noncomputable def appendDescriptorReference {capacity reserved nodes : ℕ}
    {live : List (ScalarSpan capacity)} : SFMNodePrefixColumn capacity reserved nodes live →
      List (Fin nodes) → Option (SFMNodePrefixColumn capacity reserved nodes live)
  | column,[] => some column
  | column,node::rest =>
      match (column.appendChecked node).val with
      | none => none
      | some next => appendDescriptorReference next rest

theorem appendDescriptorReference_append {capacity reserved nodes : ℕ}
    {live : List (ScalarSpan capacity)} (column : SFMNodePrefixColumn capacity reserved nodes live)
    (left right : List (Fin nodes)) :
    appendDescriptorReference column (left++right) =
      (appendDescriptorReference column left).bind (fun next=>appendDescriptorReference next right) := by
  induction left generalizing column with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.cons_append,appendDescriptorReference]
    cases (column.appendChecked node).val with
    | none => rfl
    | some next => exact ih next

/-- Pure reference sequence for a complete stored tree. -/
noncomputable def descriptorNodesReference {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper : ℕ) : ℕ → Fin nodes → List (Fin nodes)
  | 0,node =>
      if (routing.upper.view node).val ≤ lower then []
      else if upper ≤ (routing.lower.view node).val then [] else [node]
  | height+1,node =>
      if (routing.upper.view node).val ≤ lower then []
      else if upper ≤ (routing.lower.view node).val then []
      else if lower ≤ (routing.lower.view node).val ∧ (routing.upper.view node).val ≤ upper then [node]
      else descriptorNodesReference routing lower upper height (routing.left.view node) ++
        descriptorNodesReference routing lower upper height (routing.right.view node)

private theorem descriptor_unfold {capacity reserved nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper fuel : ℕ) (node : Fin nodes)
    (column : SFMNodePrefixColumn capacity reserved nodes live) :
    (buildRegisterDescriptor routing lower upper (fuel+1) node column).val =
      if (routing.upper.view node).val ≤ lower then some column
      else if upper ≤ (routing.lower.view node).val then some column
      else if lower ≤ (routing.lower.view node).val ∧ (routing.upper.view node).val ≤ upper then
        (column.appendChecked node).val
      else (buildRegisterDescriptor routing lower upper fuel (routing.left.view node) column).val.bind
        (fun next=>(buildRegisterDescriptor routing lower upper fuel (routing.right.view node) next).val) := by
  rw [buildRegisterDescriptor]
  by_cases h1 : (routing.upper.view node).val ≤ lower <;>
    by_cases h2 : upper ≤ (routing.lower.view node).val <;>
    by_cases h3 : lower ≤ (routing.lower.view node).val <;>
    by_cases h4 : (routing.upper.view node).val ≤ upper <;>
    simp only [Comp.bindCertified_val,Comp.wordZeroGuard_val,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,and_false,decide_false,Bool.false_eq_true,dite_false,
      Comp.bind_val',Comp.invoke_val,SFMHandleColumn.read_val,Comp.wordLe_val,
      Comp.branchValue_val,Comp.pure_val,Comp.wordSub_val,Nat.add_sub_cancel,
      h1,h2,h3,h4,decide_true,decide_false,ite_true,ite_false,true_and,false_and] <;>
    cases (buildRegisterDescriptor routing lower upper fuel (routing.left.view node) column).val <;> rfl

private theorem appendDescriptorReference_singleton {capacity reserved nodes : ℕ}
    {live : List (ScalarSpan capacity)} (column : SFMNodePrefixColumn capacity reserved nodes live)
    (node : Fin nodes) : appendDescriptorReference column [node]=(column.appendChecked node).val := by
  simp only [appendDescriptorReference]
  cases (column.appendChecked node).val <;> rfl

/-- Exact node-sequence erasure of the executed descriptor traversal, for a
complete tree produced by the actual routing initializer. Capacity failure is
preserved exactly, so this theorem makes no capacity-success assumption. -/
theorem buildRegisterDescriptor_reference {capacity reserved nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height)
    (column : SFMNodePrefixColumn capacity reserved nodes live) :
    (buildRegisterDescriptor routing lower upper (height+1) node column).val =
      appendDescriptorReference column (descriptorNodesReference routing lower upper height node) := by
  induction height generalizing node base column with
  | zero =>
    rw [descriptor_unfold,descriptorNodesReference]
    split_ifs with before after covered
    · rfl
    · rfl
    · exact (appendDescriptorReference_singleton column node).symm
    · have hlow := tree.1
      have hhigh := tree.2
      have inside : lower ≤ (routing.lower.view node).val ∧
          (routing.upper.view node).val ≤ upper := by omega
      exact False.elim (covered inside)
  | succ height ih =>
    rw [descriptor_unfold,descriptorNodesReference]
    split_ifs with before after covered
    · rfl
    · rfl
    · exact (appendDescriptorReference_singleton column node).symm
    · rw [appendDescriptorReference_append,ih _ _ tree.2.2.2.2.1]
      cases first : appendDescriptorReference column
          (descriptorNodesReference routing lower upper height (routing.left.view node)) with
      | none => rfl
      | some next =>
        simp only [Option.bind_some]
        exact ih _ _ tree.2.2.2.2.2 next

private theorem appendChecked_of_room {capacity reserved nodes : ℕ}
    {live : List (ScalarSpan capacity)} (column : SFMNodePrefixColumn capacity reserved nodes live)
    (node : Fin nodes) (room : column.table.written<reserved) :
    (column.appendChecked node).val=some (column.append node room).val := by
  simp only [SFMNodePrefixColumn.appendChecked,Comp.bindCertified_val,Comp.wordLt_val,
    Comp.branchValue_val,decide_eq_true room,dite_true,Comp.bind_val',Comp.invoke_val,Comp.pure_val]

/-- Capacity success follows from actual initialized-prefix space. The length
is a structural storage bound; it is not an operation-count premise. -/
theorem appendDescriptorReference_success {capacity reserved nodes : ℕ}
    {live : List (ScalarSpan capacity)} (column : SFMNodePrefixColumn capacity reserved nodes live)
    (ids : List (Fin nodes)) (space : column.table.written+ids.length ≤ reserved) :
    ∃ updated, appendDescriptorReference column ids=some updated ∧
      updated.table.written=column.table.written+ids.length ∧ updated.table.span=column.table.span := by
  induction ids generalizing column with
  | nil => exact ⟨column,rfl,by simp,rfl⟩
  | cons node rest ih =>
    have room : column.table.written<reserved := by simp only [List.length_cons] at space;omega
    let next := (column.append node room).val
    have nextWritten : next.table.written=column.table.written+1 :=
      SFMNodePrefixColumn.append_written _ _ _
    have nextSpan : next.table.span=column.table.span := SFMNodePrefixColumn.append_span _ _ _
    obtain ⟨updated,hu,hw,hs⟩ := ih next (by simp only [List.length_cons] at space;omega)
    refine ⟨updated,?_,?_,hs.trans nextSpan⟩
    · rw [appendDescriptorReference,appendChecked_of_room column node room]
      exact hu
    · simp only [List.length_cons]
      omega

private theorem appendChecked_properties {capacity reserved nodes : ℕ}
    {live : List (ScalarSpan capacity)} (column updated : SFMNodePrefixColumn capacity reserved nodes live)
    (node : Fin nodes) (success : (column.appendChecked node).val=some updated) :
    updated.table.span=column.table.span ∧ column.table.written≤updated.table.written := by
  by_cases room : column.table.written<reserved
  · rw [appendChecked_of_room column node room] at success
    have he := Option.some.inj success
    subst updated
    exact ⟨SFMNodePrefixColumn.append_span _ _ _,by rw [SFMNodePrefixColumn.append_written];omega⟩
  · simp only [SFMNodePrefixColumn.appendChecked,Comp.bindCertified_val,Comp.wordLt_val,
      Comp.branchValue_val,decide_eq_false room,Bool.false_eq_true,dite_false,Comp.pure_val,
      reduceCtorEq] at success

theorem appendDescriptorReference_properties {capacity reserved nodes : ℕ}
    {live : List (ScalarSpan capacity)} (column updated : SFMNodePrefixColumn capacity reserved nodes live)
    (ids : List (Fin nodes)) (success : appendDescriptorReference column ids=some updated) :
    updated.table.span=column.table.span ∧ column.table.written≤updated.table.written := by
  induction ids generalizing column with
  | nil =>
    have he := Option.some.inj success
    subst updated
    exact ⟨rfl,le_rfl⟩
  | cons node rest ih =>
    simp only [appendDescriptorReference] at success
    cases first : (column.appendChecked node).val with
    | none => simp only [first,reduceCtorEq] at success
    | some next =>
      rw [first] at success
      have tail := ih next success
      have head := appendChecked_properties column next node first
      exact ⟨tail.1.trans head.1,head.2.trans tail.2⟩

/-- Successful construction retains the same allocated span and only grows
its initialized prefix. This is enough to thread the physical caller frame. -/
theorem buildRegisterDescriptor_properties {capacity reserved nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (node : Fin nodes) (base : ℕ)
    (tree : routing.CompleteTree node base height)
    (column updated : SFMNodePrefixColumn capacity reserved nodes live)
    (success : (buildRegisterDescriptor routing lower upper (height+1) node column).val=some updated) :
    updated.table.span=column.table.span ∧ column.table.written≤updated.table.written := by
  rw [buildRegisterDescriptor_reference routing lower upper height node base tree column] at success
  exact appendDescriptorReference_properties column updated _ success

end SSSP.Primitives
