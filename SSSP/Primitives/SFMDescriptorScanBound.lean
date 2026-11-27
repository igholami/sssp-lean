import SSSP.Primitives.SFMDescriptorCoverage

/-! The paper's scan-width charging argument. Only disjoint selected intervals
inside the old straddling node are scanned by the actual clipped refresh.
Lists and sums here are mathematical cost specifications only. -/
set_option autoImplicit false
namespace SSSP.Primitives

private theorem orderedWidths_le {α : Type} (items : List α) (lo hi : α→ℕ)
    (lower upper : ℕ) (ordered : items.Pairwise (fun a b=>hi a≤lo b))
    (inside : ∀ a∈items,lower≤lo a ∧ lo a≤hi a ∧ hi a≤upper) :
    (items.map (fun a=>hi a-lo a)).sum≤upper-lower := by
  induction items generalizing lower with
  | nil => simp
  | cons a rest ih =>
    have ha:=inside a List.mem_cons_self
    have order:=List.pairwise_cons.mp ordered
    have tail:=ih (hi a) order.2 (by
      intro b member
      exact ⟨order.1 b member,(inside b (List.mem_cons_of_mem _ member)).2⟩)
    simp only [List.map_cons,List.sum_cons]
    omega

theorem descriptorFilteredWidths_le {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper height : ℕ) (root : Fin nodes) (base clipLower clipUpper : ℕ)
    (tree : routing.CompleteTree root base height) :
    (((descriptorNodesReference routing lower upper height root).filter (fun node=>decide
      (clipLower≤(routing.lower.view node).val ∧ (routing.upper.view node).val≤clipUpper))).map
      (fun node=>(routing.upper.view node).val-(routing.lower.view node).val)).sum≤clipUpper-clipLower := by
  apply orderedWidths_le _ (fun node=>(routing.lower.view node).val)
    (fun node=>(routing.upper.view node).val) clipLower clipUpper
  · exact (descriptorNodes_disjoint routing lower upper height root base tree).filter _
  · intro node member
    obtain ⟨original,selected⟩:=List.mem_filter.mp member
    have clipped:=of_decide_eq_true selected
    obtain ⟨start,depth,hd,ht,hl,hu,hb,he⟩:=descriptorNodes_members routing lower upper height root base tree node original
    have bounds:=ht.bounds
    have positive:=Nat.two_pow_pos depth
    exact ⟨clipped.1,by omega,clipped.2⟩

/-- The two new descriptors have disjoint intervals even across their shared
cut. Their combined newly exposed scan width is at most the old node width. -/
theorem splitDescriptorFilteredWidths_le {capacity nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower cut upper height : ℕ) (root : Fin nodes) (base clipLower clipUpper : ℕ)
    (tree : routing.CompleteTree root base height) :
    let selected := fun node : Fin nodes=>decide
      (clipLower≤(routing.lower.view node).val ∧ (routing.upper.view node).val≤clipUpper)
    let width := fun node : Fin nodes=>(routing.upper.view node).val-(routing.lower.view node).val
    (((descriptorNodesReference routing lower cut height root).filter selected).map width).sum+
      (((descriptorNodesReference routing cut upper height root).filter selected).map width).sum≤clipUpper-clipLower := by
  dsimp only
  rw [←List.sum_append,←List.map_append,←List.filter_append]
  apply orderedWidths_le _ (fun node=>(routing.lower.view node).val)
    (fun node=>(routing.upper.view node).val) clipLower clipUpper
  · apply List.Pairwise.filter
    apply List.pairwise_append.mpr
    refine ⟨descriptorNodes_disjoint routing lower cut height root base tree,
      descriptorNodes_disjoint routing cut upper height root base tree,?_⟩
    intro left ml right mr
    obtain ⟨ls,ld,hld,lt,hll,hlh,hlb,hle⟩:=descriptorNodes_members routing lower cut height root base tree left ml
    obtain ⟨rs,rd,hrd,rt,hrl,hrh,hrb,hre⟩:=descriptorNodes_members routing cut upper height root base tree right mr
    have lb:=lt.bounds
    have rb:=rt.bounds
    omega
  · intro node member
    obtain ⟨original,selected⟩:=List.mem_filter.mp member
    have clipped:=of_decide_eq_true selected
    rcases List.mem_append.mp original with ml|mr
    · obtain ⟨start,depth,hd,ht,hl,hu,hb,he⟩:=descriptorNodes_members routing lower cut height root base tree node ml
      have bounds:=ht.bounds
      have positive:=Nat.two_pow_pos depth
      exact ⟨clipped.1,by omega,clipped.2⟩
    · obtain ⟨start,depth,hd,ht,hl,hu,hb,he⟩:=descriptorNodes_members routing cut upper height root base tree node mr
      have bounds:=ht.bounds
      have positive:=Nat.two_pow_pos depth
      exact ⟨clipped.1,by omega,clipped.2⟩

end SSSP.Primitives
