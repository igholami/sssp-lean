import SSSP.Routing.RetainedRoutingUFPass

/-! Exact extensional specification of the executed endpoint scan. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

 theorem routingUFPassEdges_mem {r count : ℕ} (readEdge : Fin count→Comp (Fin r×Fin r))
    (fuel cursor : ℕ) (bounds : cursor+fuel≤count) (edges : Finset (Sym2 (Fin r))) (e : Sym2 (Fin r)) :
    e∈routingUFPassEdges readEdge fuel cursor bounds edges ↔e∈edges ∨
      ∃i : Fin count,cursor ≤ i.val ∧i.val<cursor+fuel ∧s((readEdge i).val.1,(readEdge i).val.2)=e :=by
  induction fuel generalizing cursor edges with
  | zero=>
    simp only [routingUFPassEdges,Nat.add_zero]
    constructor
    · exact Or.inl
    · rintro (member|⟨i,lower,upper,_⟩)
      · exact member
      · omega
  | succ fuel ih=>
    rw [routingUFPassEdges,ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro ((current|member)|⟨i,lower,upper,same⟩)
      · exact Or.inr ⟨⟨cursor,by omega⟩,le_rfl,(by change cursor<cursor+(fuel+1);omega),current.symm⟩
      · exact Or.inl member
      · exact Or.inr ⟨i,by omega,by omega,same⟩
    · rintro (member|⟨i,lower,upper,same⟩)
      · exact Or.inl (Or.inr member)
      · by_cases first : i.val=cursor
        · have indexEq : i=⟨cursor,by omega⟩:=Fin.ext first
          exact Or.inl (Or.inl (by simpa only [indexEq] using same.symm))
        · exact Or.inr ⟨i,by omega,by omega,same⟩

end SSSP.Routing
