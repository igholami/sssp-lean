import SSSP.Primitives.RetainedPairKeyColumns
import SSSP.Primitives.RetainedGroupKeyScan

/-! The retained row-key columns inherit the two stable sorts' lexicographic
order. Equal endpoint keys consequently force every intervening key to agree. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

variable {capacity p : ℕ} (length firstCount secondCount : ℕ)
    (before : ScalarArena capacity) (live : List (ScalarSpan capacity))
    (bounded : ∀span∈live,span.limit≤before.cursor) (disjoint : live.Pairwise ScalarSpan.Disjoint)
    (input : RetainedScalarArray capacity (Fin p) length) (input_owned : ScalarArrayOwnership live input)
    (readFirst : Fin p → Comp (Fin firstCount)) (readSecond : Fin p → Comp (Fin secondCount))
    (space : before.cursor+6*length+firstCount+secondCount+40≤capacity)

theorem retainPairKeyColumns_sorted :
    let out:=(retainPairKeyColumns length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    ∀i j : Fin length,i.val≤j.val → 
      (readRetainedScalar out.first.table out.first_owned i).val≤(readRetainedScalar out.first.table out.first_owned j).val ∧
      ((readRetainedScalar out.first.table out.first_owned i).val=(readRetainedScalar out.first.table out.first_owned j).val → 
        (readRetainedScalar out.second.table out.second.owned i).val≤(readRetainedScalar out.second.table out.second.owned j).val) :=by
  let out:=(retainPairKeyColumns length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
  change ∀i j : Fin length,i.val≤j.val → _
  intro i j hij
  have contents : out.sorted.output.cells.toList=
      (pairCountingSort (fun h=>(readFirst h).val) (fun h=>(readSecond h).val) input.cells.toList).val :=by
    unfold out retainPairKeyColumns
    simp only [Comp.invoke_val,retainedPairSort_contents]
  have sorted:=pairCountingSort_sorted (fun h=>(readFirst h).val) (fun h=>(readSecond h).val) input.cells.toList
  rw [←contents] at sorted
  have ordered : (readFirst (readRetainedScalar out.sorted.output out.sorted.owned i).val).val≤
      (readFirst (readRetainedScalar out.sorted.output out.sorted.owned j).val).val ∧
      ((readFirst (readRetainedScalar out.sorted.output out.sorted.owned i).val).val=
        (readFirst (readRetainedScalar out.sorted.output out.sorted.owned j).val).val → 
        (readSecond (readRetainedScalar out.sorted.output out.sorted.owned i).val).val≤
        (readSecond (readRetainedScalar out.sorted.output out.sorted.owned j).val).val) :=by
    by_cases same : i=j
    · subst j;exact ⟨le_rfl,fun _=>le_rfl⟩
    · have hlt : i.val<j.val :=by have hne:=Fin.val_ne_of_ne same;omega
      have h:=(List.pairwise_iff_getElem.mp sorted) i.val j.val
        (by rw [Array.length_toList,out.sorted.output.size_eq];exact i.isLt)
        (by rw [Array.length_toList,out.sorted.output.size_eq];exact j.isLt) hlt
      simpa only [Array.getElem_toList,readRetainedScalar_val] using h
  simp only [readRetainedScalar_val]
  rw [retainPairKeyColumns_first,retainPairKeyColumns_first,retainPairKeyColumns_second,retainPairKeyColumns_second]
  exact ordered

theorem retainPairKeyColumns_between_equal :
    let out:=(retainPairKeyColumns length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
    let key:=retainedPairKey out.first.table out.second.table
    ∀a b c,a≤b → b≤c → c<length → key a=key c → key a=key b :=by
  let out:=(retainPairKeyColumns length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space).val
  change ∀a b c,a≤b → b≤c → c<length → retainedPairKey out.first.table out.second.table a=retainedPairKey out.first.table out.second.table c → _
  intro a b c hab hbc hc equal
  let ia : Fin length:=⟨a,by omega⟩
  let ib : Fin length:=⟨b,by omega⟩
  let ic : Fin length:=⟨c,hc⟩
  have ka:=retainedPairKey_read out.first.table out.first_owned out.second.table out.second.owned ia
  have kb:=retainedPairKey_read out.first.table out.first_owned out.second.table out.second.owned ib
  have kc:=retainedPairKey_read out.first.table out.first_owned out.second.table out.second.owned ic
  have ep : (readRetainedScalar out.first.table out.first_owned ia).val=(readRetainedScalar out.first.table out.first_owned ic).val ∧
      (readRetainedScalar out.second.table out.second.owned ia).val=(readRetainedScalar out.second.table out.second.owned ic).val :=by
    rw [ka,kc] at equal
    simpa only [Prod.mk.injEq,Option.some.injEq] using equal
  have hs:=retainPairKeyColumns_sorted length firstCount secondCount before live bounded disjoint input input_owned readFirst readSecond space
  have ab:=hs ia ib hab
  have bc:=hs ib ic hbc
  have fab : (readRetainedScalar out.first.table out.first_owned ia).val=(readRetainedScalar out.first.table out.first_owned ib).val :=
    le_antisymm ab.1 (bc.1.trans ep.1.symm.le)
  have fbc : (readRetainedScalar out.first.table out.first_owned ib).val=(readRetainedScalar out.first.table out.first_owned ic).val :=fab.symm.trans ep.1
  have sab : (readRetainedScalar out.second.table out.second.owned ia).val=(readRetainedScalar out.second.table out.second.owned ib).val :=
    le_antisymm (ab.2 fab) ((bc.2 fbc).trans ep.2.symm.le)
  rw [ka,kb,fab,sab]

end SSSP.Primitives
