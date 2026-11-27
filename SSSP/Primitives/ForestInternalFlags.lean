import SSSP.Primitives.TerminalForestPruningFlags

/-! Materialized nonterminal flags from the actual terminal-ID array. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

 def invertForestFlags {k : ℕ} (flags : Fin k→Bool) : List (Fin k)→(Fin k→Bool)→Comp (Fin k→Bool)
  | [],out=>Comp.pure out
  | u::rest,out=>Comp.bind (Comp.emit .arrayRead (flags u)) fun flag=>
      Comp.bind (Comp.emit .wordBit (!flag)) fun inverted=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out u inverted)) fun next=>invertForestFlags flags rest next

 theorem invertForestFlags_val {k : ℕ} (flags : Fin k→Bool) (nodes : List (Fin k)) (out : Fin k→Bool) (u : Fin k) :
    (invertForestFlags flags nodes out).val u=if u∈nodes then !flags u else out u := by
  induction nodes generalizing out with
  | nil=>rfl
  | cons v rest ih=>
    simp only [invertForestFlags,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : u∈rest
    · simp [hm]
    · by_cases he : u=v
      · subst v;simp [hm]
      · simp [hm,he,Function.update_of_ne he]

 theorem invertForestFlags_cost {k : ℕ} (flags : Fin k→Bool) (nodes : List (Fin k)) (out : Fin k→Bool) :
    (invertForestFlags flags nodes out).cost=3*nodes.length := by
  induction nodes generalizing out with
  | nil=>rfl
  | cons u rest ih=>simp [invertForestFlags,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih];omega

 def buildForestInternalFlags {k states : ℕ} (terminal : Fin states→Fin k) :
    Comp {internal : Fin k→Bool //∀u,internal u=true ↔ ∀s,terminal s≠u} :=
  Comp.bind (TerminalForestPruning.buildTerminalFlags terminal) fun flags=>
    let run:=invertForestFlags flags.val (List.finRange k) flags.val
    ⟨⟨run.val,by
      intro u
      rw [invertForestFlags_val]
      simp only [List.mem_finRange,ite_true]
      constructor
      · intro hi s hs
        have hf : flags.val u=true := (flags.property u).mpr ⟨s,hs⟩
        rw [hf] at hi
        cases hi
      · intro hn
        have hf : flags.val u=false := Bool.eq_false_iff.mpr (by
          intro ht
          obtain ⟨s,hs⟩ := (flags.property u).mp ht
          exact hn s hs)
        rw [hf]
        rfl⟩,run.trace⟩

 theorem buildForestInternalFlags_cost {k states : ℕ} (terminal : Fin states→Fin k) :
    (buildForestInternalFlags terminal).cost=4*k+2*states := by
  simp only [buildForestInternalFlags,Comp.bind_cost',TerminalForestPruning.buildTerminalFlags_cost]
  change k+2*states+(invertForestFlags _ (List.finRange k) _).cost=_
  rw [invertForestFlags_cost,List.length_finRange]
  omega
end SSSP.Primitives
