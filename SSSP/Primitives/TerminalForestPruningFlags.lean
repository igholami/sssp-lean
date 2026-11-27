import SSSP.Model.CostModel
import Mathlib.Tactic
set_option autoImplicit false
namespace SSSP.Primitives.TerminalForestPruning
open SSSP.Model
open scoped Classical

def markTerminalLoop {rawK states : ℕ} (terminal : Fin states→Fin rawK) :
    List (Fin states)→(Fin rawK→Bool)→Comp (Fin rawK→Bool)
  | [],out=>Comp.pure out
  | s::ss,out=>
      Comp.bind (Comp.emit .arrayRead (terminal s)) fun vertex=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out vertex true)) fun next=>
        markTerminalLoop terminal ss next

theorem markTerminalLoop_val {rawK states : ℕ} (terminal : Fin states→Fin rawK)
    (ss : List (Fin states)) (out : Fin rawK→Bool) (v : Fin rawK) :
    (markTerminalLoop terminal ss out).val v=true ↔
      out v=true ∨ ∃s∈ss,terminal s=v := by
  induction ss generalizing out with
  | nil=>simp [markTerminalLoop]
  | cons s ss ih=>
      simp only [markTerminalLoop,Comp.bind_val',Comp.emit_val,ih]
      by_cases he : v=terminal s
      · subst v
        constructor
        · intro _;exact Or.inr ⟨s,List.mem_cons_self,rfl⟩
        · intro _;exact Or.inl (by simp only [Function.update_self])
      · rw [Function.update_of_ne he]
        constructor
        · rintro (h|⟨x,hx,hxv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x,List.mem_cons_of_mem _ hx,hxv⟩
        · rintro (h|⟨x,hx,hxv⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hx with rfl|hx
            · exact False.elim (he hxv.symm)
            · exact Or.inr ⟨x,hx,hxv⟩

theorem markTerminalLoop_cost {rawK states : ℕ} (terminal : Fin states→Fin rawK)
    (ss : List (Fin states)) (out : Fin rawK→Bool) :
    (markTerminalLoop terminal ss out).cost=2*ss.length := by
  induction ss generalizing out with
  | nil=>rfl
  | cons s ss ih=>
      simp only [markTerminalLoop,Comp.bind_cost',Comp.emit_cost,Comp.bind_val',Comp.emit_val,ih,List.length_cons]
      omega

def buildTerminalFlags {rawK states : ℕ} (terminal : Fin states→Fin rawK) :
    Comp {flags : Fin rawK→Bool // ∀v,flags v=true ↔ ∃s,terminal s=v} :=
  Comp.bind (Comp.emitN .arrayWrite rawK
    (⟨(fun _ : Fin rawK=>false),rfl⟩ : {flags : Fin rawK→Bool // flags=fun _=>false})) fun initial=>
    let run:=markTerminalLoop terminal (List.finRange states) initial.val
    {val:=⟨run.val,fun v=>by
      rw [markTerminalLoop_val,initial.property]
      simp only [Bool.false_eq_true,false_or,List.mem_finRange,true_and]⟩,
     trace:=run.trace}

theorem buildTerminalFlags_cost {rawK states : ℕ} (terminal : Fin states→Fin rawK) :
    (buildTerminalFlags terminal).cost=rawK+2*states := by
  simp only [buildTerminalFlags,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change rawK+(markTerminalLoop terminal (List.finRange states) (fun _=>false)).cost=_
  rw [markTerminalLoop_cost,List.length_finRange]
end SSSP.Primitives.TerminalForestPruning
