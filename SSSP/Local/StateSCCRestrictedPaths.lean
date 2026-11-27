import SSSP.Local.LocalLaminar

/-! Witness paths between vertices of one SCC can be restricted to that SCC.
This is a correctness lemma; it selects no runtime graph data. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Evaluation

 theorem stateDirReach_restrict_scc {phys : Multigraph} {D : StateGraph phys}
    {P : Fin D.M → Prop} {s t : Fin D.N} (connected : StateDirSCC D P s t) :
    StateDirReach D (fun e => P e ∧ StateDirSCC D P s (D.src e) ∧ StateDirSCC D P s (D.dst e)) s t := by
  obtain ⟨walk,allowed⟩ := connected.1
  have lift : ∀{a z : Fin D.N} (q : D.Walk a z),StateWalkAllArcs P q →
      StateDirReach D P s a → StateDirReach D P z s →
      StateWalkAllArcs (fun e => P e ∧ StateDirSCC D P s (D.src e) ∧ StateDirSCC D P s (D.dst e)) q := by
    intro a z q
    induction q with
    | nil a => intro _ _ _;trivial
    | @cons a b z e hs ht rest ih =>
        intro allowed forwardTo backwardTo
        have edge : StateDirReach D P a b := ⟨.cons e hs ht (.nil _),allowed.1,trivial⟩
        have after : StateDirReach D P s b := stateDirReach_trans forwardTo edge
        have before : StateDirSCC D P s a :=
          ⟨forwardTo,stateDirReach_trans ⟨.cons e hs ht rest,allowed⟩ backwardTo⟩
        have target : StateDirSCC D P s b :=
          ⟨after,stateDirReach_trans ⟨rest,allowed.2⟩ backwardTo⟩
        exact ⟨⟨allowed.1,(by rw [hs];exact before),(by rw [ht];exact target)⟩,ih allowed.2 after backwardTo⟩
  exact ⟨walk,lift walk allowed (stateDirReach_refl D P s) connected.2⟩

 theorem stateDirReach_restrict_region {phys : Multigraph} {D : StateGraph phys}
    {P : Fin D.M → Prop} {s t : Fin D.N} (connected : StateDirSCC D P s t)
    (region : Fin D.N → Prop) (closed : ∀v,StateDirSCC D P s v → region v) :
    StateDirReach D (fun e => P e ∧ region (D.src e) ∧ region (D.dst e)) s t := by
  obtain ⟨walk,allowed⟩ := stateDirReach_restrict_scc connected
  exact ⟨walk,stateWalkAllArcs_mono
    (fun e he => ⟨he.1,closed _ he.2.1,closed _ he.2.2⟩) allowed⟩

 theorem stateDirReach_removeLoops {phys : Multigraph} {D : StateGraph phys}
    {P : Fin D.M → Prop} {s t : Fin D.N} (reach : StateDirReach D P s t) :
    StateDirReach D (fun e => P e ∧ D.src e≠D.dst e) s t := by
  obtain ⟨walk,allowed⟩ := reach
  have lift : ∀{a z : Fin D.N} (q : D.Walk a z),StateWalkAllArcs P q →
      StateDirReach D (fun e => P e ∧ D.src e≠D.dst e) a z := by
    intro a z q
    induction q with
    | nil a => intro _;exact ⟨.nil _,trivial⟩
    | @cons a b z e hs ht rest ih =>
        intro allowed
        by_cases same : a=b
        · exact Eq.mp (congrArg (fun v => StateDirReach D (fun e => P e ∧ D.src e≠D.dst e) v z) same.symm) (ih allowed.2)
        · obtain ⟨tail,hallowed⟩ := ih allowed.2
          exact ⟨.cons e hs ht tail,⟨allowed.1,by simpa only [hs,ht] using same⟩,hallowed⟩
  exact lift walk allowed

end SSSP.Local
