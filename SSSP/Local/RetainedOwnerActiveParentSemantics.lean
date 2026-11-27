import SSSP.Local.RetainedOwnerSteinerDegreeEffects
import SSSP.Local.OwnerSteinerEdgeMembership

/-! Interpret the actual numeric active-edge test using the already proved
subtree-count invariant and mark-set specification. No cost is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.RetainedOwnerResidual
open SSSP.Model SSSP.Primitives
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {root : Fin G.n} {capacity : ℕ} {live : List (ScalarSpan capacity)}

 theorem ActiveParent_iff_steiner (input : RetainedMSTSelectionInput G.toMultigraph T root capacity live)
    (state : State input) (b total : ℕ) (marks : Fin G.n→Bool)
    (markSpec : ∀u,marks u=true ↔u∈markSetA0 G T b)
    (counts : ∀u,state.pendingValue u=markedSubtreeCount (rootedOfTree T root) marks u)
    (totalEq : total=markedSubtreeCount (rootedOfTree T root) marks root) (v : Fin G.n) :
    ActiveParent input state total v ↔
      ∃p,(rootedOfTree T root).parent v=some p ∧v∈steinerSet G T b ∧p∈steinerSet G T b :=by
  constructor
  · rintro ⟨⟨p,parent⟩,positive,proper⟩
    obtain ⟨e,he,step,edge,depth,path⟩:=treeParent_some_spec T root v p parent
    have both : 0<markedSubtreeCount (rootedOfTree T root) marks v ∧
        markedSubtreeCount (rootedOfTree T root) marks v<markedSubtreeCount (rootedOfTree T root) marks root :=by
      rw [counts v] at positive proper
      rw [totalEq] at proper
      exact ⟨positive,proper⟩
    have inside:=(parent_count_proper_iff_steiner T b root v p e he step parent marks markSpec).mp both
    exact ⟨p,parent,inside⟩
  · rintro ⟨p,parent,own,above⟩
    obtain ⟨e,he,step,edge,depth,path⟩:=treeParent_some_spec T root v p parent
    have proper:=(parent_count_proper_iff_steiner T b root v p e he step parent marks markSpec).mpr ⟨own,above⟩
    refine ⟨⟨p,parent⟩,?_,?_⟩
    · rw [counts v]
      exact proper.1
    · rw [counts v,totalEq]
      exact proper.2

end SSSP.Local.RetainedOwnerResidual
