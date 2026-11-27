import SSSP.Auxiliary.OwnerSchedulerExitResource
import SSSP.Auxiliary.OwnerTemporalInvariant
import SSSP.Auxiliary.OwnerRuntimeMetadata
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Temporal obligations for the very same ghost vector used by the global
amortized potential. Completed inactive contexts keep their cost ghosts. -/
def OwnerClipReadyFor (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I) : Prop :=
  ∀ a, eligible a → ∀ s, st.localState a = some s →
    (∀ w cp, (I.bundle a).onh.forest.IsAncestor (I.localRoot a) w →
      (ghost a).clipPt w = some cp → cp ≤ clock a) ∧
    (∀ sl ex ps, s.status (I.localRoot a) = .live sl ex ps →
      ((ghost a).clipPt (I.localRoot a)).getD sl = clock a ∧ (clock a : WithTop ℝ) ≤ st.deadline a)

def OwnerUnregisteredUnclipped (I : OwnerSchedulerIndex D cert hmst)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I) : Prop :=
  ∀ a, st.registered a = false → ∀ X, (ghost a).clipPt X = none

theorem ownerClipReadyFor_cellReady (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I) (cuts : ∀ a : Fin I.A, Finset ℕ)
    (ghost : OwnerCostGhosts D cert hmst I) (hl : OwnerLocalCostInv D cert hmst I st cuts ghost)
    (hf : OwnerLocalFeasible D cert hmst I [(auxRoot D cert,0)] st)
    (hc : OwnerCleanFrontiers D cert hmst I clock st)
    (hr : OwnerClipReadyFor D cert hmst I eligible clock st ghost) :
    OwnerReadyFor D cert hmst I eligible clock st := by
  intro a ha s hs
  exact ⟨cuts a,ghost a,(hl a s hs).1,(hl a s hs).2,hf a s hs,hc a s hs,(hr a ha s hs).1,(hr a ha s hs).2⟩

theorem ownerClipReadyFor_status (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock : Fin I.A → ℝ)
    (before after : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (hs : OwnerStorageReady D cert hmst I before)
    (hstatus : ownerStatuses D cert hmst I after = ownerStatuses D cert hmst I before)
    (hc : ∀ a s, before.localState a = some s → ∀ sl ex ps,
      s.status (I.localRoot a) = .live sl ex ps → after.deadline a = before.deadline a)
    (hr : OwnerClipReadyFor D cert hmst I eligible clock before ghost) :
    OwnerClipReadyFor D cert hmst I eligible clock after ghost := by
  intro a ha s' hs'
  obtain ⟨s,hslot⟩ := hs.local_present a
  have ho := congrFun hstatus a
  simp only [ownerStatuses,hslot,hs',Option.map_some] at ho
  have heq := Option.some.inj ho
  refine ⟨(hr a ha s hslot).1,?_⟩
  intro sl ex ps h
  have hold : s.status (I.localRoot a) = .live sl ex ps := by rw [← heq]; exact h
  rw [hc a s hslot sl ex ps hold]
  exact (hr a ha s hslot).2 sl ex ps hold

theorem ownerClipReadyFor_change_unopened_clock (I : OwnerSchedulerIndex D cert hmst)
    (eligible : Fin I.A → Prop) (clock nextClock : Fin I.A → ℝ)
    (st : OwnerSchedulerState D cert hmst I) (ghost : OwnerCostGhosts D cert hmst I)
    (hr : OwnerClipReadyFor D cert hmst I eligible clock st ghost)
    (hu : OwnerUnregisteredUnopened D cert hmst I st)
    (hg : OwnerUnregisteredUnclipped D cert hmst I st ghost)
    (hchange : ∀ a, nextClock a ≠ clock a → st.registered a = false) :
    OwnerClipReadyFor D cert hmst I eligible nextClock st ghost := by
  intro a ha s hs
  by_cases heq : nextClock a = clock a
  · rw [heq]
    exact hr a ha s hs
  · have hreg := hchange a heq
    constructor
    · intro w cp hw hp
      rw [hg a hreg w] at hp
      cases hp
    · intro sl ex ps h
      rw [hu a hreg s hs (I.localRoot a)] at h
      cases h
end SSSP.Auxiliary
