import SSSP.Model.CostModel
import SSSP.Model.CertifiedBind

/-! Bounded arena permissions for scalar arrays.

Arena cursors and checkpoint words are fixed register bundles, not heap
cells. Their copies are wordAdd(x+0); only addressed span headers use stores.
These are storage specifications, not claims that arbitrary Lean references
have been released. A returned object stays live until a caller supplies a
release permission for its complete live-span inventory. The copying helpers
must still be connected to this arena by their callers. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

structure ScalarArena (capacity : ℕ) where
  cursor : ℕ
  cursor_le : cursor≤capacity

structure ScalarSpan (capacity : ℕ) where
  header : ℕ
  payload : ℕ
  length : ℕ
  limit : ℕ
  payload_eq : payload=header+3
  limit_eq : limit=payload+length
  limit_le : limit≤capacity

def ScalarSpan.Disjoint {capacity : ℕ} (a b : ScalarSpan capacity) : Prop :=
  a.limit≤b.header ∨b.limit≤a.header

structure ScalarAllocation {capacity : ℕ} (before : ScalarArena capacity) (length : ℕ) where
  after : ScalarArena capacity
  span : ScalarSpan capacity
  header_eq : span.header=before.cursor
  length_eq : span.length=length
  cursor_eq : after.cursor=span.limit

/-- Reserve a distinct span after the caller's currently live arena prefix.
`space` is a structural capacity certificate, never an operation-count premise.
Header addresses and payload/limit words are actually computed. -/
def allocateScalarSpan {capacity : ℕ} (before : ScalarArena capacity) (length : ℕ)
    (space : before.cursor+3+length≤capacity) : Comp (ScalarAllocation before length) :=by
  let cursor:=Comp.emit .wordAdd (before.cursor+0)
  let header1:=Comp.emit .wordAdd (cursor.val+1)
  let header2:=Comp.emit .wordAdd (header1.val+1)
  let payload:=Comp.emit .wordAdd (header2.val+1)
  let limit:=Comp.emit .wordAdd (payload.val+length)
  -- Each header store names its computed address and stored word. These pairs
  -- are instruction descriptors, not freshly allocated two-cell records.
  let storedPayload:=Comp.emit .arrayWrite (cursor.val,payload.val)
  let storedLength:=Comp.emit .arrayWrite (header1.val,length)
  let storedLimit:=Comp.emit .arrayWrite (header2.val,limit.val)
  let next:=Comp.emit .wordAdd (limit.val+0)
  have hp : storedPayload.val.2=before.cursor+3 :=by change before.cursor+1+1+1=before.cursor+3;omega
  have hl : storedLimit.val.2=storedPayload.val.2+storedLength.val.2 :=rfl
  have hb : storedLimit.val.2≤capacity :=by rw [hl,hp];exact space
  exact {
    val := {
      after := ⟨next.val,hb⟩
      span := {
        header := storedPayload.val.1
        payload := storedPayload.val.2
        length := storedLength.val.2
        limit := storedLimit.val.2
        payload_eq := hp
        limit_eq := hl
        limit_le := hb }
      header_eq := rfl
      length_eq := rfl
      cursor_eq := rfl }
    trace := cursor.trace++header1.trace++header2.trace++payload.trace++limit.trace++
      storedPayload.trace++storedLength.trace++storedLimit.trace++next.trace}

theorem allocateScalarSpan_cost {capacity : ℕ} (before : ScalarArena capacity) (length : ℕ)
    (space : before.cursor+3+length≤capacity) : (allocateScalarSpan before length space).cost=9 :=rfl

theorem allocateScalarSpan_disjoint {capacity : ℕ} (before : ScalarArena capacity) (n m : ℕ)
    (firstSpace : before.cursor+3+n≤capacity)
    (secondSpace : (allocateScalarSpan before n firstSpace).val.after.cursor+3+m≤capacity) :
    ScalarSpan.Disjoint (allocateScalarSpan before n firstSpace).val.span
      (allocateScalarSpan (allocateScalarSpan before n firstSpace).val.after m secondSpace).val.span :=by
  left
  rw [(allocateScalarSpan (allocateScalarSpan before n firstSpace).val.after m secondSpace).val.header_eq,
    (allocateScalarSpan before n firstSpace).val.cursor_eq]

structure ScalarCheckpoint (capacity : ℕ) where
  saved : ℕ
  saved_le : saved≤capacity

@[inline] def checkpointScalarArena {capacity : ℕ} (arena : ScalarArena capacity) : Comp (ScalarCheckpoint capacity) :=
  (Comp.emit .wordAdd (arena.cursor+0)).bindCertified fun saved hs=>
    Comp.emit .wordAdd ⟨saved+0,by rw [hs];exact arena.cursor_le⟩

theorem checkpointScalarArena_saved {capacity : ℕ} (arena : ScalarArena capacity) :
    (checkpointScalarArena arena).val.saved=arena.cursor :=rfl

theorem checkpointScalarArena_cost {capacity : ℕ} (arena : ScalarArena capacity) :
    (checkpointScalarArena arena).cost=2 :=rfl

/-- This inventory must include every still-referenced object in the arena.
The permission states that none of those spans would be overwritten by reuse.
It cannot be inferred merely from a constructor having returned. -/
def ScalarReleasePermit {capacity : ℕ} (live : List (ScalarSpan capacity))
    (checkpoint : ScalarCheckpoint capacity) : Prop :=∀span∈live,span.limit≤checkpoint.saved

@[inline] def restoreScalarArena {capacity : ℕ} (arena : ScalarArena capacity)
    (checkpoint : ScalarCheckpoint capacity) (_older : checkpoint.saved≤arena.cursor)
    (_live : List (ScalarSpan capacity)) (_permission : ScalarReleasePermit _live checkpoint) :
    Comp (ScalarArena capacity) :=
  (Comp.emit .wordAdd (checkpoint.saved+0)).bindCertified fun saved hs=>
    Comp.emit .wordAdd ⟨saved+0,by rw [hs];exact checkpoint.saved_le⟩

theorem restoreScalarArena_cursor {capacity : ℕ} (arena : ScalarArena capacity)
    (checkpoint : ScalarCheckpoint capacity) (older : checkpoint.saved≤arena.cursor)
    (live : List (ScalarSpan capacity)) (permission : ScalarReleasePermit live checkpoint) :
    (restoreScalarArena arena checkpoint older live permission).val.cursor=checkpoint.saved :=rfl

theorem restoreScalarArena_cost {capacity : ℕ} (arena : ScalarArena capacity)
    (checkpoint : ScalarCheckpoint capacity) (older : checkpoint.saved≤arena.cursor)
    (live : List (ScalarSpan capacity)) (permission : ScalarReleasePermit live checkpoint) :
    (restoreScalarArena arena checkpoint older live permission).cost=2 :=rfl

theorem restoreScalarArena_preserves_live {capacity : ℕ} (arena : ScalarArena capacity)
    (checkpoint : ScalarCheckpoint capacity) (older : checkpoint.saved≤arena.cursor)
    (live : List (ScalarSpan capacity)) (permission : ScalarReleasePermit live checkpoint)
    (span : ScalarSpan capacity) (hspan : span∈live) :
    span.limit≤(restoreScalarArena arena checkpoint older live permission).val.cursor :=permission span hspan

end SSSP.Primitives
