import SSSP.Routing.StoredRandomRows
set_option autoImplicit false
namespace SSSP.Routing
open SSSP.Model
open scoped Classical

 theorem sampling_seq_ofComp_cost {α β : Type} (run : Comp α) (next : α→LVComp β) :
    LVComp.expectedCost (LVComp.seq (LVComp.ofComp run) next)=
      (run.cost : ENNReal)+LVComp.expectedCost (next run.val) :=by
  rw [seq_expectedCost_exact,valPMF_ofComp,LVComp.ofComp_expectedCost]
  rw [tsum_eq_single run.val]
  · simp
  · intro other ne
    simp [PMF.pure_apply,ne]

 theorem sampling_seq_cost_increment {α β : Type} (run : LVComp α)
    (left right : α→LVComp β) (extra : ENNReal)
    (cost : ∀a,LVComp.expectedCost (left a)=LVComp.expectedCost (right a)+extra) :
    LVComp.expectedCost (LVComp.seq run left)=LVComp.expectedCost (LVComp.seq run right)+extra :=by
  rw [seq_expectedCost_exact,seq_expectedCost_exact]
  simp_rw [cost,mul_add]
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
  ac_rfl

 theorem sampling_seq_cost_constant {α β : Type} (run : LVComp α)
    (next : α→LVComp β) (cost : ENNReal)
    (constant : ∀a,LVComp.expectedCost (next a)=cost) :
    LVComp.expectedCost (LVComp.seq run next)=LVComp.expectedCost run+cost :=by
  rw [seq_expectedCost_exact]
  simp_rw [constant]
  rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]

 theorem sampling_support_reference {α : Type} (left right : LVComp α)
    (law : valPMF left=valPMF right) (c : Comp α) (hc : c∈left.support) :
    ∃d∈right.support,d.val=c.val :=by
  have member : c.val∈(valPMF left).support :=by
    change c.val∈(left.bind fun d =>PMF.pure d.val).support
    simp only [PMF.mem_support_bind_iff]
    exact ⟨c,hc,by simp⟩
  rw [law] at member
  change c.val∈(right.bind fun d =>PMF.pure d.val).support at member
  rw [PMF.mem_support_bind_iff] at member
  rcases member with ⟨d,hd,equal⟩
  have equal' : c.val=d.val :=by simpa using equal
  exact ⟨d,hd,equal'.symm⟩

 theorem independentRows_cost_increment {α : Type} {L : ℕ}
    (left right : Fin L→LVComp α) (extra : ENNReal)
    (cost : ∀i,LVComp.expectedCost (left i)=LVComp.expectedCost (right i)+extra) :
    ∀k hk,LVComp.expectedCost (independentRows left k hk)=
      LVComp.expectedCost (independentRows right k hk)+(k:ENNReal)*extra :=by
  intro k
  induction k with
  | zero =>intro hk;simp [independentRows,LVComp.ofComp_expectedCost]
  | succ k ih =>
    intro hk
    have tail (sample : LVComp α) (previous : Fin k→α) :
        LVComp.expectedCost (LVComp.seq sample fun row =>
          LVComp.ofComp (Comp.pure fun r : Fin (k+1) =>
            if hr : r.val<k then previous ⟨r.val,hr⟩ else row))=
          LVComp.expectedCost sample :=by
      rw [sampling_seq_cost_constant _ _ 0 (by
        intro row;simp only [LVComp.ofComp_expectedCost,Comp.pure_cost,Nat.cast_zero]),add_zero]
    simp only [independentRows]
    rw [sampling_seq_cost_constant _ _ _ (tail (left ⟨k,hk⟩)),
      sampling_seq_cost_constant _ _ _ (tail (right ⟨k,hk⟩)),ih,cost]
    push_cast
    ring

 theorem independentRows_valPMF_congr {α : Type} {L : ℕ}
    (left right : Fin L→LVComp α)
    (law : ∀i,valPMF (left i)=valPMF (right i)) :
    ∀k hk,valPMF (independentRows left k hk)=valPMF (independentRows right k hk) :=by
  intro k
  induction k with
  | zero =>intro hk;rfl
  | succ k ih =>
    intro hk
    simp only [independentRows,valPMF_seq,ih,law]

 theorem sampleStoredRows_cost_increment {α : Type} {L : ℕ}
    (left right : Fin L→LVComp α) (fallback : α) (extra : ENNReal)
    (cost : ∀i,LVComp.expectedCost (left i)=LVComp.expectedCost (right i)+extra) :
    LVComp.expectedCost (sampleStoredRows left fallback)=
      LVComp.expectedCost (sampleStoredRows right fallback)+(L:ENNReal)*extra :=by
  rw [sampleStoredRows_expectedCost,sampleStoredRows_expectedCost,
    independentRows_cost_increment left right extra cost]
  ac_rfl

 theorem sampleStoredRows_valPMF_congr {α : Type} {L : ℕ}
    (left right : Fin L→LVComp α) (fallback : α)
    (law : ∀i,valPMF (left i)=valPMF (right i)) :
    valPMF (sampleStoredRows left fallback)=valPMF (sampleStoredRows right fallback) :=by
  rw [sampleStoredRows_valPMF,sampleStoredRows_valPMF]
  exact independentRows_valPMF_congr left right law L (le_refl L)
end SSSP.Routing
