import SSSP.Local.GridClassification
import SSSP.Primitives.KruskalEventEnumeration

/-! Classify event weights using retained support-window indices. No global
search or real sorting is performed. Window coverage is a caller obligation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

structure WindowedJoinRecord (grid : DoublingGrid) (n : ℕ) where
  original : WeightedMergeRecord n
  lo : ℕ
  hi : ℕ
  coverage : ∃i : Fin grid.len,grid.base i ≤ original.2.2 ∧original.2.2 < 2*grid.base i ∧
    lo ≤ i.val ∧i.val ≤ hi

structure ClassifiedJoinRecord (grid : DoublingGrid) (n : ℕ) where
  original : WeightedMergeRecord n
  classID : Fin grid.len
  lower : ℝ
  lower_eq : lower=grid.base classID
  lower_le : lower ≤ original.2.2
  upper_lt : original.2.2 < 2*lower

def ClassifiedJoinRecord.rounded {grid : DoublingGrid} {n : ℕ}
    (record : ClassifiedJoinRecord grid n) : WeightedMergeRecord n :=
  (record.original.1,record.original.2.1,record.lower)

noncomputable def classifyWindowedJoinRecord {n : ℕ} (grid : DoublingGrid)
    (input : WindowedJoinRecord grid n) :
    Comp {out : ClassifiedJoinRecord grid n //out.original=input.original} := by
  let source:=Comp.emit .arrayRead input.original.1
  let target:=Comp.emit .arrayRead input.original.2.1
  let weight:=Comp.emit .arrayRead input.original.2.2
  let lo:=Comp.emit .arrayRead input.lo
  let hi:=Comp.emit .arrayRead input.hi
  let classID:=classifyStoredGrid grid lo.val hi.val weight.val
  have hspec : classID.val < grid.len ∧ ∀hb : classID.val < grid.len,
      grid.base ⟨classID.val,hb⟩ ≤ input.original.2.2 ∧
        input.original.2.2 < 2*grid.base ⟨classID.val,hb⟩ := by
    obtain ⟨i,hlo,hhi,hil,hih⟩:=input.coverage
    have hc : classID.val=i.val :=classifyStoredGrid_correct grid input.lo input.hi input.original.2.2 i hlo hhi hil hih
    refine ⟨by rw [hc];exact i.isLt,?_⟩
    intro hb
    have he : (⟨classID.val,hb⟩ : Fin grid.len)=i :=Fin.ext hc
    rw [he]
    exact ⟨hlo,hhi⟩
  have hb : classID.val < grid.len :=hspec.1
  let id : Fin grid.len :=⟨classID.val,hb⟩
  let lower:=Comp.emit .arrayRead (grid.base id)
  let stored:=Comp.emitN .arrayWrite 5 (source.val,target.val,weight.val,id,lower.val)
  exact {
    val :=⟨{
      original :=(stored.val.1,stored.val.2.1,stored.val.2.2.1)
      classID :=stored.val.2.2.2.1
      lower :=stored.val.2.2.2.2
      lower_eq :=rfl
      lower_le :=(hspec.2 hb).1
      upper_lt :=(hspec.2 hb).2 },rfl⟩
    trace :=source.trace++target.trace++weight.trace++lo.trace++hi.trace++classID.trace++lower.trace++stored.trace }

theorem classifyWindowedJoinRecord_cost {n : ℕ} (grid : DoublingGrid)
    (input : WindowedJoinRecord grid n) :
    (classifyWindowedJoinRecord grid input).cost ≤ 
      27+32*(Nat.clog 2 (input.hi-input.lo+2)+1) := by
  have h:=classifyStoredGrid_cost grid input.lo input.hi input.original.2.2
  unfold classifyWindowedJoinRecord
  simp only [Comp.cost,List.length_append,Comp.emit,Comp.emitN,List.length_cons,
    List.length_nil,List.length_replicate]
  change 1+1+1+1+1+(classifyStoredGrid grid input.lo input.hi input.original.2.2).cost+1+5 ≤ _
  omega

noncomputable def classifyWindowedJoinRecords {n : ℕ} (grid : DoublingGrid) :
    List (WindowedJoinRecord grid n) → Comp (List (ClassifiedJoinRecord grid n))
  | [] =>Comp.pure []
  | e::rest =>Comp.bind (classifyWindowedJoinRecord grid e) fun head =>
      Comp.bind (classifyWindowedJoinRecords grid rest) fun tail =>
        Comp.emit .arrayWrite (head.val::tail)

theorem classifyWindowedJoinRecords_originals {n : ℕ} (grid : DoublingGrid)
    (inputs : List (WindowedJoinRecord grid n)) :
    (classifyWindowedJoinRecords grid inputs).val.map ClassifiedJoinRecord.original=
      inputs.map WindowedJoinRecord.original := by
  induction inputs with
  | nil =>rfl
  | cons e rest ih =>
    simp only [classifyWindowedJoinRecords,Comp.bind_val',Comp.emit_val,List.map_cons,ih,
      (classifyWindowedJoinRecord grid e).val.property]

theorem classifyWindowedJoinRecords_cost {n : ℕ} (grid : DoublingGrid)
    (inputs : List (WindowedJoinRecord grid n)) (width : ℕ)
    (hw : ∀e∈inputs,e.hi-e.lo ≤ width) :
    (classifyWindowedJoinRecords grid inputs).cost ≤ 
      (28+32*(Nat.clog 2 (width+2)+1))*inputs.length := by
  induction inputs with
  | nil =>rfl
  | cons e rest ih =>
    have hh:=classifyWindowedJoinRecord_cost grid e
    have hl:=Nat.clog_mono_right 2 (show e.hi-e.lo+2 ≤ width+2 by have:=hw e List.mem_cons_self;omega)
    have ht:=ih (fun e he =>hw e (List.mem_cons_of_mem _ he))
    simp only [classifyWindowedJoinRecords,Comp.bind_cost',Comp.emit_cost,List.length_cons]
    nlinarith

theorem ClassifiedJoinRecord.class_boundary {grid : DoublingGrid} {n : ℕ}
    (e : ClassifiedJoinRecord grid n) (i : Fin grid.len) :
    e.lower ≤ grid.base i ↔ e.original.2.2 < 2*grid.base i := by
  rw [e.lower_eq]
  constructor
  · intro h
    exact e.upper_lt.trans_le (by rw [e.lower_eq];linarith)
  · intro h
    by_cases he : e.classID=i
    · rw [he]
    · have hle : e.classID.val < i.val := by
        by_contra hn
        have hstep:=grid.base_strictMono (i:=i) (j:=e.classID) (show i.val < e.classID.val by
          have hne : e.classID.val≠i.val :=fun hh =>he (Fin.ext hh)
          omega)
        have hlow:=e.lower_le
        rw [e.lower_eq] at hlow
        linarith
      have hstep:=grid.base_strictMono hle
      have hp:=grid.base_pos e.classID
      linarith

end SSSP.Local
