import SSSP.Primitives.WitnessedMinima
import SSSP.Primitives.DependentTable

/-! Follow an actual minimizing state pointer to its retained origin record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

abbrev ArgminOriginRecord (n m : ℕ) :=ℝ×Fin n×ℝ×Fin m

noncomputable def lookupArgminOrigin {n m k : ℕ}
    (minima : Fin k →WitnessedMinimum (Fin n)) (origins : Fin n →WitnessedMinimum (Fin m))
    (B : Fin k) : Comp (Option (ArgminOriginRecord n m)) :=
  Comp.bind (Comp.emit .arrayRead (minima B)) fun minimum =>
  Comp.bind (Comp.emit .branch minimum) fun minimum =>
    match minimum with
    | none =>Comp.emit .arrayWrite none
    | some (value,state) =>
      Comp.bind (Comp.emit .arrayRead (origins state)) fun origin =>
      Comp.bind (Comp.emit .branch origin) fun origin =>
        match origin with
        | none =>Comp.emit .arrayWrite none
        | some (weight,id) =>Comp.emitN .arrayWrite 4 (some (value,state,weight,id))

@[simp] theorem lookupArgminOrigin_val {n m k : ℕ}
    (minima : Fin k →WitnessedMinimum (Fin n)) (origins : Fin n →WitnessedMinimum (Fin m))
    (B : Fin k) :
    (lookupArgminOrigin minima origins B).val=
      (minima B).bind (fun entry =>(origins entry.2).map (fun origin =>(entry.1,entry.2,origin.1,origin.2))) := by
  simp only [lookupArgminOrigin,Comp.bind_val',Comp.emit_val]
  cases minima B with
  | none =>rfl
  | some entry =>
    rcases entry with ⟨value,state⟩
    simp only [Comp.bind_val',Comp.emit_val]
    change _=(origins state).map (fun origin =>(value,state,origin.1,origin.2))
    cases origins state with
    | none =>rfl
    | some origin =>cases origin;rfl

theorem lookupArgminOrigin_found {n m k : ℕ}
    (minima : Fin k →WitnessedMinimum (Fin n)) (origins : Fin n →WitnessedMinimum (Fin m))
    (B : Fin k) (value : ℝ) (state : Fin n) (weight : ℝ) (id : Fin m) :
    (lookupArgminOrigin minima origins B).val=some (value,state,weight,id) ↔
      minima B=some (value,state) ∧origins state=some (weight,id) := by
  rw [lookupArgminOrigin_val]
  simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨v,s⟩,hm,⟨⟨w,e⟩,ho,he⟩⟩
    have hv : v=value :=congrArg Prod.fst he
    have hs : s=state :=congrArg (fun r : ArgminOriginRecord n m =>r.2.1) he
    have hw : w=weight :=congrArg (fun r : ArgminOriginRecord n m =>r.2.2.1) he
    have hi : e=id :=congrArg (fun r : ArgminOriginRecord n m =>r.2.2.2) he
    subst v s w e
    exact ⟨hm,ho⟩
  · rintro ⟨hm,ho⟩
    exact ⟨(value,state),hm,(weight,id),ho,rfl⟩

theorem lookupArgminOrigin_cost {n m k : ℕ}
    (minima : Fin k →WitnessedMinimum (Fin n)) (origins : Fin n →WitnessedMinimum (Fin m))
    (B : Fin k) : (lookupArgminOrigin minima origins B).cost ≤ 8 := by
  simp only [lookupArgminOrigin,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases hm : minima B with
  | none =>norm_num [Comp.emit_cost]
  | some entry =>
    rcases entry with ⟨value,state⟩
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases origins state with
    | none =>norm_num [Comp.emit_cost]
    | some origin =>cases origin;norm_num [Comp.emitN_cost]

noncomputable def readCertifiedArgminOrigin {n m k : ℕ}
    (minima : Fin k →WitnessedMinimum (Fin n)) (origins : Fin n →WitnessedMinimum (Fin m))
    (B : Fin k) : Comp {entry : Option (ArgminOriginRecord n m) //entry=(lookupArgminOrigin minima origins B).val} :=
  let run:=lookupArgminOrigin minima origins B
  {val:=⟨run.val,rfl⟩,trace:=run.trace}

noncomputable def buildArgminOriginTable {n m k : ℕ}
    (minima : Fin k →WitnessedMinimum (Fin n)) (origins : Fin n →WitnessedMinimum (Fin m)) :
    Comp {table : Fin k →Option (ArgminOriginRecord n m) //
      ∀B,table B=(lookupArgminOrigin minima origins B).val} :=
  let rows:=buildDependentTable (readCertifiedArgminOrigin minima origins)
  {val:=⟨fun B =>(rows.val B).val,fun B =>(rows.val B).property⟩,trace:=rows.trace}

theorem buildArgminOriginTable_cost {n m k : ℕ}
    (minima : Fin k →WitnessedMinimum (Fin n)) (origins : Fin n →WitnessedMinimum (Fin m)) :
    (buildArgminOriginTable minima origins).cost ≤ 10*k := by
  change (buildDependentTable (readCertifiedArgminOrigin minima origins)).cost ≤ _
  rw [buildDependentTable_cost]
  have h : ((List.finRange k).map (fun B =>(readCertifiedArgminOrigin minima origins B).cost)).sum ≤
      ((List.finRange k).map (fun _ =>8)).sum :=by
    apply List.sum_le_sum
    intro B hb
    exact lookupArgminOrigin_cost minima origins B
  simp only [List.map_const',List.length_finRange,List.sum_replicate,smul_eq_mul] at h
  omega

end SSSP.Primitives
