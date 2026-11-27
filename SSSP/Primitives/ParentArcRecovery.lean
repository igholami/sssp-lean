import SSSP.Primitives.DirectedAdjacency

set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

/-- Recover edge identifiers from a stored vertex-parent array in one arc
scan. Parallel arcs may overwrite one another; every retained arc has the
required endpoints. -/
noncomputable def recoverParentArcs {n m : ℕ}
    (parent : Fin n → Option (Fin n)) :
    List (Fin n × Fin n × Fin m) → Comp (Fin n → Option (Fin n × Fin m))
  | [] => Comp.emitN .arrayWrite n (fun _ => none)
  | arc :: rest => Comp.bind (recoverParentArcs parent rest) fun out =>
      Comp.bind (Comp.emitN .arrayRead 3 arc) fun item =>
        Comp.bind (Comp.emit .arrayRead (parent item.2.1)) fun previous =>
          Comp.bind (Comp.emit .wordCmp (decide (previous = some item.1))) fun matched =>
            Comp.bind (Comp.emit .branch matched) fun matched =>
              if matched then Comp.emit .arrayWrite
                (Function.update out item.2.1 (some (item.1,item.2.2)))
              else Comp.pure out

theorem recoverParentArcs_step {n m : ℕ} (parent : Fin n → Option (Fin n))
    (arc : Fin n × Fin n × Fin m) (rest : List (Fin n × Fin n × Fin m)) :
    (recoverParentArcs parent (arc :: rest)).val =
      if parent arc.2.1 = some arc.1 then
        Function.update (recoverParentArcs parent rest).val arc.2.1 (some (arc.1,arc.2.2))
      else (recoverParentArcs parent rest).val := by
  by_cases hp : parent arc.2.1 = some arc.1 <;>
    simp [recoverParentArcs,Comp.bind_val',Comp.emitN_val,Comp.emit_val,hp]

theorem recoverParentArcs_cost {n m : ℕ} (parent : Fin n → Option (Fin n))
    (arcs : List (Fin n × Fin n × Fin m)) :
    (recoverParentArcs parent arcs).cost ≤ n + 7*arcs.length := by
  induction arcs with
  | nil => simp [recoverParentArcs]
  | cons arc rest ih =>
    by_cases hp : parent arc.2.1 = some arc.1 <;>
      simp [recoverParentArcs,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,
        Comp.emitN_val,Comp.emit_val,List.length_cons,hp] <;> omega

theorem recoverParentArcs_some {n m : ℕ} (parent : Fin n → Option (Fin n))
    (arcs : List (Fin n × Fin n × Fin m)) (v p : Fin n) (e : Fin m)
    (h : (recoverParentArcs parent arcs).val v = some (p,e)) :
    (p,v,e) ∈ arcs ∧ parent v = some p := by
  induction arcs with
  | nil => simp [recoverParentArcs,Comp.emitN_val] at h
  | cons arc rest ih =>
    rw [recoverParentArcs_step] at h
    split_ifs at h with hp
    · by_cases hv : v = arc.2.1
      · subst v
        rw [Function.update_self] at h
        have he : (arc.1,arc.2.2) = (p,e) := Option.some.inj h
        have hparts := Prod.mk.inj he
        rcases arc with ⟨u,w,f⟩
        dsimp only at hparts hp ⊢
        rcases hparts with ⟨rfl,rfl⟩
        exact ⟨List.mem_cons_self ..,hp⟩
      · rw [Function.update_of_ne hv] at h
        obtain ⟨hm,hp⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm,hp⟩
    · obtain ⟨hm,hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm,hp⟩

theorem recoverParentArcs_hit {n m : ℕ} (parent : Fin n → Option (Fin n))
    (arcs : List (Fin n × Fin n × Fin m)) (v p : Fin n)
    (hp : parent v = some p) (hhit : ∃ e, (p,v,e) ∈ arcs) :
    ∃ e, (recoverParentArcs parent arcs).val v = some (p,e) := by
  induction arcs with
  | nil => simpa using hhit
  | cons arc rest ih =>
    rw [recoverParentArcs_step]
    by_cases hv : v = arc.2.1
    · subst v
      by_cases hu : p = arc.1
      · subst p
        rw [if_pos hp,Function.update_self]
        exact ⟨arc.2.2,rfl⟩
      · have hnot : parent arc.2.1 ≠ some arc.1 := by
          rw [hp]; exact fun h => hu (Option.some.inj h)
        rw [if_neg hnot]
        apply ih
        obtain ⟨e,he⟩ := hhit
        rcases List.mem_cons.mp he with he | he
        · exact False.elim (hu (congrArg Prod.fst he))
        · exact ⟨e,he⟩
    · have htail : ∃ e, (p,v,e) ∈ rest := by
        obtain ⟨e,he⟩ := hhit
        rcases List.mem_cons.mp he with he | he
        · exact False.elim (hv (congrArg (fun a => a.2.1) he))
        · exact ⟨e,he⟩
      obtain ⟨e,he⟩ := ih htail
      split_ifs <;> (try simp only [Function.update_of_ne hv]) <;> exact ⟨e,he⟩

theorem recoverParentArcs_none {n m : ℕ} (parent : Fin n → Option (Fin n))
    (arcs : List (Fin n × Fin n × Fin m)) (v : Fin n) (hp : parent v = none) :
    (recoverParentArcs parent arcs).val v = none := by
  cases h : (recoverParentArcs parent arcs).val v with
  | none => rfl
  | some pe =>
    obtain ⟨_,hh⟩ := recoverParentArcs_some parent arcs v pe.1 pe.2 h
    rw [hp] at hh
    cases hh

end SSSP.Primitives
