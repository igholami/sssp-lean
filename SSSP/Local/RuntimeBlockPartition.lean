import SSSP.Local.StateArcCandidates
import SSSP.Primitives.ComponentLabels
import SSSP.Primitives.PackedVertexEquiv

/-! Runtime component identifiers for bidirectional blocks. Canonical quotient
identifiers are used only in the transport theorem, never computed or copied. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

 def readIntrastatePairs {n : ℕ} (index : StateVertex P ≃ Fin n) :
    List (StoredArcRecord P) → Comp (List (Fin n × Fin n))
  | [] => Comp.pure []
  | r::rest => Comp.bind (Comp.emit .arrayRead r.2.2.isIntrastate) fun take =>
      Comp.bind (Comp.emit .branch take) fun take =>
      Comp.bind (readIntrastatePairs index rest) fun tail =>
        if take then Comp.bind (Comp.emit .arrayRead (index r.1)) fun source =>
          Comp.bind (Comp.emit .arrayRead (index r.2.1)) fun target =>
            Comp.emit .arrayWrite ((source,target)::tail)
        else Comp.pure tail

 theorem readIntrastatePairs_val {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (StoredArcRecord P)) :
    (readIntrastatePairs P index arcs).val = arcs.filterMap (fun r =>
      if r.2.2.isIntrastate then some (index r.1,index r.2.1) else none) := by
  induction arcs with
  | nil => rfl
  | cons r rest ih =>
    simp only [readIntrastatePairs,Comp.bind_val',Comp.emit_val,ih,List.filterMap_cons]
    cases r.2.2.isIntrastate <;> rfl

 theorem readIntrastatePairs_mem {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (StoredArcRecord P))
    (u v : Fin n) :
    (u,v)∈(readIntrastatePairs P index arcs).val ↔
      ∃ x y e, (x,y,ArcKind.intrastate e)∈arcs ∧ u=index x ∧ v=index y := by
  rw [readIntrastatePairs_val,List.mem_filterMap]
  constructor
  · rintro ⟨⟨x,y,kind⟩,hm,he⟩
    cases kind with
    | intrastate e =>
      simp only [ArcKind.isIntrastate,if_true,Option.some.injEq,Prod.mk.injEq] at he
      exact ⟨x,y,e,hm,he.1.symm,he.2.symm⟩
    | _ => simp [ArcKind.isIntrastate] at he
  · rintro ⟨x,y,e,hm,hu,hv⟩
    exact ⟨(x,y,.intrastate e),hm,by simp [ArcKind.isIntrastate,hu,hv]⟩

 theorem readIntrastatePairs_cost {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (StoredArcRecord P)) :
    (readIntrastatePairs P index arcs).cost ≤ 5*arcs.length := by
  induction arcs with
  | nil => rfl
  | cons r rest ih =>
    simp only [readIntrastatePairs,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases r.2.2.isIntrastate <;> simp [Comp.bind_cost',Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

 theorem intrastateUnion_iff {n : ℕ} (index : StateVertex P ≃ Fin n) (arcs : List (StoredArcRecord P))
    (ha : ∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind) (u v : Fin n) :
    ufEquiv ((readIntrastatePairs P index arcs).val.map (fun p => UFOp.union p.1 p.2)) u v ↔
      P.InSameBlock (index.symm u) (index.symm v) := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨⟨s,t⟩,hm,he⟩ := List.mem_map.mp hab
      simp only [UFOp.union.injEq] at he
      obtain ⟨x,y,e,har,hx,hy⟩ := (readIntrastatePairs_mem P index arcs s t).mp hm
      have hs : index.symm a=x := by rw [← he.1,hx,Equiv.symm_apply_apply]
      have ht : index.symm b=y := by rw [← he.2,hy,Equiv.symm_apply_apply]
      rw [hs,ht]
      exact Relation.ReflTransGen.single ⟨e,(ha x y _).mp har⟩
    | refl a => exact P.inSameBlock_refl _
    | symm a b hab ih => exact P.inSameBlock_symm ih
    | trans a b c hab hbc ih1 ih2 => exact P.inSameBlock_trans ih1 ih2
  · intro h
    have hg : ∀ {x y : StateVertex P}, P.InSameBlock x y →
        ufEquiv ((readIntrastatePairs P index arcs).val.map (fun p => UFOp.union p.1 p.2)) (index x) (index y) := by
      intro x y hh
      induction hh with
      | refl => exact Relation.EqvGen.refl _
      | @tail b c hab hbc ih =>
        obtain ⟨e,he⟩ := hbc
        apply Relation.EqvGen.trans _ _ _ ih
        apply Relation.EqvGen.rel
        exact List.mem_map.mpr ⟨(index b,index c),
          (readIntrastatePairs_mem P index arcs _ _).mpr ⟨b,c,e,(ha _ _ _).mpr he,rfl,rfl⟩,rfl⟩
    simpa only [Equiv.apply_symm_apply] using hg h

structure RuntimeBlockPartition {n : ℕ} (index : StateVertex P ≃ Fin n) where
  size : ℕ
  stateBlock : Fin n → Fin size
  representative : Fin size → StateVertex P
  same_iff : ∀ x y, stateBlock (index x)=stateBlock (index y) ↔ P.InSameBlock x y
  representative_eq : ∀ b,stateBlock (index (representative b))=b

namespace RuntimeBlockPartition
variable {P} {n : ℕ} {index : StateVertex P ≃ Fin n} (partition : RuntimeBlockPartition P index)

/-- Proof-only identification of runtime components with the mathematical
quotient. The implementation operates entirely on `stateBlock` identifiers. -/
noncomputable def quotientEquiv : Fin partition.size ≃ Quotient P.blockSetoid :=
  Equiv.ofBijective (fun b => Quotient.mk P.blockSetoid (partition.representative b)) (by
    constructor
    · intro b c he
      have hr : P.InSameBlock (partition.representative b) (partition.representative c) := Quotient.exact he
      have hh := (partition.same_iff _ _).mpr hr
      simpa only [partition.representative_eq] using hh
    · intro q
      refine Quotient.inductionOn q (fun z => ?_)
      refine ⟨partition.stateBlock (index z),?_⟩
      apply Quotient.sound
      apply (partition.same_iff _ _).mp
      rw [partition.representative_eq])

noncomputable def canonicalEquiv : Fin partition.size ≃ Fin P.numBlocks :=
  partition.quotientEquiv.trans P.blockEquiv

 theorem canonicalEquiv_block (z : StateVertex P) :
    partition.canonicalEquiv (partition.stateBlock (index z))=P.blockOf z := by
  change P.blockEquiv (Quotient.mk P.blockSetoid (partition.representative (partition.stateBlock (index z))))=
    P.blockEquiv (Quotient.mk P.blockSetoid z)
  congr 1
  apply Quotient.sound
  apply (partition.same_iff _ _).mp
  rw [partition.representative_eq]
end RuntimeBlockPartition
end SSSP.Local
