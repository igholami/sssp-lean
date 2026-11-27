import SSSP.Local.StatePackingConstruction
import SSSP.Primitives.BucketConstruction

/-! Decode the actual enumerated raw copy IDs and build physical-vertex buckets. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

 def decodeStateCopiesAux (copies : StateCopyEnumeration P) :
    List {raw : Fin (G.n*4) //raw∈copies.ids} → Comp (List (StateVertex P))
  | [] => Comp.pure []
  | raw::rest => Comp.bind (Comp.emit .wordShift ((stateRawIdentifierEquiv P copies).symm raw)) fun state =>
      Comp.bind (decodeStateCopiesAux copies rest) fun tail => Comp.emit .arrayWrite (state::tail)

@[simp] theorem decodeStateCopiesAux_val (copies : StateCopyEnumeration P)
    (raws : List {raw : Fin (G.n*4) //raw∈copies.ids}) :
    (decodeStateCopiesAux P copies raws).val=raws.map (stateRawIdentifierEquiv P copies).symm := by
  induction raws with
  | nil => rfl
  | cons raw raws ih => simp [decodeStateCopiesAux,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem decodeStateCopiesAux_cost (copies : StateCopyEnumeration P)
    (raws : List {raw : Fin (G.n*4) //raw∈copies.ids}) :
    (decodeStateCopiesAux P copies raws).cost=2*raws.length := by
  induction raws with
  | nil => rfl
  | cons raw raws ih => simp [decodeStateCopiesAux,Comp.bind_cost',Comp.emit_cost,ih]; omega

 def decodeStateCopies (copies : StateCopyEnumeration P) : Comp (List (StateVertex P)) :=
  decodeStateCopiesAux P copies copies.ids.attach

 theorem decodeStateCopies_complete (copies : StateCopyEnumeration P) (z : StateVertex P) :
    z∈(decodeStateCopies P copies).val := by
  rw [decodeStateCopies,decodeStateCopiesAux_val,List.mem_map]
  exact ⟨stateRawIdentifierEquiv P copies z,List.mem_attach _ _,(stateRawIdentifierEquiv P copies).symm_apply_apply z⟩

 theorem decodeStateCopies_nodup (copies : StateCopyEnumeration P) :
    (decodeStateCopies P copies).val.Nodup := by
  rw [decodeStateCopies,decodeStateCopiesAux_val]
  exact copies.nodup.attach.map (stateRawIdentifierEquiv P copies).symm.injective

@[simp] theorem decodeStateCopies_cost (copies : StateCopyEnumeration P) :
    (decodeStateCopies P copies).cost=2*copies.ids.length := by
  simp [decodeStateCopies]

 def buildStateCopyBuckets (copies : StateCopyEnumeration P) : Comp (Fin G.n → List (StateVertex P)) :=
  Comp.bind (decodeStateCopies P copies) fun states =>
    buildBuckets P.statePhys id states

 theorem buildStateCopyBuckets_mem (copies : StateCopyEnumeration P) (v : Fin G.n) (z : StateVertex P) :
    z∈(buildStateCopyBuckets P copies).val v ↔ P.statePhys z=v := by
  simp only [buildStateCopyBuckets,Comp.bind_val',Comp.emitN_val,buildBuckets_mem,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨a,_,ha,hz⟩
    subst z
    exact ha
  · intro hz
    exact ⟨z,decodeStateCopies_complete P copies z,hz,rfl⟩

 theorem buildStateCopyBuckets_length (copies : StateCopyEnumeration P) (v : Fin G.n) :
    ((buildStateCopyBuckets P copies).val v).length ≤ 4 := by
  let states := (buildStateCopyBuckets P copies).val v
  have hnd : states.Nodup := by
    change ((buildBuckets P.statePhys id (decodeStateCopies P copies).val).val v).Nodup
    rw [buildBuckets_val,List.map_id]
    exact (decodeStateCopies_nodup P copies).filter _
  have hk : (states.map P.stateKind).Nodup := hnd.map_on (by
    intro x hx y hy he
    have hx' := (buildStateCopyBuckets_mem P copies v x).mp hx
    have hy' := (buildStateCopyBuckets_mem P copies v y).mp hy
    apply Subtype.ext
    exact Prod.ext (hx'.trans hy'.symm) he)
  have hc := Finset.card_le_univ (states.map P.stateKind).toFinset
  rw [List.toFinset_card_of_nodup hk,List.length_map,card_copyKind] at hc
  exact hc

end SSSP.Local
