import SSSP.Local.RuntimeTreeBlockPositions
import SSSP.Local.RuntimeBlockPartition

set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams

theorem buildRuntimeMemberArrays_total_size {n b : ℕ} (block : Fin n → Fin b) :
    ((List.finRange b).map (fun B => ((buildRuntimeMemberArrays block).val B).size)).sum=n := by
  rw [← List.ofFn_eq_map,List.sum_ofFn]
  have he := bucket_sum_length block id (List.finRange n)
  have hs : ∀B,((buildRuntimeMemberArrays block).val B).size =
      (((List.finRange n).filter (fun v => decide (block v=B))).map id).length := by
    intro B
    have h := congrArg List.length (buildRuntimeMemberArrays_val block B)
    simpa only [Array.length_toList,List.length_map] using h
  simp only [hs]
  simpa only [List.length_finRange] using he

structure RuntimeMemberData {n b : ℕ} (block : Fin n → Fin b) where
  members : Fin b → Array (Fin n)
  member_iff : ∀B v,v∈(members B).toList ↔ block v=B
  nodup : ∀B,(members B).toList.Nodup
  index : RuntimeMemberIndex block members
  total_size : ((List.finRange b).map (fun B => (members B).size)).sum=n

def buildRuntimeMemberData {n b : ℕ} (block : Fin n → Fin b) : Comp (RuntimeMemberData block) :=
  let members := buildRuntimeMemberArrays block
  let inverse := buildRuntimeMemberIndex block members.val (buildRuntimeMemberArrays_mem block)
  { val :=
      { members := members.val
        member_iff := buildRuntimeMemberArrays_mem block
        nodup := by
          intro B
          rw [buildRuntimeMemberArrays_val]
          exact (List.nodup_finRange _).filter _
        index := inverse.val
        total_size := buildRuntimeMemberArrays_total_size block }
    trace := members.trace++inverse.trace }

theorem buildRuntimeMemberData_cost {n b : ℕ} (block : Fin n → Fin b) :
    (buildRuntimeMemberData block).cost=7*n+5*b := by
  unfold buildRuntimeMemberData
  simp only [Comp.cost,List.length_append]
  change (buildRuntimeMemberArrays block).cost + (buildRuntimeMemberIndex block _ _).cost = _
  rw [buildRuntimeMemberArrays_cost,buildRuntimeMemberIndex_cost,buildRuntimeMemberArrays_total_size]
  omega

variable {G : PosGraph} (P : RadialParams G) {n : ℕ}
  (index : StateVertex P ≃ Fin n) (partition : RuntimeBlockPartition P index)
  (data : RuntimeMemberData partition.stateBlock)

theorem runtimeBlockMember_size_pos (B : Fin partition.size) : 0<(data.members B).size := by
  have hm : index (partition.representative B)∈(data.members B).toList :=
    (data.member_iff B _).mpr (partition.representative_eq B)
  have hn := List.length_pos_of_mem hm
  simpa only [Array.length_toList] using hn

def runtimeBlockMemberEmbed (B : Fin partition.size) (i : Fin (data.members B).size) : Fin n :=
  (data.members B)[i.val]

theorem runtimeBlockMemberEmbed_injective (B : Fin partition.size) :
    Function.Injective (runtimeBlockMemberEmbed P index partition data B) := by
  intro i j he
  apply Fin.ext
  apply (data.nodup B).getElem_inj_iff.mp
  change runtimeBlockMemberEmbed P index partition data B i = runtimeBlockMemberEmbed P index partition data B j
  exact he

theorem runtimeBlockMemberEmbed_range (B : Fin partition.size) (v : Fin n) :
    partition.stateBlock v=B ↔ ∃i,runtimeBlockMemberEmbed P index partition data B i=v := by
  constructor
  · intro hv
    obtain ⟨hp,he⟩ := data.index.valid v
    refine ⟨⟨data.index.position v,by simpa only [hv] using hp⟩,?_⟩
    simpa only [runtimeBlockMemberEmbed,hv] using he
  · rintro ⟨i,rfl⟩
    exact (data.member_iff B _).mp (by
      change (data.members B)[i.val]∈(data.members B).toList
      exact List.getElem_mem (by simpa only [Array.length_toList] using i.isLt))

end SSSP.Local
