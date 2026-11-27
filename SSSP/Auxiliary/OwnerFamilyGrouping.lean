import SSSP.Auxiliary.OwnerAtomKeys
import SSSP.Primitives.PairKeyGrouping

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert))

def ownerKeyRoot (key : OwnerAtomKey data.catalog) : Fin (auxGraph D cert).n := key.tree
def ownerKeyWidth (key : OwnerAtomKey data.catalog) : Fin (21*(auxGraph D cert).n+1) :=
  ⟨key.q,key.q_lt⟩

noncomputable def buildOwnerFamilyGroups (hmst : T.IsMST) :
    Comp (List (ℕ × List (OwnerAtomKey data.catalog))) :=
  Comp.bind (buildOwnerAtomKeys data hmst) fun keys =>
    groupPairKeys (ownerKeyRoot data) (ownerKeyWidth data) keys

theorem buildOwnerFamilyGroups_nonempty (hmst : T.IsMST)
    (group : ℕ × List (OwnerAtomKey data.catalog))
    (hg : group ∈ (buildOwnerFamilyGroups data hmst).val) : group.2 ≠ [] :=
  groupPairKeys_nonempty _ _ _ group hg

theorem buildOwnerFamilyGroups_vertices (hmst : T.IsMST)
    (group : ℕ × List (OwnerAtomKey data.catalog))
    (hg : group ∈ (buildOwnerFamilyGroups data hmst).val)
    (representative : OwnerAtomKey data.catalog) (hr : representative ∈ group.2) :
    group.2.map OwnerAtomKey.vertex = familyOrderedAtoms D cert representative.tree representative.q := by
  let keys := (buildOwnerAtomKeys data hmst).val
  have hcode := groupPairKeys_code_of_mem (ownerKeyRoot data) (ownerKeyWidth data)
    keys group hg representative hr
  have hm := groupPairKeys_members (ownerKeyRoot data) (ownerKeyWidth data)
    keys group hg representative hcode
  rw [hm]
  have hmap : ((keys.filter fun a => decide (ownerKeyRoot data a = ownerKeyRoot data representative)).filter
      (fun a => decide (ownerKeyWidth data a = ownerKeyWidth data representative))).map OwnerAtomKey.vertex =
      (keys.map OwnerAtomKey.vertex).filter (fun v => decide
        (treePieceRoot D cert v = representative.tree ∧ qIdx D cert v = representative.q)) := by
    rw [List.filter_filter,List.filter_map]
    congr 1
    apply List.filter_congr
    intro key hk
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,ownerKeyRoot,ownerKeyWidth,Fin.mk.injEq,
      key.tree_eq,key.q_eq,Function.comp_def,and_comm]
  rw [hmap]
  change ((buildOwnerAtomKeys data hmst).val.map OwnerAtomKey.vertex).filter _ = _
  rw [buildOwnerAtomKeys_vertices,data.atomPreorder.property]
  unfold familyOrderedAtoms
  rw [List.filter_filter]
  apply List.filter_congr
  intro v hv
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,familyAtoms,Finset.mem_filter,and_assoc,and_left_comm,and_comm]

theorem buildOwnerFamilyGroups_occupied (hmst : T.IsMST)
    (group : ℕ × List (OwnerAtomKey data.catalog))
    (hg : group ∈ (buildOwnerFamilyGroups data hmst).val)
    (representative : OwnerAtomKey data.catalog) (hr : representative ∈ group.2) :
    (representative.tree,representative.q) ∈ occupiedFamilies D cert := by
  have hm : representative.vertex ∈ familyOrderedAtoms D cert representative.tree representative.q := by
    rw [← buildOwnerFamilyGroups_vertices data hmst group hg representative hr]
    exact List.mem_map.mpr ⟨representative,hr,rfl⟩
  have ha := (mem_familyOrderedAtoms_iff D cert representative.tree representative.q representative.vertex).mp hm
  apply Finset.mem_image.mpr
  refine ⟨representative.vertex,(Finset.mem_filter.mp ha).1,?_⟩
  simp only [familyKey,← representative.tree_eq,← representative.q_eq]

theorem buildOwnerFamilyGroups_cost (hmst : T.IsMST) :
    (buildOwnerFamilyGroups data hmst).cost ≤ 300*((auxGraph D cert).n+1) := by
  let keys := buildOwnerAtomKeys data hmst
  have hk := buildOwnerAtomKeys_cost data hmst
  have hnd : (keys.val.map OwnerAtomKey.vertex).Nodup := by
    rw [show keys.val.map OwnerAtomKey.vertex = data.atomPreorder.val from buildOwnerAtomKeys_vertices data hmst,
      data.atomPreorder.property]
    exact (auxPreorder_nodup D cert).filter _
  have hl : keys.val.length ≤ (auxGraph D cert).n := by
    simpa only [List.length_map,Fintype.card_fin] using hnd.length_le_card
  have hg := groupPairKeys_cost (ownerKeyRoot data) (ownerKeyWidth data) keys.val
  have hlog : Nat.clog 2 (21*(auxGraph D cert).n+1) ≤ (auxGraph D cert).n+5 := by
    apply Nat.clog_le_of_le_pow
    have hp : (auxGraph D cert).n+1 ≤ 2^(auxGraph D cert).n := Nat.lt_two_pow_self
    calc
      21*(auxGraph D cert).n+1 ≤ 32*((auxGraph D cert).n+1) := by omega
      _ ≤ 32*2^(auxGraph D cert).n := Nat.mul_le_mul_left 32 hp
      _ = 2^((auxGraph D cert).n+5) := by rw [pow_add];norm_num;omega
  simp only [buildOwnerFamilyGroups,Comp.bind_cost']
  change keys.cost+(groupPairKeys (ownerKeyRoot data) (ownerKeyWidth data) keys.val).cost ≤ _
  change keys.cost ≤ 17*(auxGraph D cert).n at hk
  omega

theorem buildOwnerFamilyGroups_code_injective (hmst : T.IsMST)
    (left right : ℕ × List (OwnerAtomKey data.catalog))
    (hl : left ∈ (buildOwnerFamilyGroups data hmst).val)
    (hr : right ∈ (buildOwnerFamilyGroups data hmst).val) (he : left.1 = right.1) : left = right := by
  have hn := groupPairKeys_keys (ownerKeyRoot data) (ownerKeyWidth data)
    (buildOwnerAtomKeys data hmst).val
  have hleft := filter_groups_key (buildOwnerFamilyGroups data hmst).val hn left hl
  have hright := filter_groups_key (buildOwnerFamilyGroups data hmst).val hn right hr
  rw [he] at hleft
  have h : [left] = [right] := hleft.symm.trans hright
  exact (List.cons.inj h).1

theorem buildOwnerFamilyGroups_atom_coverage (hmst : T.IsMST)
    (vertex : Fin (auxGraph D cert).n) (hv : vertex ∈ atomReps D cert) :
    ∃ group ∈ (buildOwnerFamilyGroups data hmst).val,
      ∃ key ∈ group.2, key.vertex = vertex := by
  let keys := (buildOwnerAtomKeys data hmst).val
  have hm : vertex ∈ keys.map OwnerAtomKey.vertex := by
    rw [show keys.map OwnerAtomKey.vertex = data.atomPreorder.val from buildOwnerAtomKeys_vertices data hmst,
      data.atomPreorder.property]
    exact List.mem_filter.mpr ⟨mem_auxPreorder D cert vertex,decide_eq_true hv⟩
  obtain ⟨key,hkey,hvertex⟩ := List.mem_map.mp hm
  have hsorted : key ∈ (pairCountingSort (ownerKeyRoot data) (ownerKeyWidth data) keys).val :=
    (pairCountingSort_perm _ _ keys).mem_iff.mpr hkey
  have hflat : key ∈ (buildOwnerFamilyGroups data hmst).val.flatMap Prod.snd := by
    change key ∈ (groupPairKeys (ownerKeyRoot data) (ownerKeyWidth data) keys).val.flatMap Prod.snd
    rw [groupPairKeys_flatten]
    exact hsorted
  obtain ⟨group,hgroup,hmember⟩ := List.mem_flatMap.mp hflat
  exact ⟨group,hgroup,key,hmember,hvertex⟩

theorem buildOwnerFamilyGroups_same_family_unique (hmst : T.IsMST)
    (left right : ℕ × List (OwnerAtomKey data.catalog))
    (hl : left ∈ (buildOwnerFamilyGroups data hmst).val)
    (hr : right ∈ (buildOwnerFamilyGroups data hmst).val)
    (leftRep rightRep : OwnerAtomKey data.catalog)
    (hlr : leftRep ∈ left.2) (hrr : rightRep ∈ right.2)
    (ht : leftRep.tree = rightRep.tree) (hq : leftRep.q = rightRep.q) : left = right := by
  apply buildOwnerFamilyGroups_code_injective data hmst left right hl hr
  have hc1 := groupPairKeys_code_of_mem (ownerKeyRoot data) (ownerKeyWidth data)
    (buildOwnerAtomKeys data hmst).val left hl leftRep hlr
  have hc2 := groupPairKeys_code_of_mem (ownerKeyRoot data) (ownerKeyWidth data)
    (buildOwnerAtomKeys data hmst).val right hr rightRep hrr
  rw [hc1,hc2]
  simp only [pairKeyCode,ownerKeyRoot,ownerKeyWidth,ht,hq]

end SSSP.Auxiliary
