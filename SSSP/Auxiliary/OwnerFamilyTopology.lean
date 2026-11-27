import SSSP.Auxiliary.OwnerFamilyGrouping

/-! Family identifiers and inverse positions are built from the returned stable
key groups. The inverse table is populated by one write per atom; no search for
a family is hidden in a table lookup. -/
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

/-- Copy a list to retained array storage, charging each appended record. -/
def ownerCopyArray {α : Type} : List α → Array α → Comp (Array α)
  | [], out => Comp.pure out
  | x :: xs, out => Comp.bind (Comp.emit .arrayWrite (out.push x)) fun next =>
      ownerCopyArray xs next

@[simp] theorem ownerCopyArray_val {α : Type} (xs : List α) (out : Array α) :
    (ownerCopyArray xs out).val.toList = out.toList ++ xs := by
  induction xs generalizing out with
  | nil => simp [ownerCopyArray]
  | cons x xs ih => simp [ownerCopyArray, Comp.bind_val', Comp.emit_val, ih, List.append_assoc]

@[simp] theorem ownerCopyArray_cost {α : Type} (xs : List α) (out : Array α) :
    (ownerCopyArray xs out).cost = xs.length := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => simp [ownerCopyArray, Comp.bind_cost', Comp.emit_cost, ih, Nat.add_comm]

/-- One inverse-position write for every member of a family. -/
def writeOwnerFamilyPositions {A : ℕ} (family : ℕ) :
    List (Fin A) → ℕ → (Fin A → Option (ℕ × ℕ)) → Comp (Fin A → Option (ℕ × ℕ))
  | [], _, cache => Comp.pure cache
  | a :: rest, position, cache =>
      Comp.bind (Comp.emit .arrayWrite (Function.update cache a (some (family, position)))) fun next =>
        writeOwnerFamilyPositions family rest (position + 1) next

@[simp] theorem writeOwnerFamilyPositions_cost {A : ℕ} (family : ℕ)
    (xs : List (Fin A)) (position : ℕ) (cache : Fin A → Option (ℕ × ℕ)) :
    (writeOwnerFamilyPositions family xs position cache).cost = xs.length := by
  induction xs generalizing position cache with
  | nil => rfl
  | cons a rest ih => simp [writeOwnerFamilyPositions, Comp.bind_cost', Comp.emit_cost, ih, Nat.add_comm]

theorem writeOwnerFamilyPositions_untouched {A : ℕ} (family : ℕ)
    (xs : List (Fin A)) (position : ℕ) (cache : Fin A → Option (ℕ × ℕ))
    (a : Fin A) (ha : a ∉ xs) :
    (writeOwnerFamilyPositions family xs position cache).val a = cache a := by
  induction xs generalizing position cache with
  | nil => rfl
  | cons x rest ih =>
      simp only [writeOwnerFamilyPositions, Comp.bind_val', Comp.emit_val]
      rw [ih _ _ (fun h => ha (List.mem_cons_of_mem _ h)),
        Function.update_of_ne (fun h => ha (List.mem_cons.mpr (Or.inl h)))]

theorem writeOwnerFamilyPositions_present {A : ℕ} (family : ℕ)
    (xs : List (Fin A)) (position : ℕ) (cache : Fin A → Option (ℕ × ℕ))
    (a : Fin A) (ha : a ∈ xs ∨ (cache a).isSome = true) :
    ((writeOwnerFamilyPositions family xs position cache).val a).isSome = true := by
  induction xs generalizing position cache with
  | nil => simpa [writeOwnerFamilyPositions] using ha
  | cons x rest ih =>
      simp only [writeOwnerFamilyPositions, Comp.bind_val', Comp.emit_val]
      apply ih
      by_cases h : a = x
      · right; simp [h]
      · rcases ha with ha | ha
        · left; exact (List.mem_cons.mp ha).resolve_left h
        · right; rwa [Function.update_of_ne h]

/-- Every stored inverse entry points to an actual member of its family. -/
theorem writeOwnerFamilyPositions_valid {A : ℕ} (family : ℕ)
    (xs : List (Fin A)) (position : ℕ) (cache : Fin A → Option (ℕ × ℕ))
    (valid : Fin A → ℕ × ℕ → Prop)
    (hcache : ∀ a p, cache a = some p → valid a p)
    (hxs : ∀ (i : Fin xs.length), valid xs[i.val] (family, position + i.val)) :
    ∀ a p, (writeOwnerFamilyPositions family xs position cache).val a = some p → valid a p := by
  induction xs generalizing position cache with
  | nil => exact hcache
  | cons x rest ih =>
      simp only [writeOwnerFamilyPositions, Comp.bind_val', Comp.emit_val]
      apply ih
      · intro a p hp
        by_cases he : a = x
        · subst a
          rw [Function.update_self] at hp
          cases hp
          simpa using hxs ⟨0, by simp⟩
        · rw [Function.update_of_ne he] at hp
          exact hcache a p hp
      · intro i
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hxs ⟨i.val + 1, by simpa using Nat.succ_lt_succ i.isLt⟩

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert))

abbrev OwnerRawFamily := ℕ × List (OwnerAtomKey data.catalog)

def ownerFamilyMembers (group : OwnerRawFamily data) : List (Fin data.catalog.packed.inverse.size) :=
  group.2.map OwnerAtomKey.atom

/-- Materialize each family's member sequence as an indexed array. -/
def copyOwnerMemberArrays : List (OwnerRawFamily data) →
    Array (Array (Fin data.catalog.packed.inverse.size)) →
    Comp (Array (Array (Fin data.catalog.packed.inverse.size)))
  | [], out => Comp.pure out
  | group :: rest, out =>
      Comp.bind (ownerCopyArray (ownerFamilyMembers data group) #[]) fun members =>
      Comp.bind (Comp.emit .arrayWrite (out.push members)) fun next =>
        copyOwnerMemberArrays rest next

theorem copyOwnerMemberArrays_val (groups : List (OwnerRawFamily data))
    (out : Array (Array (Fin data.catalog.packed.inverse.size))) :
    ((copyOwnerMemberArrays data groups out).val.toList.map Array.toList) =
      out.toList.map Array.toList ++ groups.map (ownerFamilyMembers data) := by
  induction groups generalizing out with
  | nil => simp [copyOwnerMemberArrays]
  | cons group groups ih =>
      simp [copyOwnerMemberArrays, Comp.bind_val', Comp.emit_val, ih,
        List.append_assoc]

theorem copyOwnerMemberArrays_cost (groups : List (OwnerRawFamily data))
    (out : Array (Array (Fin data.catalog.packed.inverse.size))) :
    (copyOwnerMemberArrays data groups out).cost = groups.length +
      (groups.map fun group => group.2.length).sum := by
  induction groups generalizing out with
  | nil => simp [copyOwnerMemberArrays]
  | cons group groups ih =>
      simp only [copyOwnerMemberArrays, Comp.bind_cost', ownerCopyArray_cost,
        Comp.emit_cost, ih, ownerFamilyMembers, List.length_map, List.length_cons,
        List.map_cons, List.sum_cons]
      omega

def ownerPositionValid (groups : List (OwnerRawFamily data))
    (a : Fin data.catalog.packed.inverse.size) (p : ℕ × ℕ) : Prop :=
  ∃ hf : p.1 < groups.length, ∃ hp : p.2 < (ownerFamilyMembers data groups[p.1]).length,
    (ownerFamilyMembers data groups[p.1])[p.2] = a

noncomputable def writeOwnerGroupPositions :
    List (OwnerRawFamily data) → ℕ →
      (Fin data.catalog.packed.inverse.size → Option (ℕ × ℕ)) →
      Comp (Fin data.catalog.packed.inverse.size → Option (ℕ × ℕ))
  | [], _, cache => Comp.pure cache
  | group :: groups, family, cache =>
      Comp.bind (writeOwnerFamilyPositions family (ownerFamilyMembers data group) 0 cache) fun next =>
        writeOwnerGroupPositions groups (family + 1) next

@[simp] theorem writeOwnerGroupPositions_cost (groups : List (OwnerRawFamily data))
    (family : ℕ) (cache : Fin data.catalog.packed.inverse.size → Option (ℕ × ℕ)) :
    (writeOwnerGroupPositions data groups family cache).cost =
      (groups.map fun group => group.2.length).sum := by
  induction groups generalizing family cache with
  | nil => rfl
  | cons group groups ih =>
      simp [writeOwnerGroupPositions, Comp.bind_cost', writeOwnerFamilyPositions_cost,
        ownerFamilyMembers, ih]

theorem writeOwnerGroupPositions_present (groups : List (OwnerRawFamily data))
    (family : ℕ) (cache : Fin data.catalog.packed.inverse.size → Option (ℕ × ℕ))
    (a : Fin data.catalog.packed.inverse.size)
    (ha : (∃ group ∈ groups, a ∈ ownerFamilyMembers data group) ∨ (cache a).isSome = true) :
    ((writeOwnerGroupPositions data groups family cache).val a).isSome = true := by
  induction groups generalizing family cache with
  | nil => simpa [writeOwnerGroupPositions] using ha
  | cons group groups ih =>
      simp only [writeOwnerGroupPositions, Comp.bind_val']
      apply ih
      rcases ha with ⟨row, hr, ha⟩ | ha
      · rcases List.mem_cons.mp hr with rfl | hr
        · right; exact writeOwnerFamilyPositions_present _ _ _ _ a (Or.inl ha)
        · exact Or.inl ⟨row, hr, ha⟩
      · right; exact writeOwnerFamilyPositions_present _ _ _ _ a (Or.inr ha)

theorem writeOwnerGroupPositions_valid (all : List (OwnerRawFamily data))
    (groups : List (OwnerRawFamily data)) (family : ℕ)
    (cache : Fin data.catalog.packed.inverse.size → Option (ℕ × ℕ))
    (hcache : ∀ a p, cache a = some p → ownerPositionValid data all a p)
    (hrows : ∀ i : Fin groups.length, ∃ hf : family + i.val < all.length,
      all[family + i.val] = groups[i.val]) :
    ∀ a p, (writeOwnerGroupPositions data groups family cache).val a = some p →
      ownerPositionValid data all a p := by
  induction groups generalizing family cache with
  | nil => exact hcache
  | cons group groups ih =>
      simp only [writeOwnerGroupPositions, Comp.bind_val']
      apply ih
      · apply writeOwnerFamilyPositions_valid _ _ _ _ _ hcache
        intro i
        obtain ⟨hf, he⟩ := hrows ⟨0, by simp⟩
        simp only [Nat.add_zero, List.getElem_cons_zero] at hf he
        refine ⟨hf, ?_, ?_⟩
        · simpa [he] using i.isLt
        · simp [he]
      · intro i
        obtain ⟨hf, he⟩ := hrows ⟨i.val + 1, by simpa using Nat.succ_lt_succ i.isLt⟩
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf,
          by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he⟩

/-- Returned stable family groups, with an actual inverse array populated by
one write per atom. Correctness relates these arrays to the paper's families. -/
structure OwnerFamilyTopology (hmst : T.IsMST) where
  groups : Array (OwnerRawFamily data)
  groups_eq : groups.toList = (buildOwnerFamilyGroups data hmst).val
  memberArrays : Array (Array (Fin data.catalog.packed.inverse.size))
  memberArrays_eq : memberArrays.toList.map Array.toList = groups.toList.map (ownerFamilyMembers data)
  inverse : Fin data.catalog.packed.inverse.size → Option (ℕ × ℕ)
  inverse_present : ∀ a, (inverse a).isSome = true
  inverse_valid : ∀ a p, inverse a = some p → ownerPositionValid data groups.toList a p

theorem ownerFamilyGroups_member_total (hmst : T.IsMST) :
    (((buildOwnerFamilyGroups data hmst).val.map fun group => group.2.length).sum) ≤
      (auxGraph D cert).n := by
  have he := congrArg List.length (groupPairKeys_flatten (ownerKeyRoot data)
    (ownerKeyWidth data) (buildOwnerAtomKeys data hmst).val)
  have hs := (pairCountingSort_perm (ownerKeyRoot data) (ownerKeyWidth data)
    (buildOwnerAtomKeys data hmst).val).length_eq
  have hn : ((buildOwnerAtomKeys data hmst).val.map OwnerAtomKey.vertex).Nodup := by
    rw [buildOwnerAtomKeys_vertices, data.atomPreorder.property]
    exact (auxPreorder_nodup D cert).filter _
  have hl : (buildOwnerAtomKeys data hmst).val.length ≤ (auxGraph D cert).n := by
    simpa only [List.length_map, Fintype.card_fin] using hn.length_le_card
  change ((groupPairKeys (ownerKeyRoot data) (ownerKeyWidth data)
    (buildOwnerAtomKeys data hmst).val).val.map fun group => group.2.length).sum ≤ _
  rw [hs] at he
  simpa only [List.length_flatMap, List.map_map, Function.comp_def] using he.le.trans hl

theorem ownerFamilyGroups_count_le_members (hmst : T.IsMST) :
    (buildOwnerFamilyGroups data hmst).val.length ≤
      ((buildOwnerFamilyGroups data hmst).val.map fun group => group.2.length).sum := by
  have aux : ∀ (groups : List (OwnerRawFamily data)),
      (∀ group ∈ groups, group.2 ≠ []) →
      groups.length ≤ (groups.map fun group => group.2.length).sum := by
    intro groups
    induction groups with
    | nil => intro _; simp
    | cons group groups ih =>
      intro hn
      have hpos : 0 < group.2.length := List.length_pos_iff.mpr (hn group List.mem_cons_self)
      have ht := ih (fun row hr => hn row (List.mem_cons_of_mem _ hr))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact aux _ (buildOwnerFamilyGroups_nonempty data hmst)

/-- Build stable family arrays and every inverse position from the returned
atom keys, including the initialization and all table writes. -/
noncomputable def buildOwnerFamilyTopology (hmst : T.IsMST) :
    Comp (OwnerFamilyTopology data hmst) :=
  let raw := buildOwnerFamilyGroups data hmst
  let copied := ownerCopyArray raw.val #[]
  have hcopied : copied.val.toList = raw.val := by simp [copied]
  let initialized := Comp.emitN .arrayWrite data.catalog.packed.inverse.size
    (fun _ : Fin data.catalog.packed.inverse.size => (none : Option (ℕ × ℕ)))
  let positions := writeOwnerGroupPositions data copied.val.toList 0 initialized.val
  let members := copyOwnerMemberArrays data copied.val.toList #[]
  have hmembers : members.val.toList.map Array.toList = copied.val.toList.map (ownerFamilyMembers data) := by
    simpa using copyOwnerMemberArrays_val data copied.val.toList #[]
  have hpresent : ∀ a, (positions.val a).isSome = true := by
    intro a
    apply writeOwnerGroupPositions_present
    left
    obtain ⟨group, hg, key, hk, he⟩ := buildOwnerFamilyGroups_atom_coverage data hmst
      (data.catalog.rep a) (data.catalog.rep_mem a)
    refine ⟨group, hcopied ▸ hg, List.mem_map.mpr ⟨key, hk, ?_⟩⟩
    exact data.catalog.rep_injective (key.atom_eq.trans he)
  have hvalid : ∀ a p, positions.val a = some p →
      ownerPositionValid data copied.val.toList a p := by
    apply writeOwnerGroupPositions_valid
    · intro a p hp
      cases hp
    · intro i
      exact ⟨by simpa using i.isLt, by simp⟩
  { val := ⟨copied.val, hcopied, members.val, hmembers, positions.val, hpresent, hvalid⟩
    trace := raw.trace ++ copied.trace ++ initialized.trace ++ positions.trace ++ members.trace }

theorem buildOwnerFamilyTopology_cost (hmst : T.IsMST) :
    (buildOwnerFamilyTopology data hmst).cost ≤ 305 * ((auxGraph D cert).n + 1) := by
  have hr := buildOwnerFamilyGroups_cost data hmst
  have hm := ownerFamilyGroups_member_total data hmst
  have hc := (ownerFamilyGroups_count_le_members data hmst).trans hm
  have ha := data.catalog.size_le
  unfold buildOwnerFamilyTopology
  simp only [Comp.cost, List.length_append]
  change (buildOwnerFamilyGroups data hmst).cost +
    (ownerCopyArray (buildOwnerFamilyGroups data hmst).val #[]).cost +
    (Comp.emitN .arrayWrite data.catalog.packed.inverse.size
      (fun _ : Fin data.catalog.packed.inverse.size => (none : Option (ℕ × ℕ)))).cost +
    (writeOwnerGroupPositions data
      (ownerCopyArray (buildOwnerFamilyGroups data hmst).val #[]).val.toList 0
      (fun _ => none)).cost +
    (copyOwnerMemberArrays data
      (ownerCopyArray (buildOwnerFamilyGroups data hmst).val #[]).val.toList #[]).cost ≤ _
  simp only [ownerCopyArray_cost, ownerCopyArray_val, Array.toList_empty,
    List.nil_append, Comp.emitN_cost]
  have hp : (writeOwnerGroupPositions data (buildOwnerFamilyGroups data hmst).val 0
      (fun _ => none)).cost ≤ (auxGraph D cert).n := by
    rw [writeOwnerGroupPositions_cost]
    exact hm
  have hmc : (copyOwnerMemberArrays data (buildOwnerFamilyGroups data hmst).val #[]).cost ≤
      2 * (auxGraph D cert).n := by
    rw [copyOwnerMemberArrays_cost]
    exact (Nat.add_le_add hc hm).trans (by omega)
  omega

namespace OwnerFamilyTopology
variable {data} {hmst : T.IsMST} (topology : OwnerFamilyTopology data hmst)

theorem memberArrays_size : topology.memberArrays.size = topology.groups.size := by
  simpa only [List.length_map, Array.length_toList] using congrArg List.length topology.memberArrays_eq

def members (f : Fin topology.groups.size) : Array (Fin data.catalog.packed.inverse.size) :=
  topology.memberArrays[f.val]'(by rw [topology.memberArrays_size]; exact f.isLt)

theorem members_toList (f : Fin topology.groups.size) :
    (topology.members f).toList = ownerFamilyMembers data topology.groups[f] := by
  have hf : f.val < topology.memberArrays.size := by rw [topology.memberArrays_size]; exact f.isLt
  have h := congrArg (fun rows => rows[f.val]?) topology.memberArrays_eq
  simpa [List.getElem?_eq_getElem, f.isLt, hf, members] using h

def positionPair (a : Fin data.catalog.packed.inverse.size) : ℕ × ℕ :=
  (topology.inverse a).get (topology.inverse_present a)

theorem positionPair_valid (a : Fin data.catalog.packed.inverse.size) :
    ownerPositionValid data topology.groups.toList a (topology.positionPair a) := by
  apply topology.inverse_valid a
  exact (Option.some_get (topology.inverse_present a)).symm

def familyOf (a : Fin data.catalog.packed.inverse.size) : Fin topology.groups.size :=
  ⟨(topology.positionPair a).1, by
    simpa using (topology.positionPair_valid a).choose⟩

def familySize (f : Fin topology.groups.size) : ℕ :=
  (ownerFamilyMembers data topology.groups[f]).length

def familyPosition (a : Fin data.catalog.packed.inverse.size) :
    Fin (topology.familySize (topology.familyOf a)) :=
  ⟨(topology.positionPair a).2, by
    simpa [familySize, familyOf] using (topology.positionPair_valid a).choose_spec.choose⟩

theorem members_size (f : Fin topology.groups.size) :
    (topology.members f).size = topology.familySize f := by
  change (topology.members f).size = (ownerFamilyMembers data topology.groups[f]).length
  simpa only [Array.length_toList] using congrArg List.length (topology.members_toList f)

def familyOrder (f : Fin topology.groups.size) (i : Fin (topology.familySize f)) :
    Fin data.catalog.packed.inverse.size :=
  (topology.members f)[i.val]'(by
    rw [topology.members_size]
    exact i.isLt)

theorem familyPosition_spec (a : Fin data.catalog.packed.inverse.size) :
    topology.familyOrder (topology.familyOf a) (topology.familyPosition a) = a := by
  have h := (topology.positionPair_valid a).choose_spec.choose_spec
  have hi := (topology.familyPosition a).isLt
  have hi' : (topology.familyPosition a).val < (topology.members (topology.familyOf a)).toList.length := by
    simpa only [Array.length_toList, topology.members_size] using hi
  have he := congrArg (fun xs => xs[(topology.familyPosition a).val]?)
    (topology.members_toList (topology.familyOf a))
  have hi'' : (topology.familyPosition a).val <
      (ownerFamilyMembers data topology.groups[topology.familyOf a]).length := hi
  simp only [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi''] at he
  unfold familyOrder
  exact (Option.some.inj he).trans h

theorem group_mem (f : Fin topology.groups.size) :
    topology.groups[f] ∈ (buildOwnerFamilyGroups data hmst).val := by
  rw [← topology.groups_eq]
  exact List.getElem_mem (by simpa only [Array.length_toList] using f.isLt)

theorem group_nonempty (f : Fin topology.groups.size) : topology.groups[f].2 ≠ [] :=
  buildOwnerFamilyGroups_nonempty data hmst _ (topology.group_mem f)

def firstKey (f : Fin topology.groups.size) : OwnerAtomKey data.catalog :=
  topology.groups[f].2.head (topology.group_nonempty f)

theorem firstKey_mem (f : Fin topology.groups.size) : topology.firstKey f ∈ topology.groups[f].2 :=
  List.head_mem _

def familyID (f : Fin topology.groups.size) : Fin (auxGraph D cert).n × ℕ :=
  ((topology.firstKey f).tree, (topology.firstKey f).q)

theorem familyID_mem (f : Fin topology.groups.size) :
    topology.familyID f ∈ occupiedFamilies D cert :=
  buildOwnerFamilyGroups_occupied data hmst _ (topology.group_mem f)
    (topology.firstKey f) (topology.firstKey_mem f)

theorem familySize_pos (f : Fin topology.groups.size) : 1 ≤ topology.familySize f := by
  unfold familySize ownerFamilyMembers
  rw [List.length_map]
  have := List.length_pos_iff.mpr (topology.group_nonempty f)
  omega

theorem familyOrder_reps (f : Fin topology.groups.size) :
    (List.finRange (topology.familySize f)).map (fun i => data.catalog.rep (topology.familyOrder f i)) =
      familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2 := by
  have hkeys := buildOwnerFamilyGroups_vertices data hmst _ (topology.group_mem f)
    (topology.firstKey f) (topology.firstKey_mem f)
  have hmap : (ownerFamilyMembers data topology.groups[f]).map data.catalog.rep =
      topology.groups[f].2.map OwnerAtomKey.vertex := by
    simp only [ownerFamilyMembers, List.map_map]
    apply List.map_congr_left
    intro key hk
    exact key.atom_eq
  unfold familyID
  rw [← hkeys, ← hmap, ← topology.members_toList]
  have he : (topology.members f).size = topology.familySize f := by
    rw [← Array.length_toList, topology.members_toList]
    rfl
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, Array.length_toList]
    exact he.symm
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_finRange, Array.getElem_toList]
    rfl

theorem familyOrder_inj (f : Fin topology.groups.size) : Function.Injective (topology.familyOrder f) := by
  have hn : ((List.finRange (topology.familySize f)).map
      (fun i => data.catalog.rep (topology.familyOrder f i))).Nodup := by
    rw [topology.familyOrder_reps]
    exact familyOrderedAtoms_nodup D cert _ _
  intro i j hij
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mp hn i
    (List.mem_finRange i) j (List.mem_finRange j) (congrArg data.catalog.rep hij)

theorem familyID_inj : Function.Injective topology.familyID := by
  intro f g he
  have hrows := buildOwnerFamilyGroups_same_family_unique data hmst
    _ _ (topology.group_mem f) (topology.group_mem g)
    (topology.firstKey f) (topology.firstKey g) (topology.firstKey_mem f) (topology.firstKey_mem g)
    (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hn : topology.groups.toList.Nodup := by
    rw [topology.groups_eq]
    exact (groupPairKeys_keys (ownerKeyRoot data) (ownerKeyWidth data)
      (buildOwnerAtomKeys data hmst).val).of_map
  apply Fin.ext
  exact hn.getElem_inj_iff.mp hrows

theorem familyOf_order (f : Fin topology.groups.size) (i : Fin (topology.familySize f)) :
    topology.familyOf (topology.familyOrder f i) = f := by
  let a := topology.familyOrder f i
  let g := topology.familyOf a
  have hrep_f : data.catalog.rep a ∈ familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2 := by
    rw [← topology.familyOrder_reps]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hrep_g : data.catalog.rep a ∈ familyOrderedAtoms D cert (topology.familyID g).1 (topology.familyID g).2 := by
    rw [← topology.familyOrder_reps]
    exact List.mem_map.mpr ⟨topology.familyPosition a, List.mem_finRange _,
      congrArg data.catalog.rep (topology.familyPosition_spec a)⟩
  have hf := (Finset.mem_filter.mp ((mem_familyOrderedAtoms_iff D cert _ _ _).mp hrep_f)).2
  have hg := (Finset.mem_filter.mp ((mem_familyOrderedAtoms_iff D cert _ _ _).mp hrep_g)).2
  apply topology.familyID_inj
  exact Prod.ext (hg.1.symm.trans hf.1) (hg.2.symm.trans hf.2)

end OwnerFamilyTopology

end SSSP.Auxiliary
