import SSSP.Auxiliary.OwnerFamilyTopology

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert))

/-- Compute the family horizon from the retained upper-bound registers and
computed atom diameters, using additions and comparisons only. -/
noncomputable def readOwnerFamilyHorizon
    (diameter : Fin data.catalog.packed.inverse.size → ℝ) :
    List (OwnerAtomKey data.catalog) → Comp ℝ
  | [] => Comp.emit .realZero 0
  | key :: rest =>
      Comp.bind (readOwnerFamilyHorizon diameter rest) fun tail =>
      Comp.bind (Comp.emit .arrayRead key.upper) fun upper =>
      Comp.bind (Comp.emit .arrayRead (diameter key.atom)) fun size =>
      Comp.bind (Comp.realAdd upper size) fun bound =>
        Comp.realMax bound tail

theorem readOwnerFamilyHorizon_cost
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (keys : List (OwnerAtomKey data.catalog)) :
    (readOwnerFamilyHorizon data diameter keys).cost = 6 * keys.length + 1 := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
      simp only [readOwnerFamilyHorizon, Comp.bind_cost', Comp.emit_cost,
        Comp.realAdd_cost, Comp.realMax_cost, ih, List.length_cons]
      omega

theorem readOwnerFamilyHorizon_spec
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (keys : List (OwnerAtomKey data.catalog)) :
    0 ≤ (readOwnerFamilyHorizon data diameter keys).val ∧
      (∀ key ∈ keys, key.upper + diameter key.atom ≤ (readOwnerFamilyHorizon data diameter keys).val) ∧
      (∀ bound, 0 ≤ bound → (∀ key ∈ keys, key.upper + diameter key.atom ≤ bound) →
        (readOwnerFamilyHorizon data diameter keys).val ≤ bound) := by
  induction keys with
  | nil => exact ⟨le_rfl, by simp, fun _ h _ => h⟩
  | cons key rest ih =>
      simp only [readOwnerFamilyHorizon, Comp.bind_val', Comp.emit_val,
        Comp.realAdd_val, Comp.realMax_val]
      refine ⟨ih.1.trans (le_max_right _ _), ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact le_max_left _ _
        · exact (ih.2.1 k hk).trans (le_max_right _ _)
      · intro bound hb hall
        exact max_le (hall key List.mem_cons_self)
          (ih.2.2 bound hb (fun k hk => hall k (List.mem_cons_of_mem _ hk)))

variable {hmst : T.IsMST} (topology : OwnerFamilyTopology data hmst)

/-- The returned first key's width is exactly the common family width. -/
theorem ownerFamilyWidth_eq (f : Fin topology.groups.size) :
    (topology.firstKey f).width = familyQ D cert (topology.familyID f).1 (topology.familyID f).2 := by
  rw [(topology.firstKey f).width_eq]
  apply family_atom_qVal_eq D cert
  apply (mem_familyOrderedAtoms_iff D cert _ _ _).mp
  unfold OwnerFamilyTopology.familyID
  rw [← buildOwnerFamilyGroups_vertices data hmst _ (topology.group_mem f)
    (topology.firstKey f) (topology.firstKey_mem f)]
  exact List.mem_map.mpr ⟨topology.firstKey f, topology.firstKey_mem f, rfl⟩

theorem readOwnerFamilyHorizon_eq
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hd : ∀ a, diameter a = atomTreeWeight D cert (data.catalog.rep a))
    (f : Fin topology.groups.size) :
    (readOwnerFamilyHorizon data diameter topology.groups[f].2).val =
      familyHorizon D cert (topology.familyID f).1 (topology.familyID f).2 := by
  let family := familyAtoms D cert (topology.familyID f).1 (topology.familyID f).2
  have hkeys : topology.groups[f].2.map OwnerAtomKey.vertex =
      familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2 :=
    buildOwnerFamilyGroups_vertices data hmst _ (topology.group_mem f)
      (topology.firstKey f) (topology.firstKey_mem f)
  have hmembers : ∀ v, v ∈ family ↔ ∃ key ∈ topology.groups[f].2, key.vertex = v := by
    intro v
    rw [← mem_familyOrderedAtoms_iff, ← hkeys]
    exact List.mem_map
  have hne : family.Nonempty := by
    refine ⟨(topology.firstKey f).vertex, (hmembers _).mpr ?_⟩
    exact ⟨topology.firstKey f, topology.firstKey_mem f, rfl⟩
  have hbound : ∀ key : OwnerAtomKey data.catalog,
      key.upper + diameter key.atom = auxR D cert key.vertex + atomTreeWeight D cert key.vertex := by
    intro key
    rw [key.upper_eq, hd, key.atom_eq]
  have hs := readOwnerFamilyHorizon_spec data diameter topology.groups[f].2
  unfold familyHorizon
  rw [dif_pos hne]
  apply le_antisymm
  · apply hs.2.2
    · obtain ⟨v,hv⟩ := hne
      have hn := add_nonneg (auxR_nonneg D cert v) (atomTreeWeight_nonneg D cert v)
      exact hn.trans (Finset.le_sup' (fun r => auxR D cert r + atomTreeWeight D cert r) hv)
    · intro key hk
      rw [hbound]
      exact Finset.le_sup' (fun r => auxR D cert r + atomTreeWeight D cert r) ((hmembers _).mpr ⟨key,hk,rfl⟩)
  · apply Finset.sup'_le
    intro v hv
    obtain ⟨key,hk,rfl⟩ := (hmembers v).mp hv
    rw [← hbound]
    exact hs.2.1 key hk

structure OwnerFamilyHeader (f : Fin topology.groups.size) where
  id : Fin (auxGraph D cert).n × ℕ
  id_eq : id = topology.familyID f
  width : ℝ
  width_eq : width = familyQ D cert id.1 id.2
  horizon : ℝ
  horizon_eq : horizon = familyHorizon D cert id.1 id.2

/-- Read the stable group's retained key and calculate its inclusive horizon.
The returned header contains the actual numeric width and horizon registers. -/
noncomputable def buildOwnerFamilyHeader
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hd : ∀ a, diameter a = atomTreeWeight D cert (data.catalog.rep a))
    (f : Fin topology.groups.size) : Comp (OwnerFamilyHeader data topology f) :=
  Comp.bind (Comp.emit .arrayRead
    (⟨topology.groups[f].2, rfl⟩ : {keys : List (OwnerAtomKey data.catalog) // keys = topology.groups[f].2})) fun keys =>
  let first := keys.val.head (by rw [keys.property]; exact topology.group_nonempty f)
  have hfirst : first = topology.firstKey f := by simp only [first, keys.property]; rfl
  Comp.bind (Comp.emitN .arrayRead 3
    (⟨((first.tree, first.q), first.width), by rw [hfirst]; rfl⟩ :
      {fields : (Fin (auxGraph D cert).n × ℕ) × ℝ //
        fields = (topology.familyID f, (topology.firstKey f).width)})) fun fields =>
  let run := readOwnerFamilyHorizon data diameter keys.val
  { val :=
      { id := fields.val.1
        id_eq := congrArg Prod.fst fields.property
        width := fields.val.2
        width_eq := by
          rw [fields.property]
          exact ownerFamilyWidth_eq data topology f
        horizon := run.val
        horizon_eq := by
          rw [fields.property]
          change (readOwnerFamilyHorizon data diameter keys.val).val = _
          rw [keys.property]
          exact readOwnerFamilyHorizon_eq data topology diameter hd f }
    trace := run.trace }

theorem buildOwnerFamilyHeader_cost
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hd : ∀ a, diameter a = atomTreeWeight D cert (data.catalog.rep a))
    (f : Fin topology.groups.size) :
    (buildOwnerFamilyHeader data topology diameter hd f).cost =
      6 * topology.groups[f].2.length + 5 := by
  unfold buildOwnerFamilyHeader
  simp only [Comp.bind_cost', Comp.emit_cost, Comp.emitN_cost, Comp.emit_val, Comp.emitN_val]
  change 1 + (3 + (readOwnerFamilyHorizon data diameter topology.groups[f].2).cost) = _
  rw [readOwnerFamilyHorizon_cost]
  omega

noncomputable def buildOwnerFamilyHeaders
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hd : ∀ a, diameter a = atomTreeWeight D cert (data.catalog.rep a)) :
    List (Fin topology.groups.size) →
      (∀ f, Option (OwnerFamilyHeader data topology f)) →
      Comp (∀ f, Option (OwnerFamilyHeader data topology f))
  | [], out => Comp.pure out
  | f :: fs, out =>
      Comp.bind (buildOwnerFamilyHeader data topology diameter hd f) fun header =>
      Comp.bind (Comp.emit .arrayWrite (Function.update out f (some header))) fun next =>
        buildOwnerFamilyHeaders diameter hd fs next

theorem buildOwnerFamilyHeaders_cost
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hd : ∀ a, diameter a = atomTreeWeight D cert (data.catalog.rep a))
    (fs : List (Fin topology.groups.size)) (out : ∀ f, Option (OwnerFamilyHeader data topology f)) :
    (buildOwnerFamilyHeaders data topology diameter hd fs out).cost =
      6 * (fs.map fun f => topology.groups[f].2.length).sum + 6 * fs.length := by
  induction fs generalizing out with
  | nil => simp [buildOwnerFamilyHeaders]
  | cons f fs ih =>
      simp only [buildOwnerFamilyHeaders, Comp.bind_cost', Comp.emit_cost,
        buildOwnerFamilyHeader_cost, Comp.bind_val', Comp.emit_val, ih,
        List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem buildOwnerFamilyHeaders_present
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hd : ∀ a, diameter a = atomTreeWeight D cert (data.catalog.rep a))
    (fs : List (Fin topology.groups.size)) (out : ∀ f, Option (OwnerFamilyHeader data topology f))
    (f : Fin topology.groups.size) (hf : f ∈ fs ∨ (out f).isSome = true) :
    ((buildOwnerFamilyHeaders data topology diameter hd fs out).val f).isSome = true := by
  induction fs generalizing out with
  | nil => simpa [buildOwnerFamilyHeaders] using hf
  | cons g gs ih =>
      simp only [buildOwnerFamilyHeaders, Comp.bind_val', Comp.emit_val]
      apply ih
      by_cases he : f = g
      · subst f; right; simp
      · rcases hf with hf | hf
        · exact Or.inl ((List.mem_cons.mp hf).resolve_left he)
        · right; rwa [Function.update_of_ne he]

structure OwnerFamilyHeaderTable where
  entries : ∀ f, Option (OwnerFamilyHeader data topology f)
  present : ∀ f, (entries f).isSome = true

noncomputable def buildOwnerFamilyHeaderTable
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hd : ∀ a, diameter a = atomTreeWeight D cert (data.catalog.rep a)) :
    Comp (OwnerFamilyHeaderTable data topology) :=
  Comp.bind (Comp.emitN .arrayWrite topology.groups.size
    (fun f : Fin topology.groups.size => (none : Option (OwnerFamilyHeader data topology f)))) fun initial =>
    let run := buildOwnerFamilyHeaders data topology diameter hd (List.finRange topology.groups.size) initial
    { val := ⟨run.val, fun f => buildOwnerFamilyHeaders_present data topology diameter hd _ initial f
        (Or.inl (List.mem_finRange f))⟩
      trace := run.trace }

noncomputable def OwnerFamilyHeaderTable.get (table : OwnerFamilyHeaderTable data topology)
    (f : Fin topology.groups.size) : OwnerFamilyHeader data topology f :=
  (table.entries f).get (table.present f)

theorem familyHeader_member_count :
    ((List.finRange topology.groups.size).map fun f => topology.groups[f].2.length).sum ≤
      (auxGraph D cert).n := by
  have he : (List.finRange topology.groups.size).map (fun f => topology.groups[f].2.length) =
      topology.groups.toList.map (fun group => group.2.length) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [he, topology.groups_eq]
  exact ownerFamilyGroups_member_total data hmst

theorem buildOwnerFamilyHeaderTable_cost
    (diameter : Fin data.catalog.packed.inverse.size → ℝ)
    (hd : ∀ a, diameter a = atomTreeWeight D cert (data.catalog.rep a)) :
    (buildOwnerFamilyHeaderTable data topology diameter hd).cost ≤ 13 * (auxGraph D cert).n := by
  have hm := familyHeader_member_count data topology
  have hf : topology.groups.size ≤ (auxGraph D cert).n := by
    have h := (ownerFamilyGroups_count_le_members data hmst).trans
      (ownerFamilyGroups_member_total data hmst)
    simpa only [← topology.groups_eq, Array.length_toList] using h
  unfold buildOwnerFamilyHeaderTable
  simp only [Comp.bind_cost', Comp.emitN_cost, Comp.emitN_val]
  change topology.groups.size +
    (buildOwnerFamilyHeaders data topology diameter hd (List.finRange topology.groups.size) _).cost ≤ _
  rw [buildOwnerFamilyHeaders_cost, List.length_finRange]
  omega

end SSSP.Auxiliary
