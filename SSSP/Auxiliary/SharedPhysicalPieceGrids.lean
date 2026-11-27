import SSSP.Auxiliary.CompanionPieceRanges
import SSSP.Auxiliary.PieceCatalogBounds
import SSSP.Auxiliary.PhysicalPieceGrid

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
    (C : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))

noncomputable def CompanionPieceRangeData.lookup (ranges : CompanionPieceRangeData D cert C)
    (c : Fin (auxGraph D cert).n) (hc : C.components.representative c = c) :
    ComponentRangeEntry (auxGraph D cert).n :=
  (ranges.entries c).get (by
    obtain ⟨entry,he,_,_,_⟩ := ranges.correct c hc
    simp only [he,Option.isSome_some])

theorem CompanionPieceRangeData.lookup_spec (ranges : CompanionPieceRangeData D cert C)
    (c : Fin (auxGraph D cert).n) (hc : C.components.representative c = c) :
    (ranges.lookup C c hc).seed ∈ graphPieceOf D cert c ∧
    128 * (ranges.lookup C c hc).lower = pieceMinR D cert c ∧
    128 * (ranges.lookup C c hc).upper = pieceMaxR D cert c := by
  obtain ⟨entry,he,hmem,hlo,hup⟩ := ranges.correct c hc
  simpa only [lookup,he,Option.get_some] using And.intro hmem (And.intro hlo hup)

theorem CompanionPieceRangeData.lookup_some (ranges : CompanionPieceRangeData D cert C)
    (c : Fin (auxGraph D cert).n) (hc : C.components.representative c = c) :
    ranges.entries c = some (ranges.lookup C c hc) := by
  obtain ⟨entry,he,_,_,_⟩ := ranges.correct c hc
  simp only [lookup,he,Option.get_some]

structure CompanionPieceRangeRead (c : Fin (auxGraph D cert).n) where
  values : ComponentRangeEntry (auxGraph D cert).n
  lower_spec : 128 * values.lower = pieceMinR D cert c
  upper_spec : 128 * values.upper = pieceMaxR D cert c
  seed_mem : values.seed ∈ graphPieceOf D cert c
  seed_minimum : auxr D cert values.seed = pieceMinR D cert c

noncomputable def readCompanionPieceRange (ranges : CompanionPieceRangeData D cert C)
    (c : Fin (auxGraph D cert).n) (hc : C.components.representative c = c) : Comp (CompanionPieceRangeRead (D := D) (cert := cert) c) :=
  let entry := ranges.lookup C c hc
  let spec := ranges.lookup_spec C c hc
  have hseed := ranges.seed_spec c entry (ranges.lookup_some C c hc)
  Comp.emitN .arrayRead 3 ⟨entry,spec.2.1,spec.2.2,spec.1,hseed.symm.trans spec.2.1⟩

abbrev PhysicalPieceGridCache := (c : Fin (auxGraph D cert).n) → Option (PhysicalPieceGrid D cert c)

noncomputable def storeNonrootPhysicalGrid (ranges : CompanionPieceRangeData D cert C)
    (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives})
    (hn : p.val ≠ auxRoot D cert) (cache : PhysicalPieceGridCache (D := D) (cert := cert)) :
    Comp (PhysicalPieceGridCache (D := D) (cert := cert)) :=
  have hc : C.components.representative p.val = p.val := (C.components.representatives_mem _).mp p.property
  Comp.bind (readCompanionPieceRange C ranges p.val hc) fun entry =>
    Comp.bind (buildPhysicalPieceGrid D cert p.val hn entry.values.lower entry.values.upper
      (auxGraph D cert).n entry.lower_spec entry.upper_spec
      (by simpa only [Finset.card_univ,Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ (graphPieceOf D cert p.val)))) fun grid =>
      Comp.emit .arrayWrite (Function.update cache p.val (some grid))

noncomputable def storePhysicalGrid (ranges : CompanionPieceRangeData D cert C)
    (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives})
    (cache : PhysicalPieceGridCache (D := D) (cert := cert)) : Comp (PhysicalPieceGridCache (D := D) (cert := cert)) :=
  Comp.bind (Comp.emit .wordCmp
    (⟨decide (p.val ≠ auxRoot D cert),rfl⟩ : {keep : Bool // keep = decide (p.val ≠ auxRoot D cert)})) fun decision =>
  Comp.bind (Comp.emit .branch decision) fun decision =>
  if hkeep : decision.val = true then
    storeNonrootPhysicalGrid C ranges p (of_decide_eq_true (decision.property.symm.trans hkeep)) cache
  else Comp.pure cache

theorem storePhysicalGrid_at (ranges : CompanionPieceRangeData D cert C)
    (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives})
    (cache : PhysicalPieceGridCache (D := D) (cert := cert)) (hn : p.val ≠ auxRoot D cert) :
    ((storePhysicalGrid C ranges p cache).val p.val).isSome = true := by
  simp [storePhysicalGrid,storeNonrootPhysicalGrid,Comp.bind_val',Comp.emit_val,hn]

theorem storePhysicalGrid_outside (ranges : CompanionPieceRangeData D cert C)
    (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives})
    (cache : PhysicalPieceGridCache (D := D) (cert := cert)) (c : Fin (auxGraph D cert).n)
    (hne : c ≠ p.val) : (storePhysicalGrid C ranges p cache).val c = cache c := by
  by_cases hn : p.val ≠ auxRoot D cert
  all_goals simp [storePhysicalGrid,storeNonrootPhysicalGrid,Comp.bind_val',Comp.emit_val,hn,Function.update_of_ne hne]


private theorem pieceGrid_bind_cost {α β : Type} (c : Comp α) (f : α → Comp β)
    (A B : ℕ) (hc : c.cost ≤ A) (hf : ∀ a, (f a).cost ≤ B) :
    (Comp.bind c f).cost ≤ A + B := by
  rw [Comp.bind_cost']
  exact Nat.add_le_add hc (hf c.val)

theorem storeNonrootPhysicalGrid_cost (ranges : CompanionPieceRangeData D cert C)
    (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives})
    (hn : p.val ≠ auxRoot D cert) (cache : PhysicalPieceGridCache (D := D) (cert := cert)) :
    (storeNonrootPhysicalGrid C ranges p hn cache).cost ≤ 84 * (graphPieceOf D cert p.val).card + 65 := by
  unfold storeNonrootPhysicalGrid
  apply (pieceGrid_bind_cost _ _ 3 (84 * (graphPieceOf D cert p.val).card + 62) (by rfl) ?_).trans (by omega)
  intro entry
  rw [Comp.bind_cost',Comp.emit_cost]
  have hg := buildPhysicalPieceGrid_cost D cert p.val hn entry.values.lower entry.values.upper
    (auxGraph D cert).n entry.lower_spec entry.upper_spec
    (by simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (graphPieceOf D cert p.val)))
  omega

theorem storePhysicalGrid_cost (ranges : CompanionPieceRangeData D cert C)
    (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives})
    (cache : PhysicalPieceGridCache (D := D) (cert := cert)) :
    (storePhysicalGrid C ranges p cache).cost ≤ 84 * (graphPieceOf D cert p.val).card + 67 := by
  unfold storePhysicalGrid
  apply (pieceGrid_bind_cost _ _ 1 (84 * (graphPieceOf D cert p.val).card + 66) (by rfl) ?_).trans (by omega)
  intro decision
  apply (pieceGrid_bind_cost _ _ 1 (84 * (graphPieceOf D cert p.val).card + 65) (by rfl) ?_).trans (by omega)
  intro decision
  split_ifs with hkeep
  · exact storeNonrootPhysicalGrid_cost C ranges p _ cache
  · simp [Comp.pure_cost]

noncomputable def storePhysicalGrids (ranges : CompanionPieceRangeData D cert C) :
    List {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives} →
      Comp (PhysicalPieceGridCache (D := D) (cert := cert))
  | [] => Comp.emitN .arrayWrite (auxGraph D cert).n (fun _ => none)
  | p :: ps => Comp.bind (storePhysicalGrids ranges ps) fun cache => storePhysicalGrid C ranges p cache

theorem storePhysicalGrids_cost (ranges : CompanionPieceRangeData D cert C)
    (ps : List {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives}) :
    (storePhysicalGrids C ranges ps).cost ≤ (auxGraph D cert).n +
      (ps.map fun p => 84 * (graphPieceOf D cert p.val).card + 67).sum := by
  induction ps with
  | nil => simp [storePhysicalGrids]
  | cons p ps ih =>
    have h := storePhysicalGrid_cost C ranges p (storePhysicalGrids C ranges ps).val
    simp only [storePhysicalGrids,Comp.bind_cost',List.map_cons,List.sum_cons]
    omega

theorem storePhysicalGrids_coverage (ranges : CompanionPieceRangeData D cert C)
    (ps : List {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives})
    (c : Fin (auxGraph D cert).n) (hc : c ∈ ps.map Subtype.val) (hn : c ≠ auxRoot D cert) :
    ((storePhysicalGrids C ranges ps).val c).isSome = true := by
  induction ps with
  | nil => simp at hc
  | cons p ps ih =>
    simp only [storePhysicalGrids,Comp.bind_val']
    by_cases hp : c = p.val
    · subst c; exact storePhysicalGrid_at C ranges p _ hn
    · rw [storePhysicalGrid_outside C ranges p _ c hp]
      exact ih (by simpa only [List.map_cons,List.mem_cons,hp,false_or] using hc)

structure SharedPhysicalPieceGrids where
  cache : PhysicalPieceGridCache (D := D) (cert := cert)
  coverage : ∀ c, C.components.representative c = c → c ≠ auxRoot D cert → (cache c).isSome = true

noncomputable def buildSharedPhysicalPieceGrids (ranges : CompanionPieceRangeData D cert C) : Comp (SharedPhysicalPieceGrids C) := by
  let run := storePhysicalGrids C ranges C.components.representatives.attach
  have hc : ∀ c, C.components.representative c = c → c ≠ auxRoot D cert → (run.val c).isSome = true := by
    intro c hfix hn
    apply storePhysicalGrids_coverage C ranges _ c _ hn
    have hmem := (C.components.representatives_mem c).mpr hfix
    exact List.mem_map.mpr ⟨⟨c,hmem⟩,List.mem_attach _ _,rfl⟩
  exact { val := ⟨run.val,hc⟩
          trace := run.trace }

theorem buildSharedPhysicalPieceGrids_cost (ranges : CompanionPieceRangeData D cert C) :
    (buildSharedPhysicalPieceGrids C ranges).cost ≤ 152 * (auxGraph D cert).n := by
  have h := storePhysicalGrids_cost C ranges C.components.representatives.attach
  have hsum : (C.components.representatives.attach.map
      fun p => 84 * (graphPieceOf D cert p.val).card + 67).sum =
      84 * (auxGraph D cert).n + 67 * C.components.representatives.length := by
    rw [List.attach_map_val (f := fun c : Fin (auxGraph D cert).n => 84 * (graphPieceOf D cert c).card + 67),List.sum_map_add,List.sum_map_mul_left,componentPieceCatalog_card_sum C]
    simp [Nat.mul_comm]
  rw [hsum] at h
  have hlen : C.components.representatives.length ≤ (auxGraph D cert).n := by
    simpa only [Fintype.card_fin] using C.components.representatives_nodup.length_le_card
  change (storePhysicalGrids C ranges C.components.representatives.attach).cost ≤ _
  omega

noncomputable def SharedPhysicalPieceGrids.lookup (grids : SharedPhysicalPieceGrids C)
    (c : Fin (auxGraph D cert).n) (hc : C.components.representative c = c)
    (hn : c ≠ auxRoot D cert) : PhysicalPieceGrid D cert c :=
  (grids.cache c).get (grids.coverage c hc hn)

theorem physical_component_representative_fixed (v : Fin (auxGraph D cert).n) :
    C.components.representative (C.components.representative v) = C.components.representative v :=
  ((C.components.same_iff v _).mpr (C.components.related v)).symm

noncomputable def SharedPhysicalPieceGrids.vertexGrid (grids : SharedPhysicalPieceGrids C)
    (v : Fin (auxGraph D cert).n) (hv : v ≠ auxRoot D cert) :
    PhysicalPieceGrid D cert (graphPieceRep D cert v) := by
  let c := C.components.representative v
  have hc : C.components.representative c = c := physical_component_representative_fixed C v
  have hn : c ≠ auxRoot D cert := by
    dsimp only [c]
    rw [C.representative_spec]
    exact mem_graphPieceOf_ne_root D cert hv (graphPieceRep_mem D cert v)
  exact congrFun C.representative_spec v ▸ grids.lookup C c hc hn

end SSSP.Auxiliary
