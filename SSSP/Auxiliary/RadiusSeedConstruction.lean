import SSSP.Auxiliary.GraphPieceRuntime
import SSSP.Primitives.EdgeSearchNetwork

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
    (C : AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert))

structure PieceRadiusSeed (c : Fin (auxGraph D cert).n) where
  vertex : Fin (auxGraph D cert).n
  member : vertex ∈ graphPieceOf D cert c
  root_or_minimum : vertex = auxRoot D cert ∨ qIdx D cert vertex = 2

theorem minimumRadius_qIdx (c v : Fin (auxGraph D cert).n)
    (hc : c ≠ auxRoot D cert) (hfix : graphPieceRep D cert c = c)
    (hv : v ∈ graphPieceOf D cert c) (hmin : auxr D cert v = pieceMinR D cert c) :
    qIdx D cert v = 2 := by
  have hrep := (graphPieceRep_eq_of_mem D cert hv).trans hfix
  have hpos := pieceMinR_pos D cert hc
  simp [qIdx,hrep,hmin,ne_of_gt hpos]

noncomputable def buildPieceRadiusSeed (ranges : PieceRangeData D cert C)
    (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives}) :
    Comp (PieceRadiusSeed (D := D) (cert := cert) p.val) :=
  Comp.bind (Comp.emit .wordCmp
    (⟨decide (p.val ≠ auxRoot D cert),rfl⟩ : {keep : Bool // keep = decide (p.val ≠ auxRoot D cert)})) fun decision =>
  Comp.bind (Comp.emit .branch decision) fun decision =>
  if hkeep : decision.val = true then
    have hn : p.val ≠ auxRoot D cert := of_decide_eq_true (decision.property.symm.trans hkeep)
    have hc : C.components.representative p.val = p.val := (C.components.representatives_mem _).mp p.property
    have hfix : graphPieceRep D cert p.val = p.val := (congrFun C.representative_spec p.val).symm.trans hc
    Comp.bind (readPieceRange C ranges p.val hc) fun entry => Comp.pure {
      vertex := entry.values.seed
      member := entry.seed_mem
      root_or_minimum := Or.inr (minimumRadius_qIdx p.val entry.values.seed hn hfix entry.seed_mem entry.seed_minimum) }
  else
    have heq : p.val = auxRoot D cert := by
      by_contra hn
      exact hkeep (decision.property.trans (decide_eq_true hn))
    Comp.pure ⟨p.val,self_mem_graphPieceOf D cert _,Or.inl heq⟩

private theorem seed_bind_cost {α β : Type} (c : Comp α) (f : α → Comp β)
    (A B : ℕ) (hc : c.cost ≤ A) (hf : ∀ a, (f a).cost ≤ B) :
    (Comp.bind c f).cost ≤ A + B := by
  rw [Comp.bind_cost']
  exact Nat.add_le_add hc (hf c.val)

theorem buildPieceRadiusSeed_cost (ranges : PieceRangeData D cert C)
    (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives}) :
    (buildPieceRadiusSeed C ranges p).cost ≤ 5 := by
  unfold buildPieceRadiusSeed
  apply seed_bind_cost _ _ 1 4 (by rfl)
  intro decision
  apply seed_bind_cost _ _ 1 3 (by rfl)
  intro decision
  split_ifs
  · simp only [Comp.bind_cost',Comp.pure_cost,add_zero]
    exact Nat.le_refl _
  · simp [Comp.pure_cost]

abbrev RadiusSeedEntry :=
  (p : {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives}) ×
    PieceRadiusSeed (D := D) (cert := cert) p.val

noncomputable def buildRadiusSeedEntries (ranges : PieceRangeData D cert C) :
    List {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives} →
      Comp (List (RadiusSeedEntry C))
  | [] => Comp.pure []
  | p :: ps => Comp.bind (buildPieceRadiusSeed C ranges p) fun seed =>
      Comp.bind (buildRadiusSeedEntries ranges ps) fun rest =>
        Comp.emitN .arrayWrite 2 (⟨p,seed⟩ :: rest)

@[simp] theorem buildRadiusSeedEntries_catalog (ranges : PieceRangeData D cert C)
    (ps : List {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives}) :
    ((buildRadiusSeedEntries C ranges ps).val.map Sigma.fst) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [buildRadiusSeedEntries,Comp.bind_val',Comp.emitN_val,List.map_cons,ih]

theorem buildRadiusSeedEntries_cost (ranges : PieceRangeData D cert C)
    (ps : List {c : Fin (auxGraph D cert).n // c ∈ C.components.representatives}) :
    (buildRadiusSeedEntries C ranges ps).cost ≤ 7 * ps.length := by
  induction ps with
  | nil => simp [buildRadiusSeedEntries]
  | cons p ps ih =>
    have h := buildPieceRadiusSeed_cost C ranges p
    simp only [buildRadiusSeedEntries,Comp.bind_cost',Comp.emitN_cost,List.length_cons]
    omega

noncomputable def readRadiusSeedVertices : List (RadiusSeedEntry C) → Comp (List (Fin (auxGraph D cert).n))
  | [] => Comp.pure []
  | entry :: entries => Comp.bind (Comp.emit .arrayRead entry.2.vertex) fun v =>
      Comp.bind (readRadiusSeedVertices entries) fun rest => Comp.emit .arrayWrite (v :: rest)

@[simp] theorem readRadiusSeedVertices_val (entries : List (RadiusSeedEntry C)) :
    (readRadiusSeedVertices C entries).val = entries.map (fun e => e.2.vertex) := by
  induction entries with
  | nil => rfl
  | cons e es ih => simp [readRadiusSeedVertices,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem readRadiusSeedVertices_cost (entries : List (RadiusSeedEntry C)) :
    (readRadiusSeedVertices C entries).cost = 2 * entries.length := by
  induction entries with
  | nil => rfl
  | cons e es ih => simp [readRadiusSeedVertices,Comp.bind_cost',Comp.emit_cost,ih]; omega

structure RadiusSeedData where
  entries : List (RadiusSeedEntry C)
  catalog : entries.map Sigma.fst = C.components.representatives.attach
  vertices : List (Fin (auxGraph D cert).n)
  vertices_spec : vertices = entries.map (fun e => e.2.vertex)

noncomputable def buildRadiusSeeds (ranges : PieceRangeData D cert C) : Comp (RadiusSeedData C) := by
  let entries := buildRadiusSeedEntries C ranges C.components.representatives.attach
  let vertices := readRadiusSeedVertices C entries.val
  exact { val := ⟨entries.val,buildRadiusSeedEntries_catalog C ranges _,vertices.val,
            readRadiusSeedVertices_val C entries.val⟩
          trace := entries.trace ++ vertices.trace }

theorem buildRadiusSeeds_cost (ranges : PieceRangeData D cert C) :
    (buildRadiusSeeds C ranges).cost ≤ 9 * (auxGraph D cert).n := by
  have he := buildRadiusSeedEntries_cost C ranges C.components.representatives.attach
  have hc := buildRadiusSeedEntries_catalog C ranges C.components.representatives.attach
  have hlen : (buildRadiusSeedEntries C ranges C.components.representatives.attach).val.length =
      C.components.representatives.length := by simpa only [List.length_map,List.length_attach] using congrArg List.length hc
  have hv := readRadiusSeedVertices_cost C (buildRadiusSeedEntries C ranges C.components.representatives.attach).val
  rw [hlen] at hv
  simp only [List.length_attach] at he
  have hn : C.components.representatives.length ≤ (auxGraph D cert).n := by
    simpa only [Fintype.card_fin] using C.components.representatives_nodup.length_le_card
  change ((buildRadiusSeedEntries C ranges C.components.representatives.attach).trace ++
    (readRadiusSeedVertices C (buildRadiusSeedEntries C ranges C.components.representatives.attach).val).trace).length ≤ _
  rw [List.length_append]
  change (buildRadiusSeedEntries C ranges C.components.representatives.attach).cost +
    (readRadiusSeedVertices C (buildRadiusSeedEntries C ranges C.components.representatives.attach).val).cost ≤ _
  omega

theorem RadiusSeedData.minimum (seeds : RadiusSeedData C) (v : Fin (auxGraph D cert).n)
    (hv : v ∈ seeds.vertices) : v = auxRoot D cert ∨ qIdx D cert v = 2 := by
  rw [seeds.vertices_spec] at hv
  obtain ⟨entry,he,hv⟩ := List.mem_map.mp hv
  rw [← hv]
  exact entry.2.root_or_minimum

theorem RadiusSeedData.cover (seeds : RadiusSeedData C)
    (network : EdgeSearchNetwork (auxGraph D cert).toMultigraph C.edges)
    (v : Fin (auxGraph D cert).n) : ∃ s ∈ seeds.vertices, network.graph.Reachable s v := by
  let c := C.components.representative v
  have hcmem := C.components.representative_mem v
  have hp : (⟨c,hcmem⟩ : {c // c ∈ C.components.representatives}) ∈ seeds.entries.map Sigma.fst := by
    rw [seeds.catalog]
    exact List.mem_attach _ _
  obtain ⟨entry,he,hp⟩ := List.mem_map.mp hp
  have hcomponent : entry.1.val = c := congrArg Subtype.val hp
  refine ⟨entry.2.vertex,?_,?_⟩
  · rw [seeds.vertices_spec]
    exact List.mem_map.mpr ⟨entry,he,rfl⟩
  · apply network.reachable_of_reachableIn
    rw [C.edges_spec]
    let seed := entry.2.vertex
    have hseed := (Finset.mem_filter.mp entry.2.member).2
    change ReachableIn _ _ entry.1.val seed at hseed
    rw [hcomponent] at hseed
    have hv : v ∈ graphPieceOf D cert c := by
      apply (graphPieceRep_eq_iff D cert c v).mp
      have hfix := component_representative_fixed C v
      have hc : graphPieceRep D cert c = c := (congrFun C.representative_spec c).symm.trans hfix
      exact hc.trans (congrFun C.representative_spec v)
    exact reachableIn_trans (reachableIn_symm hseed) (Finset.mem_filter.mp hv).2

theorem RadiusSeedData.length_le (seeds : RadiusSeedData C) :
    seeds.vertices.length ≤ (auxGraph D cert).n := by
  rw [seeds.vertices_spec,List.length_map]
  have hc := congrArg List.length seeds.catalog
  simp only [List.length_map,List.length_attach] at hc
  rw [hc]
  simpa only [Fintype.card_fin] using C.components.representatives_nodup.length_le_card

end SSSP.Auxiliary
