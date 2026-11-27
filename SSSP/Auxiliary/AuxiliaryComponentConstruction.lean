import SSSP.Auxiliary.ScaledAtomEdgeScan
import SSSP.Primitives.GraphComponentLabels

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

theorem graphComponentRepresentative_eq (edges : List (Fin (auxGraph D cert).m))
    (he : edges.toFinset = graphPieceEdgeSet D cert)
    (data : GraphComponentData (auxGraph D cert).toMultigraph edges) :
    data.representative = graphPieceRep D cert := by
  funext v
  have hmin := ((graphPieceOf D cert v).exists_min_image (fun z => z.val)
    (graphPieceOf_nonempty D cert v)).choose_spec
  have hcan : ReachableIn (auxGraph D cert).toMultigraph edges.toFinset v (graphPieceRep D cert v) := by
    rw [he]
    exact (Finset.mem_filter.mp hmin.1).2
  have hrep := data.related v
  have hrep' : data.representative v ∈ graphPieceOf D cert v := by
    rw [he] at hrep
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrep⟩
  apply Fin.ext
  apply Nat.le_antisymm
  · exact data.least v _ hcan
  · exact hmin.2 _ hrep'

theorem atomComponentRepresentative_eq (edges : List (Fin (auxGraph D cert).m))
    (he : edges.toFinset = atomEdgeSet D cert)
    (data : GraphComponentData (auxGraph D cert).toMultigraph edges) :
    data.representative = atomRep D cert := by
  funext v
  have hmin := ((atomOf D cert v).exists_min_image (fun z => z.val)
    (atomOf_nonempty D cert v)).choose_spec
  have hcan : ReachableIn (auxGraph D cert).toMultigraph edges.toFinset v (atomRep D cert v) := by
    rw [he]
    exact (Finset.mem_filter.mp hmin.1).2
  have hrep := data.related v
  have hrep' : data.representative v ∈ atomOf D cert v := by
    rw [he] at hrep
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrep⟩
  apply Fin.ext
  apply Nat.le_antisymm
  · exact data.least v _ hcan
  · exact hmin.2 _ hrep'

structure AuxiliaryComponentData (edgeSet : Finset (Fin (auxGraph D cert).m))
    (canonical : Fin (auxGraph D cert).n → Fin (auxGraph D cert).n) where
  edges : List (Fin (auxGraph D cert).m)
  edges_nodup : edges.Nodup
  edges_spec : edges.toFinset = edgeSet
  components : GraphComponentData (auxGraph D cert).toMultigraph edges
  representative_spec : components.representative = canonical

noncomputable def buildGraphPieceComponents (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, lower v = auxr D cert v) (hu : ∀ v, upper v = auxR D cert v) :
    Comp (AuxiliaryComponentData D cert (graphPieceEdgeSet D cert) (graphPieceRep D cert)) :=
  Comp.bind (buildGraphPieceEdges D cert lower upper hl hu) fun edges =>
    Comp.bind (buildGraphComponentData (auxGraph D cert).toMultigraph edges.val) fun data =>
      Comp.pure ⟨edges.val,edges.property.1,edges.property.2,data,
        graphComponentRepresentative_eq D cert edges.val edges.property.2 data⟩

noncomputable def buildAtomComponents (width : Fin (auxGraph D cert).n → ℝ)
    (hw : ∀ v, width v = qVal D cert v) :
    Comp (AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert)) :=
  Comp.bind (buildAtomEdges D cert width hw) fun edges =>
    Comp.bind (buildGraphComponentData (auxGraph D cert).toMultigraph edges.val) fun data =>
      Comp.pure ⟨edges.val,edges.property.1,edges.property.2,data,
        atomComponentRepresentative_eq D cert edges.val edges.property.2 data⟩

theorem buildGraphPieceComponents_cost (lower upper : Fin (auxGraph D cert).n → ℝ)
    (hl : ∀ v, lower v = auxr D cert v) (hu : ∀ v, upper v = auxR D cert v) :
    ((buildGraphPieceComponents D cert lower upper hl hu).cost : ℝ) ≤
      179 * (((auxGraph D cert).m : ℝ) + ((auxGraph D cert).n : ℝ) * tau (auxGraph D cert).n) := by
  let edges := buildGraphPieceEdges D cert lower upper hl hu
  have hs := buildGraphPieceEdges_cost D cert lower upper hl hu
  let data := buildGraphComponentData (auxGraph D cert).toMultigraph edges.val.val
  have hc := buildGraphComponentData_cost (auxGraph D cert).toMultigraph (auxGraph D cert).n_pos edges.val
  have hlen : edges.val.val.length ≤ (auxGraph D cert).m := by
    simpa only [Fintype.card_fin] using edges.val.property.1.length_le_card
  have hsR : (edges.cost : ℝ) ≤ 59 * ((auxGraph D cert).m : ℝ) := by exact_mod_cast hs
  have hlenR : (edges.val.val.length : ℝ) ≤ (auxGraph D cert).m := by exact_mod_cast hlen
  unfold buildGraphPieceComponents
  simp only [Comp.bind_cost',Comp.pure_cost,add_zero,Nat.cast_add]
  have hτ := tau_ge_two (auxGraph D cert).n
  have hn := Nat.cast_nonneg (α := ℝ) (auxGraph D cert).n
  change (data.cost : ℝ) ≤ 120 * ((edges.val.val.length : ℝ) + ((auxGraph D cert).n : ℝ) * tau (auxGraph D cert).n) at hc
  change (edges.cost : ℝ) + (data.cost : ℝ) ≤ _
  nlinarith

noncomputable def buildScaledAtomComponents (width : Fin (auxGraph D cert).n → DyadicRegister 7)
    (hw : ∀ v, v ≠ auxRoot D cert → (width v).denote = qVal D cert v) :
    Comp (AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert)) :=
  Comp.bind (buildScaledAtomEdges D cert width hw) fun edges =>
    Comp.bind (buildGraphComponentData (auxGraph D cert).toMultigraph edges.val) fun data =>
      Comp.pure ⟨edges.val,edges.property.1,edges.property.2,data,
        atomComponentRepresentative_eq D cert edges.val edges.property.2 data⟩

theorem buildScaledAtomComponents_cost (width : Fin (auxGraph D cert).n → DyadicRegister 7)
    (hw : ∀ v, v ≠ auxRoot D cert → (width v).denote = qVal D cert v) :
    ((buildScaledAtomComponents D cert width hw).cost : ℝ) ≤
      174 * (((auxGraph D cert).m : ℝ) + ((auxGraph D cert).n : ℝ) * tau (auxGraph D cert).n) := by
  let edges := buildScaledAtomEdges D cert width hw
  let data := buildGraphComponentData (auxGraph D cert).toMultigraph edges.val.val
  have hs := buildScaledAtomEdges_cost D cert width hw
  have hc := buildGraphComponentData_cost (auxGraph D cert).toMultigraph (auxGraph D cert).n_pos edges.val
  have hlen : edges.val.val.length ≤ (auxGraph D cert).m := by
    simpa only [Fintype.card_fin] using edges.val.property.1.length_le_card
  have hsR : (edges.cost : ℝ) ≤ 54 * ((auxGraph D cert).m : ℝ) := by exact_mod_cast hs
  have hlenR : (edges.val.val.length : ℝ) ≤ (auxGraph D cert).m := by exact_mod_cast hlen
  unfold buildScaledAtomComponents
  simp only [Comp.bind_cost',Comp.pure_cost,add_zero,Nat.cast_add]
  have hτ := tau_ge_two (auxGraph D cert).n
  have hn := Nat.cast_nonneg (α := ℝ) (auxGraph D cert).n
  change (data.cost : ℝ) ≤ 120 * ((edges.val.val.length : ℝ) + ((auxGraph D cert).n : ℝ) * tau (auxGraph D cert).n) at hc
  change (edges.cost : ℝ) + (data.cost : ℝ) ≤ _
  nlinarith

end SSSP.Auxiliary
