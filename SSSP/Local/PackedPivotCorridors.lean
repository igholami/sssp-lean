import SSSP.Local.PivotCorridorThreshold
import SSSP.Primitives.PackedVertexReads
import SSSP.Primitives.PackedVertexEquiv
import SSSP.Primitives.WeightedRecordTransport

/-! Copy corridor records into actual dense pivot identifiers. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.OwnerDecomp
open SSSP.Model SSSP.Primitives
open scoped Classical

noncomputable def copyPackedPivotCorridor {G : PosGraph} {vs : List (Fin G.n)}
    (packing : PackedVertexData vs) (edge : PivotCorridorEdge G)
    (hs : edge.src∈vs) (hd : edge.dst∈vs) :
    Comp {record : WeightedMergeRecord packing.inverse.size //
      (packing.inverse[record.1.val],packing.inverse[record.2.1.val],record.2.2)=
        (edge.src,edge.dst,edge.weight)} := by
  let src:=Comp.emit .arrayRead edge.src
  let dst:=Comp.emit .arrayRead edge.dst
  let p:=readPackedVertex packing src.val hs
  let q:=readPackedVertex packing dst.val hd
  let weight:=Comp.emit .arrayRead edge.weight
  let copied:=Comp.emit .realCopy weight.val
  let stored:=Comp.emitN .arrayWrite 3 (p.val.val,q.val.val,copied.val)
  have hp : packing.inverse[p.val.val.val]=edge.src :=
    (congrArg (fun i : Fin packing.inverse.size => packing.inverse[i.val]) p.val.property).trans
      (packing.inverse_lookup edge.src hs)
  have hq : packing.inverse[q.val.val.val]=edge.dst :=
    (congrArg (fun i : Fin packing.inverse.size => packing.inverse[i.val]) q.val.property).trans
      (packing.inverse_lookup edge.dst hd)
  exact {
    val :=⟨stored.val,by change (packing.inverse[p.val.val.val],packing.inverse[q.val.val.val],edge.weight)=_;rw [hp,hq]⟩
    trace :=src.trace++dst.trace++p.trace++q.trace++weight.trace++copied.trace++stored.trace }

@[simp] theorem copyPackedPivotCorridor_cost {G : PosGraph} {vs : List (Fin G.n)}
    (packing : PackedVertexData vs) (edge : PivotCorridorEdge G)
    (hs : edge.src∈vs) (hd : edge.dst∈vs) :
    (copyPackedPivotCorridor packing edge hs hd).cost=13 := rfl

noncomputable def copyPackedPivotCorridors {G : PosGraph} {vs : List (Fin G.n)}
    (packing : PackedVertexData vs) : (edges : List (PivotCorridorEdge G)) →
    (∀e∈edges,e.src∈vs ∧e.dst∈vs) →
    Comp {records : List (WeightedMergeRecord packing.inverse.size) //
      mapWeightedRecords (fun i => packing.inverse[i.val]) records=
        edges.map (fun e => (e.src,e.dst,e.weight))}
  | [], _ => Comp.pure ⟨[],rfl⟩
  | edge::rest, hm => by
    let he:=hm edge List.mem_cons_self
    let head:=copyPackedPivotCorridor packing edge he.1 he.2
    let tail:=copyPackedPivotCorridors packing rest (fun e he => hm e (List.mem_cons_of_mem _ he))
    let result:=Comp.emit .arrayWrite (head.val.val::tail.val.val)
    have hspec : mapWeightedRecords (fun i => packing.inverse[i.val]) result.val=
        (edge::rest).map (fun e => (e.src,e.dst,e.weight)) := by
      exact congrArg₂ List.cons head.val.property tail.val.property
    exact {val :=⟨result.val,hspec⟩,trace :=head.trace++tail.trace++result.trace}

@[simp] theorem copyPackedPivotCorridors_cost {G : PosGraph} {vs : List (Fin G.n)}
    (packing : PackedVertexData vs) (edges : List (PivotCorridorEdge G))
    (hm : ∀e∈edges,e.src∈vs ∧e.dst∈vs) :
    (copyPackedPivotCorridors packing edges hm).cost=14*edges.length := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    unfold copyPackedPivotCorridors
    simp only [Comp.cost,List.length_append]
    change (copyPackedPivotCorridor packing edge _ _).cost+
      (copyPackedPivotCorridors packing rest _).cost+1=14*(rest.length+1)
    rw [copyPackedPivotCorridor_cost,ih]
    omega

@[simp] theorem copyPackedPivotCorridors_length {G : PosGraph} {vs : List (Fin G.n)}
    (packing : PackedVertexData vs) (edges : List (PivotCorridorEdge G))
    (hm : ∀e∈edges,e.src∈vs ∧e.dst∈vs) :
    (copyPackedPivotCorridors packing edges hm).val.val.length=edges.length := by
  have h:=congrArg List.length (copyPackedPivotCorridors packing edges hm).val.property
  simpa only [mapWeightedRecords,List.length_map] using h

theorem packedPivotRecords_nonneg {G : PosGraph} {vs : List (Fin G.n)}
    (packing : PackedVertexData vs) (edges : List (PivotCorridorEdge G))
    (hm : ∀e∈edges,e.src∈vs ∧e.dst∈vs) (hw : ∀e∈edges,0≤e.weight) :
    ∀e∈(copyPackedPivotCorridors packing edges hm).val.val,0≤e.2.2 := by
  intro record hr
  have hi : (packing.inverse[record.1.val],packing.inverse[record.2.1.val],record.2.2)∈
      mapWeightedRecords (fun i =>packing.inverse[i.val])
        (copyPackedPivotCorridors packing edges hm).val.val := List.mem_map.mpr ⟨record,hr,rfl⟩
  rw [(copyPackedPivotCorridors packing edges hm).val.property] at hi
  obtain ⟨e,he,heq⟩:=List.mem_map.mp hi
  exact (congrArg (fun r : WeightedMergeRecord G.n =>r.2.2) heq).symm ▸ hw e he

theorem corridor_record_threshold {G : PosGraph} (edges : List (PivotCorridorEdge G))
    (threshold : ℝ) :
    thresholdRecordEdge (edges.map (fun e => (e.src,e.dst,e.weight))) threshold=
      fun x y =>∃e∈edges,e.src=x ∧e.dst=y ∧e.weight≤threshold := by
  funext x y
  apply propext
  constructor
  · rintro ⟨w,hm,hw⟩
    obtain ⟨e,he,heq⟩:=List.mem_map.mp hm
    have hs:=congrArg Prod.fst heq
    have hd:=congrArg (fun e : WeightedMergeRecord G.n => e.2.1) heq
    have hh:=congrArg (fun e : WeightedMergeRecord G.n => e.2.2) heq
    exact ⟨e,he,hs,hd,hh.trans_le hw⟩
  · rintro ⟨e,he,hs,hd,hw⟩
    refine ⟨e.weight,List.mem_map.mpr ⟨e,he,?_⟩,hw⟩
    simp only [hs,hd]

end SSSP.Local.OwnerDecomp
