import SSSP.Auxiliary.OwnerCoordinate
import SSSP.Primitives.ArrayScatter
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b)

def ownerIDsDiffer {n : ℕ} (x y : Fin n) : Bool := decide (x ≠ y)

noncomputable def collectInterownerEdges (owner : Fin G.n → Fin G.n) :
    List (Fin G.m) → Array (Fin G.m) → Comp (Array (Fin G.m))
  | [], out => Comp.pure out
  | e :: rest, out =>
    Comp.bind (Comp.emitN .arrayRead 2 (G.u e,G.v e)) fun ends =>
    Comp.bind (Comp.emitN .arrayRead 2 (owner ends.1,owner ends.2)) fun owners =>
    Comp.bind (Comp.emit .wordCmp (ownerIDsDiffer owners.1 owners.2)) fun inter =>
    Comp.bind (if inter then Comp.emit .arrayWrite (out.push e) else Comp.pure out) fun out' =>
      collectInterownerEdges owner rest out'

theorem collectInterownerEdges_val (owner : Fin G.n → Fin G.n) (es : List (Fin G.m)) (out : Array (Fin G.m)) :
    (collectInterownerEdges owner es out).val.toList = out.toList ++
      es.filter (fun e => decide (owner (G.u e) ≠ owner (G.v e))) := by
  induction es generalizing out with
  | nil => simp only [collectInterownerEdges,Comp.pure_val,List.filter_nil,List.append_nil]
  | cons e rest ih =>
    simp only [collectInterownerEdges,Comp.bind_val',Comp.emitN_val,Comp.emit_val]
    simp only [ownerIDsDiffer,List.filter_cons,decide_eq_true_eq]
    by_cases h : owner (G.u e) ≠ owner (G.v e)
    · repeat' rw [if_pos h]
      simp only [Comp.emit_val,ih,Array.toList_push,List.append_assoc,List.singleton_append]
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_val,ih]

theorem collectInterownerEdges_cost (owner : Fin G.n → Fin G.n) (es : List (Fin G.m)) (out : Array (Fin G.m)) :
    (collectInterownerEdges owner es out).cost ≤ 6 * es.length := by
  induction es generalizing out with
  | nil => exact le_refl _
  | cons e rest ih =>
    simp only [collectInterownerEdges,Comp.bind_cost',Comp.bind_val',Comp.emitN_cost,Comp.emitN_val,Comp.emit_cost,Comp.emit_val,
      List.length_cons]
    simp only [ownerIDsDiffer,decide_eq_true_eq]
    by_cases h : owner (G.u e) ≠ owner (G.v e)
    · have hh := ih (out.push e)
      repeat' rw [if_pos h]
      simp only [Comp.emit_cost,Comp.emit_val]
      omega
    · have hh := ih out
      simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_cost,Comp.pure_val]
      omega

structure InterownerEdgeArray where
  edges : Array (Fin G.m)
  correct : edges.toList = interownerEdgeList D

noncomputable def buildInterownerEdgeArray (owner : Fin G.n → Fin G.n) (ho : ∀ v, owner v = D.owner v) :
    Comp (InterownerEdgeArray D) := by
  let init := Comp.emit .arrayWrite (#[] : Array (Fin G.m))
  let run := collectInterownerEdges owner (List.finRange G.m) init.val
  have hr : run.val.toList = interownerEdgeList D := by
    rw [collectInterownerEdges_val]
    simp only [init,Comp.emit_val,Array.toList_empty,List.nil_append]
    unfold interownerEdgeList isInterowner
    simp only [ho]
  exact {val := ⟨run.val,hr⟩,trace := init.trace ++ run.trace}

namespace InterownerEdgeArray
variable {D} (data : InterownerEdgeArray D)

theorem size_eq : data.edges.size = (projectedPivotGraph D).M := by
  have h := congrArg List.length data.correct
  simpa only [Array.length_toList,projectedPivotGraph] using h

noncomputable def original (j : Fin (projectedPivotGraph D).M) : Fin G.m :=
  data.edges[j.val]'(by rw [data.size_eq]; exact j.isLt)

theorem original_eq (j : Fin (projectedPivotGraph D).M) : data.original j = projOrigEdge D j := by
  have h := congrArg (fun xs : List (Fin G.m) => xs[j.val]?) data.correct
  have hj : j.val < data.edges.size := by rw [data.size_eq]; exact j.isLt
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem hj,List.getElem?_eq_getElem j.isLt] at h
  exact Option.some.inj h

theorem original_injective : Function.Injective data.original := by
  intro i j h
  apply projOrigEdge_inj D
  simpa only [← data.original_eq] using h
end InterownerEdgeArray

variable (cert : RouteCertificate (projectedPivotGraph D))

noncomputable def buildPhysicalCertNames (data : InterownerEdgeArray D) : Comp (Fin G.m → Option (Fin cert.dict.length)) :=
  Comp.bind (Comp.emitN .arrayWrite G.m (fun _ => none)) fun names =>
    scatterArray data.original (fun j => some (cert.certIdx j)) (List.finRange (projectedPivotGraph D).M) names

theorem buildPhysicalCertNames_interowner (data : InterownerEdgeArray D) (e : Fin G.m)
    (he : D.owner (G.u e) ≠ D.owner (G.v e)) :
    (buildPhysicalCertNames D cert data).val e = some (cert.certIdx (edgeProjIdx D e he)) := by
  have h := scatterArray_member data.original (fun j => some (cert.certIdx j))
    (List.finRange (projectedPivotGraph D).M) (fun _ => none) (List.nodup_finRange _) data.original_injective
    (edgeProjIdx D e he) (List.mem_finRange _)
  rw [data.original_eq,projOrigEdge_edgeProjIdx] at h
  exact h

theorem buildPhysicalCertNames_intraowner (data : InterownerEdgeArray D) (e : Fin G.m)
    (he : D.owner (G.u e) = D.owner (G.v e)) : (buildPhysicalCertNames D cert data).val e = none := by
  apply scatterArray_outside
  intro j hj heq
  have h := projOrigEdge_interowner D j
  rw [← data.original_eq,← heq] at h
  exact h he

theorem buildPhysicalCertNames_cost (data : InterownerEdgeArray D) :
    (buildPhysicalCertNames D cert data).cost = G.m + 3 * (projectedPivotGraph D).M := by
  simp only [buildPhysicalCertNames,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,scatterArray_cost,List.length_finRange]
end SSSP.Auxiliary
