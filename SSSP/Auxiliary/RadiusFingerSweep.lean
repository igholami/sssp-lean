import SSSP.Auxiliary.RadiusTraversal
import SSSP.Auxiliary.ScaledRadiusClassification

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (data : GraphPieceRuntime D cert) (run : RadiusTraversal data.components)

noncomputable def radiusFingerStep (jump : ℕ) (v : Fin (auxGraph D cert).n)
 (cache : Fin (auxGraph D cert).n → ℕ × ℕ) : Comp (Fin (auxGraph D cert).n → ℕ × ℕ) :=
 Comp.bind (Comp.emit .wordCmp
  (⟨decide (v ≠ auxRoot D cert),rfl⟩ : {p : Bool // p = decide (v ≠ auxRoot D cert)})) fun test =>
 Comp.bind (Comp.emit .branch test) fun test =>
 if h : test.val = true then
  have hv : v ≠ auxRoot D cert := of_decide_eq_true (test.property.symm.trans h)
  Comp.bind (Comp.emit .arrayRead (run.forest.parent v)) fun parent =>
  Comp.bind (match parent with
    | none => Comp.pure 2
    | some p => Comp.emit .arrayRead (cache p).1) fun finger =>
  Comp.bind (Comp.emit .arrayRead (data.grids.vertexGrid data.components v hv)) fun grid =>
  Comp.bind (Comp.emitN .arrayRead 2 (data.scaled.lower v,data.scaled.upper v)) fun radii =>
  Comp.bind (classifyScaledRadius D cert v grid radii.1 radii.2 finger jump) fun result =>
  Comp.emit .arrayWrite (Function.update cache v result)
 else Comp.emit .arrayWrite (Function.update cache v (0,0))

noncomputable def radiusFingerTarget (v : Fin (auxGraph D cert).n) : ℕ × ℕ :=
 if v = auxRoot D cert then (0,0) else (qIdx D cert v,uIdx D cert v)

theorem radiusFingerStep_other (jump : ℕ) (v z : Fin (auxGraph D cert).n)
 (cache : Fin (auxGraph D cert).n → ℕ × ℕ) (hz : z ≠ v) :
 (radiusFingerStep data run jump v cache).val z = cache z := by
 by_cases hv : v = auxRoot D cert
 · subst v
   simp [radiusFingerStep,Comp.bind_val',Comp.emit_val,Function.update_of_ne hz]
 · have hh : decide (v ≠ auxRoot D cert) = true := decide_eq_true hv
   simp only [radiusFingerStep,Comp.bind_val',Comp.emit_val,hh,↓reduceDIte]
   cases hp : run.forest.parent v <;>
     simp only [Comp.bind_val',Comp.emit_val,Comp.emitN_val,Comp.pure_val,Function.update_of_ne hz]

theorem radiusFingerStep_correct (jump : ℕ)
 (hj : jump = Nat.clog 2 (16 * D.h + 2))
 (v : Fin (auxGraph D cert).n) (cache : Fin (auxGraph D cert).n → ℕ × ℕ)
 (hc : ∀ p,run.forest.parent v = some p → cache p = radiusFingerTarget (D := D) (cert := cert) p) :
 (radiusFingerStep data run jump v cache).val v = radiusFingerTarget (D := D) (cert := cert) v := by
 by_cases hv : v = auxRoot D cert
 · subst v
   simp [radiusFingerStep,radiusFingerTarget,Comp.bind_val',Comp.emit_val]
 · have hn : v ≠ auxRoot D cert := hv
   have hh : decide (v ≠ auxRoot D cert) = true := decide_eq_true hn
   simp only [radiusFingerStep,Comp.bind_val',Comp.emit_val,hh,↓reduceDIte,Comp.emitN_val,
     Function.update_self]
   let grid := data.grids.vertexGrid data.components v hn
   have hr := (data.scaled.lower_spec v).trans (data.lower_spec v)
   have hR := (data.scaled.upper_spec v).trans (data.upper_spec v)
   cases hp : run.forest.parent v with
   | none =>
     have hs := run.root_minimum data.components v hp
     have hq : qIdx D cert v = 2 := hs.resolve_left hn
     have result := classifyScaledRadius_correct D cert v v hn hn rfl
       (rangesOverlap_refl D cert v) grid (data.scaled.lower v) (data.scaled.upper v)
       hr hR 2 jump hq.symm hj
     simpa only [Comp.emit_val,Comp.pure_val,radiusFingerTarget,if_neg hn] using result
   | some p =>
     have he := run.parent_edge data.components v p hp
     have hover := run.parent_overlap data.components v p hp
     obtain ⟨e,he,hedge⟩ := he
     have hm : e ∈ graphPieceEdgeSet D cert := by
       rw [← data.components.edges_spec]; exact List.mem_toFinset.mpr he
     have hsame : graphPieceRep D cert p = graphPieceRep D cert v := by
       have h := (data.components.components.same_iff p v).mpr (reachableIn_of_edge
         (List.mem_toFinset.mpr he) hedge)
       exact (congrFun data.components.representative_spec p).symm.trans
         (h.trans (congrFun data.components.representative_spec v))
     have hf : (cache p).1 = qIdx D cert p := by
       rw [hc p hp]; simp only [radiusFingerTarget,if_neg hover.1]
     have result := classifyScaledRadius_correct D cert p v hover.1 hn hsame hover.2.2
       grid (data.scaled.lower v) (data.scaled.upper v) hr hR (cache p).1 jump hf hj
     simpa only [Comp.emit_val,Comp.pure_val,radiusFingerTarget,if_neg hn] using result

noncomputable def radiusFingerLoop (jump : ℕ) : List (Fin (auxGraph D cert).n) →
 (Fin (auxGraph D cert).n → ℕ × ℕ) → Comp (Fin (auxGraph D cert).n → ℕ × ℕ)
 | [],cache => Comp.pure cache
 | v::vs,cache => Comp.bind (radiusFingerStep data run jump v cache) fun next =>
     radiusFingerLoop jump vs next

theorem radiusFingerLoop_correct (jump : ℕ) (hj : jump = Nat.clog 2 (16 * D.h + 2))
 (rank : Fin (auxGraph D cert).n → ℕ)
 (hrank : ∀ v p,run.forest.parent v = some p → rank p < rank v)
 (vs : List (Fin (auxGraph D cert).n)) (hsorted : vs.Pairwise fun u v => rank u < rank v)
 (cache : Fin (auxGraph D cert).n → ℕ × ℕ)
 (hi : ∀v,v ∉ vs → cache v = radiusFingerTarget (D := D) (cert := cert) v) :
 (radiusFingerLoop data run jump vs cache).val = radiusFingerTarget (D := D) (cert := cert) := by
 induction vs generalizing cache with
 | nil => funext v; exact hi v (by simp)
 | cons v vs ih =>
   obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsorted
   have hparent : ∀p,run.forest.parent v = some p → cache p = radiusFingerTarget (D := D) (cert := cert) p := by
     intro p hp
     apply hi
     intro hh
     have hl := hrank v p hp
     rcases List.mem_cons.mp hh with rfl | hh
     · omega
     · have := hhead p hh; omega
   have hv := radiusFingerStep_correct data run jump hj v cache hparent
   simp only [radiusFingerLoop,Comp.bind_val']
   apply ih htail
   intro z hz
   by_cases hzv : z = v
   · subst z; exact hv
   · rw [radiusFingerStep_other data run jump v z cache hzv]
     exact hi z (by simp [hzv,hz])

noncomputable def buildRadiusFingerCache (jump : ℕ) :
 Comp (Fin (auxGraph D cert).n → ℕ × ℕ) :=
 Comp.bind (Comp.emitN .arrayWrite (2 * (auxGraph D cert).n) (fun _ => (0,0))) fun initial =>
 radiusFingerLoop data run jump run.order.vertices initial

theorem buildRadiusFingerCache_correct (jump : ℕ) (hj : jump = Nat.clog 2 (16 * D.h + 2)) :
 (buildRadiusFingerCache data run jump).val = radiusFingerTarget (D := D) (cert := cert) := by
 have hnd := run.order.perm.symm.nodup (List.nodup_finRange (auxGraph D cert).n)
 have hsort : run.order.vertices.Pairwise fun u v => run.order.vertices.idxOf u < run.order.vertices.idxOf v := by
   apply List.pairwise_iff_getElem.mpr
   intro i j hi hj hij
   simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
 change (radiusFingerLoop data run jump run.order.vertices (fun _ => (0,0))).val = _
 apply radiusFingerLoop_correct data run jump hj (fun v => run.order.vertices.idxOf v)
   run.order.before _ hsort
 intro v hv
 exact False.elim (hv (run.order.perm.mem_iff.mpr (List.mem_finRange v)))

def radiusFingerCharge (jump : ℕ) : ℕ :=
 48 + 23 * (Nat.clog 2 (2 * (jump + 2) + 2) + 1) +
 23 * (Nat.clog 2 (2 * (jump + 8) + 2) + 1)

theorem radiusFingerStep_cost (jump : ℕ) (v : Fin (auxGraph D cert).n)
 (cache : Fin (auxGraph D cert).n → ℕ × ℕ) :
 (radiusFingerStep data run jump v cache).cost ≤ radiusFingerCharge jump := by
 by_cases hv : v = auxRoot D cert
 · subst v
   simp [radiusFingerStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,radiusFingerCharge]
   omega
 · have hh : decide (v ≠ auxRoot D cert) = true := decide_eq_true hv
   simp only [radiusFingerStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hh,↓reduceDIte,
     Comp.emitN_cost,Comp.emitN_val]
   let grid := data.grids.vertexGrid data.components v hv
   cases hp : run.forest.parent v with
   | none =>
     have hc := classifyScaledRadius_cost D cert v grid (data.scaled.lower v) (data.scaled.upper v) 2 jump
     simp only [Comp.pure_cost,Comp.pure_val,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
     dsimp only [grid] at hc
     unfold radiusFingerCharge
     omega
   | some p =>
     have hc := classifyScaledRadius_cost D cert v grid (data.scaled.lower v) (data.scaled.upper v) (cache p).1 jump
     simp only [Comp.emit_cost,Comp.emit_val,Comp.bind_cost']
     dsimp only [grid] at hc
     unfold radiusFingerCharge
     omega

theorem radiusFingerLoop_cost (jump : ℕ) (vs : List (Fin (auxGraph D cert).n))
 (cache : Fin (auxGraph D cert).n → ℕ × ℕ) :
 (radiusFingerLoop data run jump vs cache).cost ≤ radiusFingerCharge jump * vs.length := by
 induction vs generalizing cache with
 | nil => simp [radiusFingerLoop]
 | cons v vs ih =>
   have hs := radiusFingerStep_cost data run jump v cache
   have ht := ih (radiusFingerStep data run jump v cache).val
   simp only [radiusFingerLoop,Comp.bind_cost',List.length_cons]
   simp only [Nat.mul_add,Nat.mul_one]
   omega

theorem buildRadiusFingerCache_cost (jump : ℕ) :
 (buildRadiusFingerCache data run jump).cost ≤
 (2 + radiusFingerCharge jump) * (auxGraph D cert).n := by
 have hc := radiusFingerLoop_cost data run jump run.order.vertices (fun _ => (0,0))
 have hl := run.order.perm.length_eq
 rw [List.length_finRange] at hl
 change run.order.vertices.length = (auxGraph D cert).n at hl
 have hc' := hc.trans_eq (congrArg (fun k => radiusFingerCharge jump * k) hl)
 simp only [buildRadiusFingerCache,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val,Nat.add_mul]
 omega

end SSSP.Auxiliary
