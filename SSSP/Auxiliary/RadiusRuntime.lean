import SSSP.Auxiliary.RadiusFingerSweep
import SSSP.Primitives.WordClog
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def radiusSearchJump (h : ℕ) : Comp ℕ :=
 Comp.bind (Comp.emit .wordAdd (h+h)) fun a =>
 Comp.bind (Comp.emit .wordAdd (a+a)) fun a =>
 Comp.bind (Comp.emit .wordAdd (a+a)) fun a =>
 Comp.bind (Comp.emit .wordAdd (a+a)) fun a =>
 Comp.bind (Comp.emit .wordAdd (a+2)) wordClog

theorem radiusSearchJump_correct (h : ℕ) :
 (radiusSearchJump h).val = Nat.clog 2 (16*h+2) := by
 simp only [radiusSearchJump,Comp.bind_val',Comp.emit_val,wordClog_correct]
 congr 2 <;> omega

theorem radiusSearchJump_cost (h : ℕ) :
 (radiusSearchJump h).cost ≤ 8 * Nat.clog 2 (16*h+2)+9 := by
 have hc := wordClog_cost (16*h+2)
 have he : h+h+(h+h)+(h+h+(h+h))+(h+h+(h+h)+(h+h+(h+h)))+2=16*h+2 := by omega
 simp only [radiusSearchJump,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,he]
 omega

structure RadiusRuntime (data : GraphPieceRuntime D cert) where
 traversal : RadiusTraversal data.components
 indices : Fin (auxGraph D cert).n → ℕ × ℕ
 indices_spec : indices = radiusFingerTarget (D := D) (cert := cert)

noncomputable def buildRadiusRuntime (data : GraphPieceRuntime D cert) :
 Comp (RadiusRuntime data) :=
 Comp.bind (buildRadiusTraversal data.components data.ranges) fun traversal =>
 let jumpRun := radiusSearchJump D.h
 Comp.bind (⟨⟨jumpRun.val,radiusSearchJump_correct D.h⟩,jumpRun.trace⟩ :
   Comp {j : ℕ // j=Nat.clog 2 (16*D.h+2)}) fun jump =>
 let indices := buildRadiusFingerCache data traversal jump.val
 {val := ⟨traversal,indices.val,buildRadiusFingerCache_correct data traversal jump.val jump.property⟩,
  trace := indices.trace}

variable (data : GraphPieceRuntime D cert) (run : RadiusRuntime data)

theorem RadiusRuntime.indices_nonroot (v : Fin (auxGraph D cert).n)
 (hv : v ≠ auxRoot D cert) : run.indices v = (qIdx D cert v,uIdx D cert v) := by
 rw [run.indices_spec]
 exact if_neg hv

structure RadiusGridValues (v : Fin (auxGraph D cert).n) where
 width : DyadicRegister 7
 upper : DyadicRegister 7
 width_spec : v ≠ auxRoot D cert → width.denote = qVal D cert v
 upper_spec : v ≠ auxRoot D cert → upper.denote = uVal D cert v

noncomputable def readRadiusGridValues (v : Fin (auxGraph D cert).n) :
 Comp (RadiusGridValues (D := D) (cert := cert) v) :=
 Comp.bind (Comp.emit .wordCmp
   (⟨decide (v ≠ auxRoot D cert),rfl⟩ : {p : Bool // p = decide (v ≠ auxRoot D cert)})) fun test =>
 Comp.bind (Comp.emit .branch test) fun test =>
 if h : test.val = true then
  have hv : v ≠ auxRoot D cert := of_decide_eq_true (test.property.symm.trans h)
  Comp.bind (Comp.emit .arrayRead (data.grids.vertexGrid data.components v hv)) fun grid =>
  Comp.bind (Comp.emit .arrayRead
    (⟨run.indices v,run.indices_nonroot data v hv⟩ : {p : ℕ×ℕ // p=(qIdx D cert v,uIdx D cert v)})) fun idx =>
  have hq : idx.val.1 < grid.entries.size := by
    rw [idx.property,grid.size_eq]
    have hqu := qIdx_add_five_lt_uIdx D cert hv
    have hu := uIdx_lt_gridLen D cert hv
    omega
  have hu : idx.val.2 < grid.entries.size := by
    rw [idx.property,grid.size_eq]; exact uIdx_lt_gridLen D cert hv
  let wi := (⟨idx.val.1,hq⟩ : Fin grid.entries.size)
  let ui := (⟨idx.val.2,hu⟩ : Fin grid.entries.size)
  Comp.bind (Comp.emitN .arrayRead 2
   (⟨(grid.lookup wi,grid.lookup ui),rfl⟩ : {values : DyadicRegister 7 × DyadicRegister 7 //
     values=(grid.lookup wi,grid.lookup ui)})) fun values =>
  Comp.pure ⟨values.val.1,values.val.2,
   by intro _; rw [values.property,grid.lookup_denote]; simp only [wi,idx.property]; rfl,
   by intro _; rw [values.property,grid.lookup_denote]; simp only [ui,idx.property]; rfl⟩
 else Comp.bind (Comp.emit .realZero (0:ℝ)) fun zero =>
  Comp.pure ⟨⟨zero⟩,⟨zero⟩,by intro hv; rw [test.property] at h; simp [hv] at h,by intro hv; rw [test.property] at h; simp [hv] at h⟩

theorem buildRadiusRuntime_cost (data : GraphPieceRuntime D cert) :
 (buildRadiusRuntime data).cost ≤
 (45 + radiusFingerCharge (Nat.clog 2 (16*D.h+2))) * (auxGraph D cert).n +
 27 * data.components.edges.length + 8 * Nat.clog 2 (16*D.h+2) + 10 := by
 let traversal := (buildRadiusTraversal data.components data.ranges).val
 have ht := buildRadiusTraversal_cost data.components data.ranges
 have hj := radiusSearchJump_cost D.h
 have hi := buildRadiusFingerCache_cost data traversal (radiusSearchJump D.h).val
 rw [radiusSearchJump_correct] at hi
 unfold buildRadiusRuntime
 simp only [Comp.bind_cost']
 change (buildRadiusTraversal data.components data.ranges).cost +
   ((radiusSearchJump D.h).cost + (buildRadiusFingerCache data traversal (radiusSearchJump D.h).val).cost) ≤ _
 have he := radiusSearchJump_correct D.h
 rw [he]
 simp only [Nat.add_mul] at hi ⊢
 omega

theorem readRadiusGridValues_cost (v : Fin (auxGraph D cert).n) :
 (readRadiusGridValues data run v).cost ≤ 6 := by
 by_cases hv : v = auxRoot D cert
 · subst v
   simp [readRadiusGridValues,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]
 · have hh : decide (v ≠ auxRoot D cert) = true := decide_eq_true hv
   simp only [readRadiusGridValues,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hh,↓reduceDIte,
     Comp.emitN_cost,Comp.emitN_val,Comp.pure_cost]
   omega

noncomputable def buildRadiusValues : List (Fin (auxGraph D cert).n) →
 Comp ((v : Fin (auxGraph D cert).n) → Option (RadiusGridValues (D := D) (cert := cert) v))
 | [] => Comp.emitN .arrayWrite (auxGraph D cert).n (fun _ => none)
 | v::vs => Comp.bind (buildRadiusValues vs) fun cache =>
   Comp.bind (readRadiusGridValues data run v) fun values =>
   Comp.emit .arrayWrite (Function.update cache v (some values))

theorem buildRadiusValues_present (vs : List (Fin (auxGraph D cert).n))
 (v : Fin (auxGraph D cert).n) (hv : v ∈ vs) :
 ((buildRadiusValues data run vs).val v).isSome := by
 induction vs with
 | nil => simp at hv
 | cons w ws ih =>
   simp only [buildRadiusValues,Comp.bind_val',Comp.emit_val]
   by_cases he : v = w
   · subst v; simp only [Function.update_self,Option.isSome_some]
   · rw [Function.update_of_ne he]
     exact ih (List.mem_of_ne_of_mem he hv)

theorem buildRadiusValues_cost (vs : List (Fin (auxGraph D cert).n)) :
 (buildRadiusValues data run vs).cost ≤ (auxGraph D cert).n + 7*vs.length := by
 induction vs with
 | nil => simp [buildRadiusValues]
 | cons v vs ih =>
   have hr := readRadiusGridValues_cost data run v
   simp only [buildRadiusValues,Comp.bind_cost',Comp.emit_cost,List.length_cons]
   omega

structure RadiusValueCache where
 entries : (v : Fin (auxGraph D cert).n) → Option (RadiusGridValues (D := D) (cert := cert) v)
 present : ∀v,(entries v).isSome

noncomputable def buildRadiusValueCache : Comp (RadiusValueCache (D := D) (cert := cert)) :=
 let values := buildRadiusValues data run (List.finRange (auxGraph D cert).n)
 {val := ⟨values.val,fun v=>buildRadiusValues_present data run _ v (List.mem_finRange v)⟩,
  trace := values.trace}

theorem buildRadiusValueCache_cost : (buildRadiusValueCache data run).cost ≤ 8*(auxGraph D cert).n := by
 have hc := buildRadiusValues_cost data run (List.finRange (auxGraph D cert).n)
 simp only [List.length_finRange] at hc
 change (buildRadiusValues data run (List.finRange (auxGraph D cert).n)).cost ≤ _
 omega

noncomputable def RadiusValueCache.lookup (cache : RadiusValueCache (D := D) (cert := cert))
 (v : Fin (auxGraph D cert).n) : RadiusGridValues (D := D) (cert := cert) v :=
 (cache.entries v).get (cache.present v)

end SSSP.Auxiliary
