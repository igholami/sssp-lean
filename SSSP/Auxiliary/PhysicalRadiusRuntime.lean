import SSSP.Auxiliary.PhysicalRadiusFingerSweep
import SSSP.Primitives.WordClog
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def physicalRadiusSearchJump (h : ℕ) : Comp ℕ :=
 Comp.bind (Comp.emit .wordAdd (h+h)) fun a =>
 Comp.bind (Comp.emit .wordAdd (a+a)) fun a =>
 Comp.bind (Comp.emit .wordAdd (a+a)) fun a =>
 Comp.bind (Comp.emit .wordAdd (a+a)) fun a =>
 Comp.bind (Comp.emit .wordAdd (a+2)) wordClog

theorem physicalRadiusSearchJump_correct (h : ℕ) :
 (physicalRadiusSearchJump h).val = Nat.clog 2 (16*h+2) := by
 simp only [physicalRadiusSearchJump,Comp.bind_val',Comp.emit_val,wordClog_correct]
 congr 2 <;> omega

theorem physicalRadiusSearchJump_cost (h : ℕ) :
 (physicalRadiusSearchJump h).cost ≤ 8 * Nat.clog 2 (16*h+2)+9 := by
 have hc := wordClog_cost (16*h+2)
 have he : h+h+(h+h)+(h+h+(h+h))+(h+h+(h+h)+(h+h+(h+h)))+2=16*h+2 := by omega
 simp only [physicalRadiusSearchJump,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,he]
 omega

structure PhysicalRadiusRuntime (data : PhysicalGraphPieceRuntime D cert) where
 traversal : RadiusTraversal data.components
 indices : Fin (auxGraph D cert).n → ℕ × ℕ
 indices_spec : indices = physicalRadiusFingerTarget (D := D) (cert := cert)

noncomputable def buildPhysicalRadiusRuntime (data : PhysicalGraphPieceRuntime D cert) :
 Comp (PhysicalRadiusRuntime data) :=
 Comp.bind (buildRadiusTraversal data.components data.ranges) fun traversal =>
 let jumpRun := physicalRadiusSearchJump D.h
 Comp.bind (⟨⟨jumpRun.val,physicalRadiusSearchJump_correct D.h⟩,jumpRun.trace⟩ :
   Comp {j : ℕ // j=Nat.clog 2 (16*D.h+2)}) fun jump =>
 let indices := buildPhysicalRadiusFingerCache data traversal jump.val
 {val := ⟨traversal,indices.val,buildPhysicalRadiusFingerCache_correct data traversal jump.val jump.property⟩,
  trace := indices.trace}

variable (data : PhysicalGraphPieceRuntime D cert) (run : PhysicalRadiusRuntime data)

theorem PhysicalRadiusRuntime.indices_nonroot (v : Fin (auxGraph D cert).n)
 (hv : v ≠ auxRoot D cert) : run.indices v = (qIdx D cert v,uIdx D cert v) := by
 rw [run.indices_spec]
 exact if_neg hv

structure PhysicalRadiusGridValues (v : Fin (auxGraph D cert).n) where
 width : ℝ
 upper : ℝ
 width_spec : v ≠ auxRoot D cert → width = qVal D cert v
 upper_spec : v ≠ auxRoot D cert → upper = uVal D cert v

noncomputable def readPhysicalRadiusGridValues (v : Fin (auxGraph D cert).n) :
 Comp (PhysicalRadiusGridValues (D := D) (cert := cert) v) :=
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
   (⟨(grid.lookup wi,grid.lookup ui),rfl⟩ : {values : ℝ × ℝ //
     values=(grid.lookup wi,grid.lookup ui)})) fun values =>
  Comp.pure ⟨values.val.1,values.val.2,
   by
     intro _
     calc
      values.val.1=grid.lookup wi := congrArg Prod.fst values.property
      _=gridVal D cert (graphPieceRep D cert v) wi.val := grid.lookup_eq wi
      _=qVal D cert v := by simp only [wi,idx.property]; rfl,
   by
     intro _
     calc
      values.val.2=grid.lookup ui := congrArg Prod.snd values.property
      _=gridVal D cert (graphPieceRep D cert v) ui.val := grid.lookup_eq ui
      _=uVal D cert v := by simp only [ui,idx.property]; rfl⟩
 else Comp.bind (Comp.emit .realZero (0:ℝ)) fun zero =>
  Comp.pure ⟨zero,zero,by intro hv; rw [test.property] at h; simp [hv] at h,by intro hv; rw [test.property] at h; simp [hv] at h⟩

theorem buildPhysicalRadiusRuntime_cost (data : PhysicalGraphPieceRuntime D cert) :
 (buildPhysicalRadiusRuntime data).cost ≤
 (45 + physicalRadiusFingerCharge (Nat.clog 2 (16*D.h+2))) * (auxGraph D cert).n +
 27 * data.components.edges.length + 8 * Nat.clog 2 (16*D.h+2) + 10 := by
 let traversal := (buildRadiusTraversal data.components data.ranges).val
 have ht := buildRadiusTraversal_cost data.components data.ranges
 have hj := physicalRadiusSearchJump_cost D.h
 have hi := buildPhysicalRadiusFingerCache_cost data traversal (physicalRadiusSearchJump D.h).val
 rw [physicalRadiusSearchJump_correct] at hi
 unfold buildPhysicalRadiusRuntime
 simp only [Comp.bind_cost']
 change (buildRadiusTraversal data.components data.ranges).cost +
   ((physicalRadiusSearchJump D.h).cost + (buildPhysicalRadiusFingerCache data traversal (physicalRadiusSearchJump D.h).val).cost) ≤ _
 have he := physicalRadiusSearchJump_correct D.h
 rw [he]
 simp only [Nat.add_mul] at hi ⊢
 omega

theorem readPhysicalRadiusGridValues_cost (v : Fin (auxGraph D cert).n) :
 (readPhysicalRadiusGridValues data run v).cost ≤ 6 := by
 by_cases hv : v = auxRoot D cert
 · subst v
   simp [readPhysicalRadiusGridValues,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]
 · have hh : decide (v ≠ auxRoot D cert) = true := decide_eq_true hv
   simp only [readPhysicalRadiusGridValues,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hh,↓reduceDIte,
     Comp.emitN_cost,Comp.emitN_val,Comp.pure_cost]
   omega

noncomputable def buildPhysicalRadiusValues : List (Fin (auxGraph D cert).n) →
 Comp ((v : Fin (auxGraph D cert).n) → Option (PhysicalRadiusGridValues (D := D) (cert := cert) v))
 | [] => Comp.emitN .arrayWrite (auxGraph D cert).n (fun _ => none)
 | v::vs => Comp.bind (buildPhysicalRadiusValues vs) fun cache =>
   Comp.bind (readPhysicalRadiusGridValues data run v) fun values =>
   Comp.emit .arrayWrite (Function.update cache v (some values))

theorem buildPhysicalRadiusValues_present (vs : List (Fin (auxGraph D cert).n))
 (v : Fin (auxGraph D cert).n) (hv : v ∈ vs) :
 ((buildPhysicalRadiusValues data run vs).val v).isSome := by
 induction vs with
 | nil => simp at hv
 | cons w ws ih =>
   simp only [buildPhysicalRadiusValues,Comp.bind_val',Comp.emit_val]
   by_cases he : v = w
   · subst v; simp only [Function.update_self,Option.isSome_some]
   · rw [Function.update_of_ne he]
     exact ih (List.mem_of_ne_of_mem he hv)

theorem buildPhysicalRadiusValues_cost (vs : List (Fin (auxGraph D cert).n)) :
 (buildPhysicalRadiusValues data run vs).cost ≤ (auxGraph D cert).n + 7*vs.length := by
 induction vs with
 | nil => simp [buildPhysicalRadiusValues]
 | cons v vs ih =>
   have hr := readPhysicalRadiusGridValues_cost data run v
   simp only [buildPhysicalRadiusValues,Comp.bind_cost',Comp.emit_cost,List.length_cons]
   omega

structure PhysicalRadiusValueCache where
 entries : (v : Fin (auxGraph D cert).n) → Option (PhysicalRadiusGridValues (D := D) (cert := cert) v)
 present : ∀v,(entries v).isSome

noncomputable def buildPhysicalRadiusValueCache : Comp (PhysicalRadiusValueCache (D := D) (cert := cert)) :=
 let values := buildPhysicalRadiusValues data run (List.finRange (auxGraph D cert).n)
 {val := ⟨values.val,fun v=>buildPhysicalRadiusValues_present data run _ v (List.mem_finRange v)⟩,
  trace := values.trace}

theorem buildPhysicalRadiusValueCache_cost : (buildPhysicalRadiusValueCache data run).cost ≤ 8*(auxGraph D cert).n := by
 have hc := buildPhysicalRadiusValues_cost data run (List.finRange (auxGraph D cert).n)
 simp only [List.length_finRange] at hc
 change (buildPhysicalRadiusValues data run (List.finRange (auxGraph D cert).n)).cost ≤ _
 omega

noncomputable def PhysicalRadiusValueCache.lookup (cache : PhysicalRadiusValueCache (D := D) (cert := cert))
 (v : Fin (auxGraph D cert).n) : PhysicalRadiusGridValues (D := D) (cert := cert) v :=
 (cache.entries v).get (cache.present v)

end SSSP.Auxiliary
