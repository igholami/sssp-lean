import SSSP.Primitives.IndexMembership
import Mathlib.Data.Fintype.Basic
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
variable {m : ℕ}

def mapEdgeOrigins {k : ℕ} (original : Fin k → Fin m) : List (Fin k) → Comp (List (Fin m))
 | [] => Comp.pure []
 | e::es => Comp.bind (mapEdgeOrigins original es) fun tail =>
   Comp.bind (Comp.emit .arrayRead (original e)) fun edge => Comp.emit .arrayWrite (edge::tail)

@[simp] theorem mapEdgeOrigins_val {k : ℕ} (original : Fin k → Fin m) (es : List (Fin k)) :
 (mapEdgeOrigins original es).val=es.map original := by
 induction es with
 | nil => rfl
 | cons e es ih => simp [mapEdgeOrigins,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem mapEdgeOrigins_cost {k : ℕ} (original : Fin k → Fin m) (es : List (Fin k)) :
 (mapEdgeOrigins original es).cost=2*es.length := by
 induction es with
 | nil => rfl
 | cons e es ih => simp [mapEdgeOrigins,Comp.bind_cost',Comp.emit_cost,ih]; omega

def markSelectedLists : List (List (Fin m)) → (Fin m → Bool) → Comp (Fin m → Bool)
 | [],flags => Comp.pure flags
 | es::rest,flags => Comp.bind (markIndexList es flags) (markSelectedLists rest)

@[simp] theorem markSelectedLists_val (lists : List (List (Fin m))) (flags : Fin m → Bool) (e : Fin m) :
 (markSelectedLists lists flags).val e=true ↔ e∈lists.flatten ∨ flags e=true := by
 induction lists generalizing flags with
 | nil => simp [markSelectedLists]
 | cons es rest ih =>
   simp only [markSelectedLists,Comp.bind_val',ih,markIndexList_val,List.flatten_cons,List.mem_append]
   tauto

@[simp] theorem markSelectedLists_cost (lists : List (List (Fin m))) (flags : Fin m → Bool) :
 (markSelectedLists lists flags).cost=(lists.map List.length).sum := by
 induction lists generalizing flags with
 | nil => rfl
 | cons es rest ih => simp [markSelectedLists,Comp.bind_cost',ih]

def collectSelectedFlags (flags : Fin m → Bool) : List (Fin m) → Comp (List (Fin m))
 | [] => Comp.pure []
 | e::es => Comp.bind (Comp.emit .arrayRead (flags e)) fun keep =>
   Comp.bind (Comp.emit .branch keep) fun keep =>
   Comp.bind (collectSelectedFlags flags es) fun tail =>
     if keep then Comp.emit .arrayWrite (e::tail) else Comp.pure tail

@[simp] theorem collectSelectedFlags_val (flags : Fin m → Bool) (es : List (Fin m)) :
 (collectSelectedFlags flags es).val=es.filter flags := by
 induction es with
 | nil => rfl
 | cons e es ih =>
   simp only [collectSelectedFlags,Comp.bind_val',Comp.emit_val,ih,List.filter_cons]
   cases flags e <;> rfl

theorem collectSelectedFlags_cost (flags : Fin m → Bool) (es : List (Fin m)) :
 (collectSelectedFlags flags es).cost≤3*es.length := by
 induction es with
 | nil => simp [collectSelectedFlags]
 | cons e es ih =>
   simp only [collectSelectedFlags,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
   cases h : flags e <;> simp only [h,Bool.false_eq_true,↓reduceIte,Comp.emit_cost,Comp.pure_cost] <;> omega

structure SelectedEdgeLists (lists : List (List (Fin m))) where
 ids : List (Fin m)
 nodup : ids.Nodup
 member : ∀e,e∈ids ↔ e∈lists.flatten
 flags : Fin m → Bool
 flag_member : ∀e,flags e=true ↔ e∈lists.flatten

noncomputable def buildSelectedEdgeLists (lists : List (List (Fin m))) : Comp (SelectedEdgeLists lists) :=
 Comp.bind (Comp.emitN .arrayWrite m
   (⟨(fun _=>false),rfl⟩ : {out : Fin m → Bool // out=(fun _=>false)})) fun initial =>
 let marked := markSelectedLists lists initial.val
 let flags : {out : Fin m → Bool // ∀e,out e=true ↔ e∈lists.flatten ∨ initial.val e=true} :=
   ⟨marked.val,markSelectedLists_val lists initial⟩
 -- The initial table is supplied by the traced zero-fill above.
 let actualFlags := marked.val
 have hf : ∀e,actualFlags e=true ↔ e∈lists.flatten := by
   intro e
   simpa only [actualFlags,marked,initial.property,Bool.false_eq_true,or_false] using markSelectedLists_val lists initial.val e
 let collected := collectSelectedFlags actualFlags (List.finRange m)
 have hn : collected.val.Nodup := by rw [collectSelectedFlags_val]; exact (List.nodup_finRange _).filter _
 {val := {
   ids := collected.val
   nodup := hn
   member := by
     intro e
     rw [collectSelectedFlags_val,List.mem_filter]
     simp only [List.mem_finRange,true_and]
     exact hf e
   flags := actualFlags
   flag_member := hf
 },trace := marked.trace++collected.trace}

theorem buildSelectedEdgeLists_cost (lists : List (List (Fin m))) :
 (buildSelectedEdgeLists lists).cost≤4*m+(lists.map List.length).sum := by
 have hc : ∀flags : Fin m → Bool,(collectSelectedFlags flags (List.finRange m)).cost≤3*m := by
   intro flags; simpa only [List.length_finRange] using collectSelectedFlags_cost flags (List.finRange m)
 unfold buildSelectedEdgeLists
 rw [Comp.bind_cost']
 simp only [Comp.emitN_cost]
 change m+((markSelectedLists lists _).trace++(collectSelectedFlags _ (List.finRange m)).trace).length≤_
 rw [List.length_append]
 change m+((markSelectedLists lists (fun _=>false)).cost+
   (collectSelectedFlags (markSelectedLists lists (fun _=>false)).val (List.finRange m)).cost)≤_
 rw [markSelectedLists_cost]
 have h := hc (markSelectedLists lists (fun _=>false)).val
 omega

end SSSP.Primitives

