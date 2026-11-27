import SSSP.Model.CostModel
import Mathlib.Data.Fintype.Basic
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

variable {V : Type} [DecidableEq V] {A : ℕ}
 (atom : V → Fin A) (localSize stateSize : Fin A → ℕ)
 (position : ∀v,Fin (localSize (atom v)))
 (entry : ∀a,Fin (localSize a) → Fin (stateSize a))
 (readAtom : ∀v,Comp {a : Fin A // a=atom v})
 (readPosition : ∀v,Comp {i : Fin (localSize (atom v)) // i=position v})

noncomputable def readNativeEntry (v : V) :
 Comp {native : Fin (stateSize (atom v)) // native=entry (atom v) (position v)} :=
 Comp.bind (readAtom v) fun a =>
 Comp.bind (readPosition v) fun i =>
 let localIndex : Fin (localSize a.val) := a.property.symm ▸ i.val
 Comp.bind (Comp.emit .arrayRead
   (⟨entry a.val localIndex,rfl⟩ : {out : Fin (stateSize a.val) // out=entry a.val localIndex})) fun native =>
 Comp.pure ⟨a.property ▸ native.val,by
   rcases a with ⟨a,ha⟩
   cases ha
   simpa only [native.property,localIndex,i.property]⟩

theorem readNativeEntry_cost (v : V) :
 (readNativeEntry atom localSize stateSize position entry readAtom readPosition v).cost =
 (readAtom v).cost+(readPosition v).cost+1 := by
 unfold readNativeEntry
 rw [Comp.bind_cost',Comp.bind_cost']
 simp only [Comp.bind_cost',Comp.emit_cost,Comp.pure_cost]
 omega

noncomputable def cacheNativeEntries : List V →
 ((v : V) → Option (Fin (stateSize (atom v)))) →
 Comp ((v : V) → Option (Fin (stateSize (atom v))))
 | [],cache => Comp.pure cache
 | v::vs,cache =>
   Comp.bind (readNativeEntry atom localSize stateSize position entry readAtom readPosition v) fun native =>
   Comp.bind (Comp.emit .arrayWrite (Function.update cache v (some native.val))) fun next =>
     cacheNativeEntries vs next

theorem cacheNativeEntries_correct (vs : List V)
 (cache : (v : V) → Option (Fin (stateSize (atom v)))) :
 ∀v,v∈vs → (cacheNativeEntries atom localSize stateSize position entry readAtom readPosition vs cache).val v=
 some (entry (atom v) (position v)) := by
 induction vs generalizing cache with
 | nil => simp
 | cons x xs ih =>
   intro v hv
   simp only [cacheNativeEntries,Comp.bind_val',Comp.emit_val]
   by_cases hm : v∈xs
   · exact ih _ v hm
   · have hvx : v=x := (List.mem_cons.mp hv).resolve_right hm
     subst v
     have untouched : ∀(ys : List V) (initial : (v : V) → Option (Fin (stateSize (atom v)))),
       x∉ys → (cacheNativeEntries atom localSize stateSize position entry readAtom readPosition ys initial).val x=initial x := by
       intro ys
       induction ys with
       | nil => intro initial hx; rfl
       | cons y ys ih =>
         intro initial hx
         have hxy : x≠y := fun he=>hx (List.mem_cons.mpr (Or.inl he))
         have hrest : x∉ys := fun he=>hx (List.mem_cons.mpr (Or.inr he))
         simp only [cacheNativeEntries,Comp.bind_val',Comp.emit_val]
         rw [ih _ hrest,Function.update_of_ne hxy]
     rw [untouched _ _ hm,Function.update_self]
     rw [(readNativeEntry atom localSize stateSize position entry readAtom readPosition x).val.property]

theorem cacheNativeEntries_cost (vs : List V)
 (cache : (v : V) → Option (Fin (stateSize (atom v))))
 (budget : ℕ) (hc : ∀v,(readAtom v).cost+(readPosition v).cost+2 ≤ budget) :
 (cacheNativeEntries atom localSize stateSize position entry readAtom readPosition vs cache).cost ≤ budget*vs.length := by
 induction vs generalizing cache with
 | nil => simp [cacheNativeEntries]
 | cons v vs ih =>
   have ht := ih (Function.update cache v (some
     (readNativeEntry atom localSize stateSize position entry readAtom readPosition v).val.val))
   have hs := hc v
   simp only [cacheNativeEntries,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,readNativeEntry_cost,List.length_cons,
     Nat.mul_add,Nat.mul_one]
   omega

end SSSP.Primitives
