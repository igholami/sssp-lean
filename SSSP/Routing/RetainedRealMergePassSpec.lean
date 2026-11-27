import SSSP.Routing.RetainedRealMergeSlices

/-! Erased list denotation of one forward merge pass. The executable routine
uses retained columns and counted clamped-word endpoints instead. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

theorem realSourceSlice_append {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (lo mid hi : ℕ)
    (first : lo≤mid) (second : mid≤hi) :
    realSourceSlice source lo hi=realSourceSlice source lo mid++realSourceSlice source mid hi :=by
  unfold realSourceSlice
  have count : hi-lo=(mid-lo)+(hi-mid) :=by omega
  have shift : lo+(mid-lo)=mid :=by omega
  rw [count,List.take_add,List.drop_drop,shift]

noncomputable def realPassValues {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (readWeight : Fin n→Comp ℝ)
    (width : ℕ) (positiveWidth : 0<width) (cursor : ℕ) (bound : cursor≤n) : List (Fin n) :=
  if done : cursor=n then [] else
    have less : cursor<n :=by omega
    let mid:=min (cursor+width) n
    let stop:=min (mid+width) n
    have middle : cursor<mid ∧mid≤n :=by dsimp only [mid];omega
    have endBounds : mid≤stop ∧stop≤n :=by dsimp only [stop];omega
    realMergedSlices source readWeight cursor mid mid stop++
      realPassValues source readWeight width positiveWidth stop endBounds.2
termination_by n-cursor
decreasing_by dsimp only [mid,stop] at *;omega

theorem realPassValues_length {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (readWeight : Fin n→Comp ℝ)
    (width : ℕ) (positiveWidth : 0<width) (cursor : ℕ) (bound : cursor≤n) :
    (realPassValues source readWeight width positiveWidth cursor bound).length=n-cursor :=by
  by_cases done : cursor=n
  · rw [realPassValues]
    simp only [done,↓reduceDIte,List.length_nil,Nat.sub_self]
  · have less : cursor<n :=by omega
    let mid:=min (cursor+width) n
    let stop:=min (mid+width) n
    have middle : cursor<mid ∧mid≤n :=by dsimp only [mid];omega
    have endBounds : mid≤stop ∧stop≤n :=by dsimp only [stop];omega
    have merged:=realMergedSlices_length source readWeight cursor mid mid stop (by omega) le_rfl (by omega) (by omega)
    have tail:=realPassValues_length source readWeight width positiveWidth stop endBounds.2
    rw [realPassValues]
    simp only [done,↓reduceDIte,List.length_append]
    dsimp only [mid,stop] at merged tail
    rw [merged,tail]
    dsimp only [mid,stop] at middle endBounds
    omega
termination_by n-cursor
decreasing_by dsimp only [mid,stop] at *;omega

theorem realPassValues_perm {capacity n : ℕ}
    (source : RetainedScalarArray capacity (Fin n) n) (readWeight : Fin n→Comp ℝ)
    (width : ℕ) (positiveWidth : 0<width) (cursor : ℕ) (bound : cursor≤n) :
    (realPassValues source readWeight width positiveWidth cursor bound).Perm (realSourceSlice source cursor n) :=by
  classical
  by_cases done : cursor=n
  · rw [realPassValues]
    simp only [done,↓reduceDIte,realSourceSlice_self]
    exact List.Perm.refl _
  · have less : cursor<n :=by omega
    let mid:=min (cursor+width) n
    let stop:=min (mid+width) n
    have middle : cursor<mid ∧mid≤n :=by dsimp only [mid];omega
    have endBounds : mid≤stop ∧stop≤n :=by dsimp only [stop];omega
    have merged : (realMergedSlices source readWeight cursor mid mid stop).Perm
        (realSourceSlice source cursor mid++realSourceSlice source mid stop) :=List.merge_perm_append (fun a b : Fin n=>decide ((readWeight a).val≤(readWeight b).val))
    have tail:=realPassValues_perm source readWeight width positiveWidth stop endBounds.2
    have combined:=List.Perm.append merged tail
    have sourceSplit : realSourceSlice source cursor n=
        (realSourceSlice source cursor mid++realSourceSlice source mid stop)++realSourceSlice source stop n :=by
      rw [realSourceSlice_append source cursor stop n (by omega) endBounds.2,
        realSourceSlice_append source cursor mid stop (by omega) endBounds.1]
    have result:=combined.trans (List.Perm.of_eq sourceSplit.symm)
    rw [realPassValues]
    simp only [done,↓reduceDIte]
    exact result
termination_by n-cursor
decreasing_by dsimp only [mid,stop] at *;omega

end SSSP.Routing
