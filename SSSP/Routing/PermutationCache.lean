import SSSP.Routing.PermutationSwapLaws
import SSSP.Routing.RetainedPermutation
import SSSP.Primitives.PreparedUniformRange

/-! Legacy permutation value/trace references. Function.update in this module
is not a claim of physical fixed-array storage. The retained backend uses
RetainedPermutationTailShuffle and explicit arena frames. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives
open scoped Classical


noncomputable def swapPermutationCache {n : ℕ} (permutation : Equiv.Perm (Fin n)) (i j : Fin n) :
    Comp (Equiv.Perm (Fin n)) := by
  let first := Comp.emit .arrayRead (permutation.symm i)
  let second := Comp.emit .arrayRead (permutation.symm j)
  let forward := Comp.emitN .arrayWrite 2 (Function.update (Function.update permutation first.val j) second.val i)
  let backward := Comp.emitN .arrayWrite 2 (Function.update (Function.update permutation.symm i second.val) j first.val)
  let reference := Equiv.swap i j*permutation
  have hf : ∀x,forward.val x=reference x := swapCache_forward permutation i j
  have hb : ∀x,backward.val x=reference.symm x := swapCache_inverse permutation i j
  let actual : Equiv.Perm (Fin n) := {
    toFun := forward.val
    invFun := backward.val
    left_inv := fun x =>by rw [hf,hb];exact reference.symm_apply_apply x
    right_inv := fun x =>by rw [hb,hf];exact reference.apply_symm_apply x }
  exact ⟨actual,first.trace++second.trace++forward.trace++backward.trace⟩

@[simp] theorem swapPermutationCache_val {n : ℕ} (permutation : Equiv.Perm (Fin n)) (i j : Fin n) :
    (swapPermutationCache permutation i j).val=Equiv.swap i j*permutation := by
  apply Equiv.ext
  exact swapCache_forward permutation i j

@[simp] theorem swapPermutationCache_cost {n : ℕ} (permutation : Equiv.Perm (Fin n)) (i j : Fin n) :
    (swapPermutationCache permutation i j).cost=6 := rfl

noncomputable def fisherYatesCached (n : ℕ) : (k : ℕ) → k≤n → LVComp (Equiv.Perm (Fin n))
  | 0,_ =>LVComp.ofComp (Comp.emitN .arrayWrite (2*n) (Equiv.refl _))
  | k+1,hk =>
    LVComp.seq (uniformFinLV (k+1) (Nat.succ_pos k)) fun r =>
      LVComp.seq (fisherYatesCached n k (by omega)) fun permutation =>
        LVComp.ofComp (swapPermutationCache permutation ⟨k,hk⟩ ⟨r.val,by omega⟩)

 theorem fisherYatesCached_expectedCost (n : ℕ) : ∀k hk,
    LVComp.expectedCost (fisherYatesCached n k hk)≤20*(k : ENNReal)+2*(n : ENNReal) := by
  intro k
  induction k with
  | zero =>intro hk;simp [fisherYatesCached,LVComp.ofComp_expectedCost]
  | succ k ih =>
    intro hk
    rw [fisherYatesCached]
    calc
      _ ≤ 14+(20*(k : ENNReal)+2*(n : ENNReal)+6) := by
        apply LVComp.seq_expectedCost_le _ _ (fun _=>True) 14 _
          (fun _ _=>trivial) (uniformFinLV_expectedCost_le (k+1) (Nat.succ_pos k))
        intro r hr
        apply LVComp.seq_expectedCost_le _ _ (fun _=>True) (20*(k : ENNReal)+2*(n : ENNReal)) 6
          (fun _ _=>trivial) (ih (by omega))
        intro permutation hp
        rw [LVComp.ofComp_expectedCost,swapPermutationCache_cost]
        norm_num
      _ = _ := by push_cast;ring

 theorem fisherYatesCached_valPMF (n : ℕ) : ∀k hk,
    valPMF (fisherYatesCached n k hk)=valPMF (fisherYatesDown n k hk) := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [fisherYatesCached,fisherYatesDown,valPMF_ofComp,Comp.emitN_val,Comp.pure_val]
    congr 1
  | succ k ih =>
    intro hk
    rw [fisherYatesCached,fisherYatesDown]
    simp only [valPMF_seq,ih,valPMF_ofComp,swapPermutationCache_val,Comp.emitN_val]

/-- Fisher--Yates consumes a retained rejection range and updates it in O(1). -/
noncomputable def fisherYatesPrepared (n : ℕ) :
    (k : ℕ)→k≤n→PreparedUniformRange k→LVComp (Equiv.Perm (Fin n))
  | 0,_,_=>LVComp.ofComp (Comp.emitN .arrayWrite (2*n) (Equiv.refl _))
  | k+1,hk,range=>
    LVComp.seq (preparedUniformFinLV range (Nat.succ_pos k)) fun r=>
    LVComp.seq (LVComp.ofComp (decrementPreparedUniformRange range)) fun next=>
    LVComp.seq (fisherYatesPrepared n k (by omega) next) fun permutation=>
      LVComp.ofComp (swapPermutationCache permutation ⟨k,hk⟩ ⟨r.val,by omega⟩)

theorem fisherYatesPrepared_expectedCost (n : ℕ) : ∀k hk range,
    LVComp.expectedCost (fisherYatesPrepared n k hk range)≤26*(k : ENNReal)+2*(n : ENNReal) :=by
  intro k
  induction k with
  | zero=>intro hk range;simp [fisherYatesPrepared,LVComp.ofComp_expectedCost]
  | succ k ih=>
    intro hk range
    rw [fisherYatesPrepared]
    calc
      _≤14+(6+(26*(k : ENNReal)+2*(n : ENNReal)+6)) :=by
        apply LVComp.seq_expectedCost_le _ _ (fun _=>True) 14 _
          (fun _ _=>trivial) (preparedUniformFinLV_expectedCost_le range (Nat.succ_pos k))
        intro r hr
        apply LVComp.seq_expectedCost_le _ _ (fun _=>True) 6 _ (fun _ _=>trivial)
        · rw [LVComp.ofComp_expectedCost,decrementPreparedUniformRange_cost]
          norm_num
        · intro next hn
          apply LVComp.seq_expectedCost_le _ _ (fun _=>True) (26*(k : ENNReal)+2*(n : ENNReal)) 6
            (fun _ _=>trivial) (ih (by omega) next)
          intro permutation hp
          rw [LVComp.ofComp_expectedCost,swapPermutationCache_cost]
          norm_num
      _=_ :=by push_cast;ring

theorem fisherYatesPrepared_valPMF (n : ℕ) : ∀k hk range,
    valPMF (fisherYatesPrepared n k hk range)=valPMF (fisherYatesDown n k hk) :=by
  intro k
  induction k with
  | zero=>
    intro hk range
    simp only [fisherYatesPrepared,fisherYatesDown,valPMF_ofComp,Comp.emitN_val,Comp.pure_val]
    rfl
  | succ k ih=>
    intro hk range
    rw [fisherYatesPrepared,fisherYatesDown,preparedUniformFinLV_eq]
    simp only [valPMF_seq,valPMF_ofComp,PMF.pure_bind,ih,swapPermutationCache_val,Comp.emitN_val]

noncomputable def uniformPermutationCache (n : ℕ) : LVComp (Equiv.Perm (Fin n)) :=
  if hn : n=0 then LVComp.ofComp (Comp.emitN .arrayWrite (2*n) (Equiv.refl _)) else
    LVComp.seq (LVComp.ofComp (buildPreparedUniformRange n)) fun range=>
      fisherYatesPrepared n n (le_refl _) range

theorem uniformPermutationCache_expectedCost (n : ℕ) :
    LVComp.expectedCost (uniformPermutationCache n)≤44*(n : ENNReal) :=by
  by_cases hn : n=0
  · simp [uniformPermutationCache,hn,LVComp.ofComp_expectedCost]
  · have hp : 0<n :=Nat.pos_of_ne_zero hn
    rw [uniformPermutationCache,dif_neg hn]
    calc
      _≤16*(n : ENNReal)+(26*(n : ENNReal)+2*(n : ENNReal)) :=by
        apply LVComp.seq_expectedCost_le _ _ (fun _=>True) (16*(n : ENNReal)) _ (fun _ _=>trivial)
        · rw [LVComp.ofComp_expectedCost]
          exact_mod_cast buildPreparedUniformRange_cost_linear n hp
        · intro range hr
          exact fisherYatesPrepared_expectedCost n n (le_refl _) range
      _=_ :=by ring

theorem uniformPermutationCache_valPMF (n : ℕ) :
    valPMF (uniformPermutationCache n)=uniformPermPMF n :=by
  by_cases hn : n=0
  · subst n
    simp only [uniformPermutationCache,dif_pos rfl]
    let range : PreparedUniformRange 0:=⟨0,rfl,1,by simp⟩
    change valPMF (fisherYatesPrepared 0 0 (le_refl _) range)=_
    exact (fisherYatesPrepared_valPMF 0 0 (le_refl _) range).trans (valPMF_uniformPerm 0)
  · rw [uniformPermutationCache,dif_neg hn,valPMF_seq,valPMF_ofComp,PMF.pure_bind]
    exact (fisherYatesPrepared_valPMF n n (le_refl _) _).trans (valPMF_uniformPerm n)

end SSSP.Routing
