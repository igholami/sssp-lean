import SSSP.Routing.SamplePrimitives

set_option autoImplicit false
namespace SSSP.Routing
open scoped Classical

 theorem swapCache_forward {n : ℕ} (permutation : Equiv.Perm (Fin n)) (i j x : Fin n) :
    Function.update (Function.update permutation (permutation.symm i) j) (permutation.symm j) i x=
      Equiv.swap i j (permutation x) := by
  by_cases same : i=j
  · subst j
    by_cases hx : x=permutation.symm i
    · subst x;simp
    · have hi : permutation x≠i := fun h =>hx (by simpa only [Equiv.symm_apply_apply] using congrArg permutation.symm h)
      simp [Function.update_of_ne hx,Equiv.swap_self]
  · have inverseNe : permutation.symm i≠permutation.symm j := fun h =>same (permutation.symm.injective h)
    by_cases hx : x=permutation.symm i
    · subst x
      simp [Function.update, inverseNe,same,Equiv.swap_apply_def]
    · by_cases hy : x=permutation.symm j
      · subst x
        simp [Function.update,same,Equiv.swap_apply_def]
      · have hi : permutation x≠i := fun h =>hx (by simpa only [Equiv.symm_apply_apply] using congrArg permutation.symm h)
        have hj : permutation x≠j := fun h =>hy (by simpa only [Equiv.symm_apply_apply] using congrArg permutation.symm h)
        simp [Function.update_of_ne hx,Function.update_of_ne hy,Equiv.swap_apply_def,hi,hj]

 theorem swapCache_inverse {n : ℕ} (permutation : Equiv.Perm (Fin n)) (i j x : Fin n) :
    Function.update (Function.update permutation.symm i (permutation.symm j)) j (permutation.symm i) x=
      permutation.symm (Equiv.swap i j x) := by
  by_cases same : i=j
  · subst j
    by_cases hx : x=i
    · subst x;simp
    · simp [Function.update_of_ne hx]
  · by_cases hx : x=i
    · subst x;simp [Function.update,same,Equiv.swap_apply_def]
    · by_cases hy : x=j
      · subst x;simp [Function.update,same,Equiv.swap_apply_def]
      · simp [Function.update_of_ne hx,Function.update_of_ne hy,Equiv.swap_apply_def,hx,hy]

end SSSP.Routing
