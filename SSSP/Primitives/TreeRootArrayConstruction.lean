import SSSP.Primitives.TreeForest
import SSSP.Primitives.ParentOrder

/-! Compute component-root identifiers from the parent array and the actual
parent-first order. Semantic ancestor operations occur only in the proof. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def initializeWordIdentity {n:ℕ} : List (Fin n) → (Fin n → Fin n) → Comp (Fin n → Fin n)
  | [],out=>Comp.pure out
  | v::rest,out=>Comp.bind (Comp.emit .arrayWrite (Function.update out v v)) fun next=>
      initializeWordIdentity rest next

@[simp] theorem initializeWordIdentity_cost {n:ℕ} (vertices:List (Fin n)) (out:Fin n → Fin n) :
    (initializeWordIdentity vertices out).cost=vertices.length := by
  induction vertices generalizing out with
  | nil=>rfl
  | cons v rest ih=>simp only [initializeWordIdentity,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons];omega

def componentRootStep {n:ℕ} (parent:Fin n → Option (Fin n)) (v:Fin n) (roots:Fin n → Fin n) :
    Comp (Fin n → Fin n) :=
  Comp.bind (Comp.emit .arrayRead (parent v)) fun previous=>
  Comp.bind (Comp.emit .branch previous) fun previous=>
    match previous with
    | none=>Comp.emit .arrayWrite (Function.update roots v v)
    | some p=>Comp.bind (Comp.emit .arrayRead (roots p)) fun root=>
        Comp.emit .arrayWrite (Function.update roots v root)

@[simp] theorem componentRootStep_val {n:ℕ} (parent:Fin n → Option (Fin n)) (v:Fin n)
    (roots:Fin n → Fin n) :
    (componentRootStep parent v roots).val=Function.update roots v
      (match parent v with | none=>v | some p=>roots p) := by
  cases hp:parent v <;> simp [componentRootStep,Comp.bind_val',Comp.emit_val,hp]

theorem componentRootStep_cost {n:ℕ} (parent:Fin n → Option (Fin n)) (v:Fin n)
    (roots:Fin n → Fin n) : (componentRootStep parent v roots).cost≤4 := by
  cases hp:parent v <;> simp [componentRootStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hp]

def componentRootLoop {n:ℕ} (parent:Fin n → Option (Fin n)) :
    List (Fin n) → (Fin n → Fin n) → Comp (Fin n → Fin n)
  | [],roots=>Comp.pure roots
  | v::rest,roots=>Comp.bind (componentRootStep parent v roots) fun next=>componentRootLoop parent rest next

theorem componentRootLoop_cost {n:ℕ} (parent:Fin n → Option (Fin n)) (vertices:List (Fin n)) (roots:Fin n → Fin n) :
    (componentRootLoop parent vertices roots).cost≤4*vertices.length := by
  induction vertices generalizing roots with
  | nil=>simp [componentRootLoop]
  | cons v rest ih=>
    have hs:=componentRootStep_cost parent v roots
    have hr:=ih (componentRootStep parent v roots).val
    simp only [componentRootLoop,Comp.bind_cost',List.length_cons]
    omega

theorem componentRootLoop_correct {n:ℕ} (parent:Fin n → Option (Fin n))
    (target:Fin n → Fin n)
    (ht:∀v,target v=match parent v with | none=>v | some p=>target p)
    (rank:Fin n → ℕ) (hr:∀v p,parent v=some p → rank p<rank v)
    (vertices:List (Fin n)) (hs:vertices.Pairwise (fun u v=>rank u<rank v))
    (roots:Fin n → Fin n) (hi:∀v,v∉vertices → roots v=target v) :
    (componentRootLoop parent vertices roots).val=target := by
  induction vertices generalizing roots with
  | nil=>funext v;exact hi v (by simp)
  | cons v rest ih=>
    obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp hs
    have hparent:∀p,parent v=some p → roots p=target p := by
      intro p hp
      apply hi
      intro hm
      have hl:=hr v p hp
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have hh:=hhead p hm;omega
    have hv:(componentRootStep parent v roots).val v=target v := by
      rw [componentRootStep_val,Function.update_self,ht]
      cases hp:parent v with
      | none=>rfl
      | some p=>simp only [hparent p hp]
    simp only [componentRootLoop,Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases he:z=v
    · subst z;exact hv
    · rw [componentRootStep_val,Function.update_of_ne he]
      exact hi z (by simp [he,hz])

noncomputable def buildStoredComponentRoots {n:ℕ} (F:RootedForest n) : Comp (Fin n → Fin n) :=
  let order:=buildParentOrder F.parent F.depth (fun v p hp=>by have h:=F.depth_parent v p hp;omega)
  let initial:=initializeWordIdentity (List.finRange n) (fun v=>v)
  let roots:=componentRootLoop F.parent order.val.vertices initial.val
  {val:=roots.val,trace:=order.trace++initial.trace++roots.trace}

theorem buildStoredComponentRoots_correct {n:ℕ} (F:RootedForest n) :
    (buildStoredComponentRoots F).val=F.rootOf := by
  let order:=(buildParentOrder F.parent F.depth (fun v p hp=>by have h:=F.depth_parent v p hp;omega)).val
  have hrec:∀v,F.rootOf v=match F.parent v with | none=>v | some p=>F.rootOf p := by
    intro v
    cases hp:F.parent v with
    | none=>
      unfold RootedForest.rootOf RootedForest.ancestorAt
      rw [F.depth_root v hp]
      rfl
    | some p=>exact F.rootOf_parent hp
  have hnd:=order.perm.symm.nodup (List.nodup_finRange n)
  have hsort:order.vertices.Pairwise (fun u v=>order.vertices.idxOf u<order.vertices.idxOf v) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [hnd.idxOf_getElem i hi,hnd.idxOf_getElem j hj] using hij
  change (componentRootLoop F.parent order.vertices
    (initializeWordIdentity (List.finRange n) (fun v=>v)).val).val=F.rootOf
  apply componentRootLoop_correct F.parent F.rootOf hrec
    (fun v=>order.vertices.idxOf v) order.before order.vertices hsort
  intro v hv
  exact False.elim (hv (order.perm.mem_iff.mpr (List.mem_finRange v)))

theorem buildStoredComponentRoots_cost {n:ℕ} (F:RootedForest n) :
    (buildStoredComponentRoots F).cost≤26*n+1 := by
  let proof : ∀v p:Fin n,F.parent v=some p → F.depth p<F.depth v :=
    fun v p hp=>by have h:=F.depth_parent v p hp;omega
  let order:=buildParentOrder F.parent F.depth proof
  let initial:=initializeWordIdentity (List.finRange n) (fun v=>v)
  have ho:=buildParentOrder_cost F.parent F.depth proof
  have hi:=initializeWordIdentity_cost (List.finRange n) (fun v:Fin n=>v)
  have hr:=componentRootLoop_cost F.parent order.val.vertices initial.val
  have hlen:order.val.vertices.length=n := by
    have h:=order.val.perm.length_eq
    simpa only [List.length_finRange] using h
  simp only [List.length_finRange] at hi
  change order.cost≤21*n+1 at ho
  change initial.cost=n at hi
  rw [hlen] at hr
  unfold buildStoredComponentRoots
  simp only [Comp.cost,List.length_append]
  change order.cost+initial.cost+(componentRootLoop F.parent order.val.vertices initial.val).cost≤_
  omega

end SSSP.Primitives
