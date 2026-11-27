import SSSP.Model.CostModel
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
variable {n : ℕ}

def preorderList (children : Fin n → List (Fin n)) : ℕ → Fin n → List (Fin n)
 | 0,_ => []
 | rem+1,v => v::(children v).flatMap (preorderList children rem)

mutual
 noncomputable def dfsPrepend (children : Fin n → List (Fin n)) :
   ℕ → Fin n → List (Fin n) → Comp (List (Fin n))
  | 0,_,acc => Comp.pure acc
  | rem+1,v,acc => Comp.bind (Comp.emit .arrayRead (children v)) fun next =>
    Comp.bind (dfsChildrenPrepend children rem next acc) fun tail =>
      Comp.emit .arrayWrite (v::tail)
 noncomputable def dfsChildrenPrepend (children : Fin n → List (Fin n)) :
   ℕ → List (Fin n) → List (Fin n) → Comp (List (Fin n))
  | _,[],acc => Comp.pure acc
  | rem,v::vs,acc => Comp.bind (dfsChildrenPrepend children rem vs acc) fun tail =>
      dfsPrepend children rem v tail
end

theorem dfsPrepend_val_and_cost (children : Fin n → List (Fin n)) (fuel : ℕ) :
 (∀v acc,(dfsPrepend children fuel v acc).val=preorderList children fuel v++acc ∧
   (dfsPrepend children fuel v acc).cost≤2*(preorderList children fuel v).length) ∧
 (∀vs acc,(dfsChildrenPrepend children fuel vs acc).val=vs.flatMap (preorderList children fuel)++acc ∧
   (dfsChildrenPrepend children fuel vs acc).cost≤2*(vs.flatMap (preorderList children fuel)).length) := by
 induction fuel with
 | zero =>
   constructor
   · intro v acc; simp [dfsPrepend,preorderList]
   · intro vs
     induction vs with
     | nil => intro acc; simp [dfsChildrenPrepend]
     | cons v vs ih =>
       intro acc
       simp only [dfsChildrenPrepend,Comp.bind_val',Comp.bind_cost',dfsPrepend,Comp.pure_val,Comp.pure_cost,
         List.flatMap_cons,preorderList,List.nil_append]
       exact ih acc
 | succ fuel ih =>
   have hv : ∀v acc,(dfsPrepend children (fuel+1) v acc).val=preorderList children (fuel+1) v++acc ∧
     (dfsPrepend children (fuel+1) v acc).cost≤2*(preorderList children (fuel+1) v).length := by
     intro v acc
     have hc := ih.2 (children v) acc
     simp only [dfsPrepend,Comp.bind_val',Comp.emit_val,Comp.bind_cost',Comp.emit_cost,
       preorderList,List.cons_append,List.length_cons]
     constructor
     · rw [hc.1]
     · omega
   refine ⟨hv,?_⟩
   intro vs
   induction vs with
   | nil => intro acc; simp [dfsChildrenPrepend]
   | cons v vs ihvs =>
     intro acc
     have ht := ihvs acc
     have hh := hv v (dfsChildrenPrepend children (fuel+1) vs acc).val
     simp only [dfsChildrenPrepend,Comp.bind_val',Comp.bind_cost',List.flatMap_cons,List.length_append]
     constructor
     · rw [hh.1,ht.1,List.append_assoc]
     · omega

end SSSP.Primitives
