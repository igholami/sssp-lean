import SSSP.Primitives.EulerTourConstruction
import SSSP.Primitives.ParentOrder

/-! Construct residual sizes and postorder marks using child-first stored order. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

abbrev ResidualMark := ℕ × Bool

def sumStoredResiduals {n : ℕ} (table : Fin n → ResidualMark) :
    List (Fin n) → ℕ → Comp ℕ
  | [],total => Comp.pure total
  | child::rest,total =>
    Comp.bind (Comp.emit .arrayRead (table child).1) fun residual =>
    Comp.bind (Comp.emit .wordAdd (total+residual)) fun next =>
      sumStoredResiduals table rest next

@[simp] theorem sumStoredResiduals_val {n : ℕ} (table : Fin n → ResidualMark)
    (children : List (Fin n)) (total : ℕ) :
    (sumStoredResiduals table children total).val = total+(children.map (fun c => (table c).1)).sum := by
  induction children generalizing total with
  | nil => simp [sumStoredResiduals]
  | cons child rest ih => simp [sumStoredResiduals,Comp.bind_val',Comp.emit_val,ih,Nat.add_assoc]

@[simp] theorem sumStoredResiduals_cost {n : ℕ} (table : Fin n → ResidualMark)
    (children : List (Fin n)) (total : ℕ) :
    (sumStoredResiduals table children total).cost = 2*children.length := by
  induction children generalizing total with
  | nil => rfl
  | cons child rest ih =>
    simp only [sumStoredResiduals,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

def storedResidualStep {n : ℕ} (input : Fin n → List (Fin n)) (B : ℕ)
    (v : Fin n) (table : Fin n → ResidualMark) : Comp (Fin n → ResidualMark) :=
  Comp.bind (Comp.emit .arrayRead (input v)) fun children =>
  Comp.bind (Comp.emit .wordAdd 1) fun initial =>
  Comp.bind (sumStoredResiduals table children initial) fun sum =>
  Comp.bind (Comp.emit .wordCmp (decide (B≤sum))) fun marked =>
    Comp.emitN .arrayWrite 2 (Function.update table v (if marked then 0 else sum,marked))

@[simp] theorem storedResidualStep_val {n : ℕ} (input : Fin n → List (Fin n)) (B : ℕ)
    (v : Fin n) (table : Fin n → ResidualMark) :
    (storedResidualStep input B v table).val = Function.update table v
      (let sum := 1+((input v).map (fun c => (table c).1)).sum
       (if B≤sum then 0 else sum,decide (B≤sum))) := by
  simp [storedResidualStep,Comp.bind_val',Comp.emit_val,Comp.emitN_val]

@[simp] theorem storedResidualStep_cost {n : ℕ} (input : Fin n → List (Fin n)) (B : ℕ)
    (v : Fin n) (table : Fin n → ResidualMark) :
    (storedResidualStep input B v table).cost = 5+2*(input v).length := by
  simp only [storedResidualStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.emitN_cost,
    sumStoredResiduals_cost]
  omega

def storedResidualLoop {n : ℕ} (input : Fin n → List (Fin n)) (B : ℕ) :
    List (Fin n) → (Fin n → ResidualMark) → Comp (Fin n → ResidualMark)
  | [],table => Comp.pure table
  | v::rest,table => Comp.bind (storedResidualStep input B v table) (storedResidualLoop input B rest)

theorem storedResidualLoop_correct {n : ℕ} (F : RootedForest n) (input : OrderedTreeInput F)
    (B : ℕ) (rank : Fin n → ℕ)
    (hr : ∀ child parent,F.parent child=some parent → rank child<rank parent)
    (vertices : List (Fin n)) (hs : vertices.Pairwise (fun u v => rank u<rank v))
    (table : Fin n → ResidualMark)
    (hi : ∀ v,v∉vertices → table v=(resReturn F B v,isPostMark F B v)) :
    (storedResidualLoop input.childArray B vertices table).val =
      fun v => (resReturn F B v,isPostMark F B v) := by
  induction vertices generalizing table with
  | nil => funext v;exact hi v (by simp)
  | cons v rest ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    have hc : ∀ c∈input.childArray v,table c=(resReturn F B c,isPostMark F B c) := by
      intro c hmem
      apply hi
      have hp : F.parent c=some v := (mem_children_iff F v c).mp ((input.childArray_eq v) ▸ hmem)
      have hlt := hr c v hp
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · omega
      · have hh := hhead c hm;omega
    have hv : (storedResidualStep input.childArray B v table).val v =
        (resReturn F B v,isPostMark F B v) := by
      rw [storedResidualStep_val,Function.update_self]
      have he : ((input.childArray v).map (fun c => (table c).1)).sum =
          ((children F v).map (resReturn F B)).sum := by
        rw [← input.childArray_eq]
        congr 1
        exact List.map_congr_left (fun c hm => congrArg Prod.fst (hc c hm))
      rw [he,← resSum_eq]
      rfl
    simp only [storedResidualLoop,Comp.bind_val']
    apply ih htail
    intro z hz
    by_cases he : z=v
    · subst z;exact hv
    · rw [storedResidualStep_val,Function.update_of_ne he]
      exact hi z (by simp [he,hz])

theorem storedResidualLoop_cost {n : ℕ} (input : Fin n → List (Fin n))
    (B : ℕ) (vertices : List (Fin n)) (table : Fin n → ResidualMark) :
    (storedResidualLoop input B vertices table).cost =
      5*vertices.length+2*(vertices.map (fun v => (input v).length)).sum := by
  induction vertices generalizing table with
  | nil => rfl
  | cons v rest ih =>
    simp only [storedResidualLoop,Comp.bind_cost',storedResidualStep_cost,ih,
      List.length_cons,List.map_cons,List.sum_cons]
    omega

noncomputable def buildStoredResidualMarks {n : ℕ} (F : RootedForest n) (B : ℕ) :
    Comp {table : Fin n → ResidualMark // ∀ v,table v=(resReturn F B v,isPostMark F B v)} := by
  let input := buildOrderedTreeInput F
  let order := buildParentOrder F.parent F.depth (fun v p hp => by have h:=F.depth_parent v p hp;omega)
  let reversed := reverseStoredWordList order.val.vertices
  let run := storedResidualLoop input.val.childArray B reversed.val (fun _ => (0,false))
  have hlen : order.val.vertices.length=n := by
    have hh := order.val.perm.length_eq
    simpa only [List.length_finRange] using hh
  have hnd := order.val.perm.symm.nodup (List.nodup_finRange n)
  let rank := fun v => n-order.val.vertices.idxOf v
  have hidx : ∀ v,order.val.vertices.idxOf v<n := fun v => by
    have hh := List.idxOf_lt_length_iff.mpr (order.val.perm.mem_iff.mpr (List.mem_finRange v))
    omega
  have hr : ∀ child parent,F.parent child=some parent → rank child<rank parent := by
    intro child parent hp
    have hh := order.val.before child parent hp
    have hi := hidx child
    dsimp only [rank]
    omega
  have hs : reversed.val.Pairwise (fun u v => rank u<rank v) := by
    rw [reverseStoredWordList_val,List.pairwise_reverse]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hidxi := hnd.idxOf_getElem i hi
    have hidxj := hnd.idxOf_getElem j hj
    dsimp only [Function.swap,rank]
    rw [hidxi,hidxj]
    omega
  have he := storedResidualLoop_correct F input.val B rank hr reversed.val hs
    (fun _ => (0,false)) (by
      intro v hv
      apply False.elim
      apply hv
      rw [reverseStoredWordList_val,List.mem_reverse]
      exact order.val.perm.mem_iff.mpr (List.mem_finRange v))
  exact {
    val := ⟨run.val,fun v => congrFun he v⟩
    trace := input.trace++order.trace++reversed.trace++run.trace }

private theorem sum_map_eq_finite_sum {α : Type} [DecidableEq α]
    (items : List α) (hnd : items.Nodup) (f : α → ℕ) :
    (items.map f).sum = ∑ x ∈ items.toFinset,f x := by
  induction items with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨hn,hr⟩ := List.nodup_cons.mp hnd
    have hn' : x∉rest.toFinset := by simpa using hn
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert hn',ih hr]

theorem buildStoredResidualMarks_cost {n : ℕ} (F : RootedForest n) (B : ℕ) :
    (buildStoredResidualMarks F B).cost ≤ 37*n+1 := by
  let input := buildOrderedTreeInput F
  let order := buildParentOrder F.parent F.depth (fun v p hp => by have h:=F.depth_parent v p hp;omega)
  have ho := buildParentOrder_cost F.parent F.depth
    (fun v p hp => by have h:=F.depth_parent v p hp;omega)
  have hi := buildOrderedTreeInput_cost F
  have hlen : order.val.vertices.length=n := by
    have hh := order.val.perm.length_eq
    simpa only [List.length_finRange] using hh
  have hnd := order.val.perm.symm.nodup (List.nodup_finRange n)
  have hs : (order.val.vertices.map (fun v => (input.val.childArray v).length)).sum ≤ n := by
    rw [sum_map_eq_finite_sum _ hnd]
    have hall : order.val.vertices.toFinset=Finset.univ := by
      ext v
      simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
      exact order.val.perm.mem_iff.mpr (List.mem_finRange v)
    rw [hall]
    change (∑ p : Fin n,((SSSP.External.buildStaticTreeInput F).val.children p).length) ≤ n
    exact (SSSP.External.buildStaticTreeInput F).val.children_size
  have hr := storedResidualLoop_cost input.val.childArray B order.val.vertices.reverse (fun _ => (0,false))
  rw [List.length_reverse,List.map_reverse,List.sum_reverse,hlen] at hr
  unfold buildStoredResidualMarks
  simp only [Comp.cost,List.length_append]
  change input.cost+order.cost+(reverseStoredWordList order.val.vertices).cost+
    (storedResidualLoop input.val.childArray B
      (reverseStoredWordList order.val.vertices).val (fun _ => (0,false))).cost ≤ _
  rw [reverseStoredWordList_cost,reverseStoredWordList_val,hlen]
  change input.cost ≤ 7*n at hi
  change order.cost ≤ 21*n+1 at ho
  omega

def forceAugmentedRootMark {k : ℕ} (table : Fin (k+1) → ResidualMark) :
    List (Fin (k+1)) → (Fin (k+1) → Bool) → Comp (Fin (k+1) → Bool)
  | [],out => Comp.pure out
  | v::rest,out =>
    Comp.bind (Comp.emit .arrayRead (table v).2) fun postMark =>
    Comp.bind (Comp.emit .wordCmp (decide (v=Fin.last k))) fun root =>
    Comp.bind (Comp.emit .wordBit (postMark || root)) fun marked =>
    Comp.bind (Comp.emit .arrayWrite (Function.update out v marked)) fun next =>
      forceAugmentedRootMark table rest next

theorem forceAugmentedRootMark_val {k : ℕ} (table : Fin (k+1) → ResidualMark)
    (vertices : List (Fin (k+1))) (out : Fin (k+1) → Bool) (v : Fin (k+1)) :
    (forceAugmentedRootMark table vertices out).val v =
      if v∈vertices then (table v).2 || decide (v=Fin.last k) else out v := by
  induction vertices generalizing out with
  | nil => simp [forceAugmentedRootMark]
  | cons w rest ih =>
    simp only [forceAugmentedRootMark,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : v∈rest
    · simp [hm]
    · by_cases he : v=w
      · subst w;simp [hm]
      · simp [hm,he]

@[simp] theorem forceAugmentedRootMark_cost {k : ℕ} (table : Fin (k+1) → ResidualMark)
    (vertices : List (Fin (k+1))) (out : Fin (k+1) → Bool) :
    (forceAugmentedRootMark table vertices out).cost = 4*vertices.length := by
  induction vertices generalizing out with
  | nil => rfl
  | cons w rest ih =>
    simp only [forceAugmentedRootMark,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

noncomputable def buildStoredMarkedTable {k : ℕ} (F : RootedForest k) (B : ℕ) :
    Comp {table : Fin (k+1) → Bool // ∀ v,table v=isMarked F B v} := by
  let residual := buildStoredResidualMarks F.augment B
  let marks := forceAugmentedRootMark residual.val.val (List.finRange (k+1)) (fun _ => false)
  have hm : ∀ v,marks.val v=isMarked F B v := by
    intro v
    simp only [marks,forceAugmentedRootMark_val,List.mem_finRange,ite_true,residual.val.property]
    rfl
  exact {val := ⟨marks.val,hm⟩,trace := residual.trace++marks.trace}

theorem buildStoredMarkedTable_cost {k : ℕ} (F : RootedForest k) (B : ℕ) :
    (buildStoredMarkedTable F B).cost ≤ 41*(k+1)+1 := by
  have hr := buildStoredResidualMarks_cost F.augment B
  unfold buildStoredMarkedTable
  simp only [Comp.cost,List.length_append]
  change (buildStoredResidualMarks F.augment B).cost+
    (forceAugmentedRootMark (buildStoredResidualMarks F.augment B).val.val
      (List.finRange (k+1)) (fun _ => false)).cost ≤ _
  rw [forceAugmentedRootMark_cost,List.length_finRange]
  omega

end SSSP.Primitives
