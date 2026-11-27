import SSSP.Primitives.TreeMarkedJumpConstruction
import SSSP.Primitives.ForestFoldCredit

/-! Cost accounting for the sparse marked-row ancestor-stack traversal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

private theorem jump_map_attach {α β : Type} (items : List α) (f : α → β) :
    (items.attach.map (fun x => f x.val))=items.map f := by
  induction items with
  | nil => rfl
  | cons x rest ih => simp [List.attach_cons,List.map_map,ih]

def markedSubtreeCount {n : ℕ} (T : RootedForest n) (marked : Fin n → Bool) (v : Fin n) : ℕ :=
  (if marked v then 1 else 0)+
    ((children T v).attach.map (fun c => markedSubtreeCount T marked c.val)).sum
termination_by n-T.depth v
decreasing_by
  have hp := (mem_children_iff T v c.val).mp c.property
  have hd:=T.depth_parent c.val v hp
  have hl:=T.depth_lt c.val
  omega

theorem markedSubtreeCount_eq {n : ℕ} (T : RootedForest n) (marked : Fin n → Bool) (v : Fin n) :
    markedSubtreeCount T marked v=(if marked v then 1 else 0)+
      ((children T v).map (markedSubtreeCount T marked)).sum := by
  rw [markedSubtreeCount,jump_map_attach]

private theorem markedJumpFold_cost {α β : Type} (step : β → α → Comp β)
    (items : List α) (weight : α → ℕ) (hs : ∀ x∈items,∀ state,(step state x).cost+5≤weight x) (state : β) :
    (Comp.foldlM step state items).cost≤(items.map weight).sum+1 :=by
  exact Fold.cost_le_credit step items weight hs state

theorem storedMarkedJumpDfs_cost {n : ℕ} (T : RootedForest n) (input : OrderedTreeInput T)
    (marked : Fin n → Bool) (L fuel : ℕ) (v : Fin n) (depth : ℕ) (hdepth : depth=T.depth v)
    (stack : ℕ → Fin n) (hstack : ∀ d<T.depth v,stack d=T.ancestorAt v d)
    (out : StoredMarkedJumpCache T L) (hf : n-T.depth v≤fuel) :
    (storedMarkedJumpDfs T input marked L fuel v depth hdepth stack hstack out).cost+6≤
      12*subtreeSize T v+(5*L+1)*markedSubtreeCount T marked v := by
  induction fuel generalizing v depth stack out with
  | zero => have hl:=T.depth_lt v;omega
  | succ fuel ih =>
    let active := Function.update stack depth v
    have ha : ∀ d≤T.depth v,active d=T.ancestorAt v d := by
      dsimp only [active]
      rw [hdepth]
      exact ancestorStack_write T v stack hstack
    let step := fun (cache : StoredMarkedJumpCache T L) (child : {c : Fin n // c∈input.childArray v}) =>
      Comp.bind (Comp.emit .arrayRead child) fun actual =>
        have hp : T.parent actual.val=some v :=
          (mem_children_iff T v actual.val).mp ((input.childArray_eq v) ▸ actual.property)
        have hd : depth+1=T.depth actual.val := by rw [hdepth,T.depth_parent actual.val v hp]
        storedMarkedJumpDfs T input marked L fuel actual.val (depth+1) hd active
          (ancestorStack_child T v actual.val hp active ha) cache
    have hs : ∀ child∈(input.childArray v).attach,∀ cache,(step cache child).cost+5≤
        12*subtreeSize T child.val+(5*L+1)*markedSubtreeCount T marked child.val := by
      intro child hc cache
      have hp : T.parent child.val=some v :=
        (mem_children_iff T v child.val).mp ((input.childArray_eq v) ▸ child.property)
      have hd : depth+1=T.depth child.val := by rw [hdepth,T.depth_parent child.val v hp]
      have hdep:=T.depth_parent child.val v hp
      have hlt:=T.depth_lt child.val
      have hh := ih child.val (depth+1) hd active
        (ancestorStack_child T v child.val hp active ha) cache (by omega)
      simp only [step,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
      omega
    let rowRun : Comp (StoredMarkedJumpCache T L) := if marked v then
      Comp.bind (buildAncestorStackJumpRow T L v depth hdepth active ha) fun row =>
        Comp.emit .arrayWrite (Function.update out v (some row)) else Comp.pure out
    have hrow : rowRun.cost=(5*L+1)*(if marked v then 1 else 0) := by
      dsimp only [rowRun]
      cases hm : marked v <;> simp [hm,Comp.bind_cost',Comp.emit_cost,buildAncestorStackJumpRow_cost]
    have hfold := markedJumpFold_cost step (input.childArray v).attach
      (fun child => 12*subtreeSize T child.val+(5*L+1)*markedSubtreeCount T marked child.val) hs rowRun.val
    have hsum : (((input.childArray v).attach).map
        (fun child => 12*subtreeSize T child.val+(5*L+1)*markedSubtreeCount T marked child.val)).sum=
        12*((children T v).map (subtreeSize T)).sum+
          (5*L+1)*((children T v).map (markedSubtreeCount T marked)).sum := by
      rw [jump_map_attach (input.childArray v)
        (fun c => 12*subtreeSize T c+(5*L+1)*markedSubtreeCount T marked c),input.childArray_eq]
      induction children T v with
      | nil => simp
      | cons c rest ih => simp only [List.map_cons,List.sum_cons,ih];ring
    rw [hsum] at hfold
    unfold storedMarkedJumpDfs
    simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    change 1+(1+(1+(rowRun.cost+(1+(1+(Comp.foldlM step rowRun.val (input.childArray v).attach).cost)))))+6≤_
    rw [subtreeSize_eq,markedSubtreeCount_eq,hrow]
    nlinarith only [hfold]

theorem markedSubtreeCount_nonroot {k : ℕ} (F : RootedForest k) (B : ℕ)
    (v : Fin (k+1)) (hv : v≠Fin.last k) :
    markedSubtreeCount F.augment (isMarked F B) v=postMarkCount F.augment B v := by
  rw [markedSubtreeCount_eq,postMarkCount_eq]
  have hm : isMarked F B v=isPostMark F.augment B v := by simp [isMarked,hv]
  rw [hm]
  congr 1
  congr 1
  apply List.map_congr_left
  intro child hc
  have hp := (mem_children_iff F.augment v child).mp hc
  have hd:=F.augment.depth_parent child v hp
  have hne : child≠Fin.last k := by intro he;rw [he,F.augment_depth_last] at hd;omega
  exact markedSubtreeCount_nonroot F B child hne
termination_by (k+1)-F.augment.depth v
decreasing_by
  have hd:=F.augment.depth_parent child v hp
  have hl:=F.augment.depth_lt child
  omega

theorem markedSubtreeCount_root_le {k : ℕ} (F : RootedForest k) (B : ℕ) :
    markedSubtreeCount F.augment (isMarked F B) (Fin.last k)≤
      postMarkCount F.augment B (Fin.last k)+1 := by
  rw [markedSubtreeCount_eq,postMarkCount_eq,isMarked_last]
  have hs : ((children F.augment (Fin.last k)).map (markedSubtreeCount F.augment (isMarked F B))).sum=
      ((children F.augment (Fin.last k)).map (postMarkCount F.augment B)).sum := by
    congr 1
    apply List.map_congr_left
    intro child hc
    have hp := (mem_children_iff F.augment (Fin.last k) child).mp hc
    have hd:=F.augment.depth_parent child (Fin.last k) hp
    have hne : child≠Fin.last k := by intro he;rw [he] at hd;omega
    exact markedSubtreeCount_nonroot F B child hne
  rw [hs]
  split_ifs <;> omega

theorem buildStoredMarkedJumpRows_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (hBdef : B=blockParam (k+1)) (marked : Fin (k+1) → Bool)
    (hmarked : ∀ v,marked v=isMarked F B v) :
    (buildStoredMarkedJumpRows F marked).cost≤500*(k+1) := by
  have he : marked=isMarked F B := funext hmarked
  subst marked
  let L := Nat.log 2 (k+2)+1
  let input := buildOrderedTreeInput F.augment
  let stack := fun _ : ℕ => Fin.last k
  have hstack : ∀ d<F.augment.depth (Fin.last k),stack d=F.augment.ancestorAt (Fin.last k) d := by
    intro d hd
    rw [F.augment_depth_last] at hd
    omega
  let initial : StoredMarkedJumpCache F.augment L := fun _ => none
  let run := storedMarkedJumpDfs F.augment input.val (isMarked F B) L (k+1)
    (Fin.last k) 0 F.augment_depth_last.symm stack hstack initial
  have hd := storedMarkedJumpDfs_cost F.augment input.val (isMarked F B) L (k+1)
    (Fin.last k) 0 F.augment_depth_last.symm stack hstack initial (by omega)
  rw [subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last] at hd
  have hB : 0<B := by rw [hBdef];exact blockParam_pos _
  have haccount := postMarkCount_accounting F.augment B (Fin.last k)
  rw [subtreeSize_root_of_all_anc F.augment F.augment_isAncestor_last] at haccount
  have hpost : postMarkCount F.augment B (Fin.last k)≤(k+1)/B := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    nlinarith only [haccount]
  have hcount : markedSubtreeCount F.augment (isMarked F B) (Fin.last k)≤1+(k+1)/B := by
    have hh:=markedSubtreeCount_root_le F B
    omega
  have hm : (1+(k+1)/B)*L≤36*((k+1)+1) := by
    rw [hBdef]
    exact marks_mul_log_le (k+1)
  have hcharge : 5*L+1≤6*L := by dsimp only [L];omega
  have hprod := Nat.mul_le_mul hcharge hcount
  have hrow : (5*L+1)*markedSubtreeCount F.augment (isMarked F B) (Fin.last k)≤432*(k+1) := by
    have hn : k+1+1≤2*(k+1) := by omega
    nlinarith only [hprod,hm,hn]
  have hi := buildOrderedTreeInput_cost F.augment
  unfold buildStoredMarkedJumpRows buildStoredMarkedJumpRowsWithLevels
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change input.cost+((k+1)+((k+1)+run.cost))≤_
  change run.cost+6≤12*(k+1)+(5*L+1)*markedSubtreeCount F.augment (isMarked F B) (Fin.last k) at hd
  change input.cost≤7*(k+1) at hi
  omega

theorem buildStoredMarkedJumpRowsWithLevels_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (hBdef : B=blockParam (k+1)) (marked : Fin (k+1)→Bool)
    (hmarked : ∀v,marked v=isMarked F B v) (levels : ℕ)
    (hlevels : levels=Nat.log 2 (k+2)+1) :
    (buildStoredMarkedJumpRowsWithLevels F marked levels).cost≤500*(k+1) := by
  subst levels
  exact buildStoredMarkedJumpRows_cost F B hBdef marked hmarked

end SSSP.Primitives
