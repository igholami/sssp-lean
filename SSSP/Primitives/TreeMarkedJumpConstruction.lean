import SSSP.Primitives.EulerTourConstruction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

/-- Fill the allocated row using small depth offsets into the current DFS
ancestor stack. Only marked vertices invoke this routine. -/
def fillAncestorStackJumpRow {n L : ℕ} (depth : ℕ) (stack : ℕ→Fin n) :
    List (Fin L)→(Fin L→Fin n)→Comp (Fin L→Fin n)
  | [],out=>Comp.pure out
  | i::is,out=>
      Comp.bind (Comp.emit .wordShift (2^i.val)) fun offset=>
      Comp.bind (Comp.emit .wordSub (depth-offset)) fun address=>
      Comp.bind (Comp.emit .arrayRead (stack address)) fun ancestor=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out i ancestor)) fun next=>
        fillAncestorStackJumpRow depth stack is next

theorem fillAncestorStackJumpRow_val {n L : ℕ} (depth : ℕ) (stack : ℕ→Fin n)
    (is : List (Fin L)) (out : Fin L→Fin n) (i : Fin L) :
    (fillAncestorStackJumpRow depth stack is out).val i=
      if i∈is then stack (depth-2^i.val) else out i := by
  induction is generalizing out with
  | nil=>simp [fillAncestorStackJumpRow]
  | cons j is ih=>
      simp only [fillAncestorStackJumpRow,Comp.bind_val',Comp.emit_val,ih]
      by_cases hi : i∈is
      · simp only [hi,if_pos,List.mem_cons,or_true]
      · by_cases he : i=j
        · subst i;simp [hi]
        · simp [hi,he,Function.update_of_ne he]

theorem fillAncestorStackJumpRow_cost {n L : ℕ} (depth : ℕ) (stack : ℕ→Fin n)
    (is : List (Fin L)) (out : Fin L→Fin n) :
    (fillAncestorStackJumpRow depth stack is out).cost=4*is.length := by
  induction is generalizing out with
  | nil=>rfl
  | cons i is ih=>
      simp only [fillAncestorStackJumpRow,Comp.bind_cost',Comp.emit_cost,Comp.bind_val',Comp.emit_val,ih,List.length_cons]
      omega

structure StoredMarkedJumpRow {n : ℕ} (T : RootedForest n) (L : ℕ) (v : Fin n) where
  values : Fin L→Fin n
  correct : ∀i,values i=T.ancestorUp v (2^i.val)

noncomputable def buildAncestorStackJumpRow {n : ℕ} (T : RootedForest n) (L : ℕ)
    (v : Fin n) (depth : ℕ) (hdepth : depth=T.depth v) (stack : ℕ→Fin n)
    (hstack : ∀d≤T.depth v,stack d=T.ancestorAt v d) :
    Comp (StoredMarkedJumpRow T L v) :=
  Comp.bind (Comp.emitN .arrayWrite L (fun _ : Fin L=>v)) fun initial=>
    let run:=fillAncestorStackJumpRow depth stack (List.finRange L) initial
    have hc : ∀i,run.val i=T.ancestorUp v (2^i.val) := by
      intro i
      rw [fillAncestorStackJumpRow_val]
      simp only [List.mem_finRange,if_pos]
      rw [hdepth,hstack _ (Nat.sub_le _ _)]
      have ha:=(T.isAncestor_ancestorUp v (2^i.val)).2
      simpa only [T.depth_ancestorUp] using ha
    {val:=⟨run.val,hc⟩,trace:=run.trace}

theorem buildAncestorStackJumpRow_cost {n : ℕ} (T : RootedForest n) (L : ℕ)
    (v : Fin n) (depth : ℕ) (hdepth : depth=T.depth v) (stack : ℕ→Fin n)
    (hstack : ∀d≤T.depth v,stack d=T.ancestorAt v d) :
    (buildAncestorStackJumpRow T L v depth hdepth stack hstack).cost=5*L := by
  simp only [buildAncestorStackJumpRow,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change L+(fillAncestorStackJumpRow depth stack (List.finRange L) (fun _=>v)).cost=5*L
  rw [fillAncestorStackJumpRow_cost,List.length_finRange]
  omega

/-- The stack update for an actually visited vertex makes its entire active
prefix correct. No inactive stack entries are copied. -/
theorem ancestorStack_write {n : ℕ} (T : RootedForest n) (v : Fin n)
    (stack : ℕ→Fin n) (hstack : ∀d<T.depth v,stack d=T.ancestorAt v d) :
    ∀d≤T.depth v,Function.update stack (T.depth v) v d=T.ancestorAt v d := by
  intro d hd
  by_cases he : d=T.depth v
  · subst d;simp
  · rw [Function.update_of_ne he]
    exact hstack d (by omega)

theorem ancestorStack_child {n : ℕ} (T : RootedForest n) (v child : Fin n)
    (hp : T.parent child=some v) (stack : ℕ→Fin n)
    (hstack : ∀d≤T.depth v,stack d=T.ancestorAt v d) :
    ∀d<T.depth child,stack d=T.ancestorAt child d := by
  intro d hd
  have hdepth:=T.depth_parent child v hp
  have hle : d≤T.depth v:=by omega
  rw [hstack d hle,T.ancestorAt_parent hp hle]
abbrev StoredMarkedJumpCache {n : ℕ} (T : RootedForest n) (L : ℕ) :=
  (v : Fin n)→Option (StoredMarkedJumpRow T L v)

/-- A DFS shares one active ancestor-stack prefix and allocates rows solely at
marked vertices. The cache stores one optional row pointer per vertex. -/
noncomputable def storedMarkedJumpDfs {n : ℕ} (T : RootedForest n)
    (input : OrderedTreeInput T) (marked : Fin n→Bool) (L : ℕ) :
    ℕ→(v : Fin n)→(depth : ℕ)→(depth=T.depth v)→
      (stack : ℕ→Fin n)→(∀d<T.depth v,stack d=T.ancestorAt v d)→
      StoredMarkedJumpCache T L→Comp (StoredMarkedJumpCache T L)
  | 0,_,_,_,_,_,out=>Comp.pure out
  | fuel+1,v,depth,hdepth,stack,hstack,out=>
      Comp.bind (Comp.emit .arrayWrite
        (⟨Function.update stack depth v,rfl⟩ :
          {active : ℕ→Fin n // active=Function.update stack depth v})) fun active=>
        have ha : ∀d≤T.depth v,active.val d=T.ancestorAt v d := by
          rw [active.property,hdepth]
          exact ancestorStack_write T v stack hstack
        Comp.bind (Comp.emit .arrayRead
          (⟨marked v,rfl⟩ : {flag : Bool // flag=marked v})) fun flag=>
        Comp.bind (Comp.emit .branch flag) fun flag=>
        Comp.bind (if flag.val then
          Comp.bind (buildAncestorStackJumpRow T L v depth hdepth active.val ha) fun row=>
            Comp.emit .arrayWrite (Function.update out v (some row))
          else Comp.pure out) fun afterRow=>
        Comp.bind (Comp.emit .arrayRead
          (⟨input.childArray v,rfl⟩ : {children : List (Fin n) // children=input.childArray v})) fun childList=>
        Comp.bind (Comp.emit .wordAdd
          (⟨depth+1,rfl⟩ : {nextDepth : ℕ // nextDepth=depth+1})) fun nextDepth=>
          Comp.foldlM (fun cache (child : {c : Fin n // c∈childList.val})=>
            Comp.bind (Comp.emit .arrayRead child) fun actualChild=>
              have hc : actualChild.val∈children T v :=
                (congrArg (fun cs=>actualChild.val∈cs)
                  (childList.property.trans (input.childArray_eq v))).mp actualChild.property
              have hp := (mem_children_iff T v actualChild.val).mp hc
              have hd : nextDepth.val=T.depth actualChild.val := by
                rw [nextDepth.property,hdepth,T.depth_parent actualChild.val v hp]
              storedMarkedJumpDfs T input marked L fuel actualChild.val nextDepth.val hd active.val
                (ancestorStack_child T v actualChild.val hp active.val ha) cache)
            afterRow childList.val.attach
private theorem jumpFold_preserves {α C : Type} (step : C→α→Comp C)
    (items : List α) (P : C→Prop)
    (hstep : ∀x∈items,∀out,P out→P (step out x).val) (out : C) (hout : P out) :
    P (Comp.foldlM step out items).val := by
  exact Fold.preserves step items P hstep out hout

theorem storedMarkedJumpDfs_preserves {n : ℕ} (T : RootedForest n)
    (input : OrderedTreeInput T) (marked : Fin n→Bool) (L fuel : ℕ)
    (v : Fin n) (depth : ℕ) (hdepth : depth=T.depth v)
    (stack : ℕ→Fin n) (hstack : ∀d<T.depth v,stack d=T.ancestorAt v d)
    (out : StoredMarkedJumpCache T L) (p : Fin n) (hp : (out p).isSome=true) :
    ((storedMarkedJumpDfs T input marked L fuel v depth hdepth stack hstack out).val p).isSome=true := by
  induction fuel generalizing v depth stack out with
  | zero=>exact hp
  | succ fuel ih=>
      simp only [storedMarkedJumpDfs,Comp.bind_val',Comp.emit_val]
      apply jumpFold_preserves (P:=fun cache : StoredMarkedJumpCache T L=>(cache p).isSome=true)
      · intro child hchild cache hcache
        simp only [Comp.bind_val',Comp.emit_val]
        apply ih
        exact hcache
      · by_cases hm : marked v=true
        · simp only [hm,↓reduceIte,Comp.bind_val',Comp.emit_val]
          by_cases he : p=v
          · subst p;simp
          · rw [Function.update_of_ne he]
            exact hp
        · have hf : marked v=false:=by cases hh:marked v <;> simp_all
          simpa only [hf,Bool.false_eq_true,↓reduceIte,Comp.pure_val] using hp
private theorem jumpFold_eventually {α C : Type} (step : C→α→Comp C)
    (items : List α) (P : C→Prop)
    (hstep : ∀x∈items,∀out,P out→P (step out x).val) (out : C)
    (hout : P out ∨ ∃x∈items,∀cache,P (step cache x).val) :
    P (Comp.foldlM step out items).val := by
  exact Fold.eventually step items P hstep out hout

private theorem jumpDescendant_child {n : ℕ} (T : RootedForest n) (v p : Fin n)
    (ha : T.IsAncestor v p) (hne : p≠v) :
    ∃c,T.parent c=some v ∧ T.IsAncestor c p := by
  have hlt : T.depth v<T.depth p := by
    rcases lt_or_eq_of_le ha.1 with h|h
    · exact h
    · apply False.elim
      apply hne
      have hh:=ha.2
      rw [h,T.ancestorAt_depth] at hh
      exact hh
  let c:=T.ancestorAt p (T.depth v+1)
  have hc : T.IsAncestor c p:=T.isAncestor_ancestorAt (by omega)
  have hd : T.depth c=T.depth v+1:=T.depth_ancestorAt (by omega)
  refine ⟨c,?_,hc⟩
  cases hp : T.parent c with
  | none=>have hh:=T.depth_root c hp;omega
  | some parent=>
      have hpd:=T.depth_parent c parent hp
      have hpa:=T.isAncestor_trans (T.isAncestor_parent hp) hc
      have he : parent=v:=T.isAncestor_of_eq_depth hpa ha (by omega)
      exact congrArg some he


theorem storedMarkedJumpDfs_present {n : ℕ} (T : RootedForest n)
    (input : OrderedTreeInput T) (marked : Fin n→Bool) (L fuel : ℕ)
    (v : Fin n) (depth : ℕ) (hdepth : depth=T.depth v)
    (stack : ℕ→Fin n) (hstack : ∀d<T.depth v,stack d=T.ancestorAt v d)
    (out : StoredMarkedJumpCache T L) (p : Fin n)
    (hp : T.IsAncestor v p) (hmarked : marked p=true) (hf : n-T.depth v≤fuel) :
    ((storedMarkedJumpDfs T input marked L fuel v depth hdepth stack hstack out).val p).isSome=true := by
  induction fuel generalizing v depth stack out with
  | zero=>have hh:=T.depth_lt v;omega
  | succ fuel ih=>
      simp only [storedMarkedJumpDfs,Comp.bind_val',Comp.emit_val]
      apply jumpFold_eventually (P:=fun cache : StoredMarkedJumpCache T L=>(cache p).isSome=true)
      · intro child hchild cache hcache
        simp only [Comp.bind_val',Comp.emit_val]
        apply storedMarkedJumpDfs_preserves
        exact hcache
      · by_cases he : p=v
        · left
          subst p
          simp only [hmarked,↓reduceIte,Comp.bind_val',Comp.emit_val,Function.update_self,Option.isSome_some]
        · obtain ⟨c,hparent,hancestor⟩:=jumpDescendant_child T v p hp he
          have hc : c∈input.childArray v :=
            (input.childArray_eq v).symm ▸ (mem_children_iff T v c).mpr hparent
          right
          refine ⟨⟨c,hc⟩,List.mem_attach _ _,?_⟩
          intro cache
          simp only [Comp.bind_val',Comp.emit_val]
          apply ih
          · exact hancestor
          · have hd:=T.depth_parent c v hparent
            have hn:=T.depth_lt c
            omega
/-- Materialize only marked jump rows for the augmented forest, using the
actual retained child-array traversal and one shared ancestor stack. -/
noncomputable def buildStoredMarkedJumpRowsWithLevels {k : ℕ} (F : RootedForest k)
    (marked : Fin (k+1)→Bool) (L : ℕ) :
    Comp {table : Fin (k+1)→Fin L→Fin (k+1) //
      ∀p,marked p=true→∀i,table p i=F.augment.ancestorUp p (2^i.val)} :=
  Comp.bind (buildOrderedTreeInput F.augment) fun input=>
  Comp.bind (Comp.emitN .arrayWrite (k+1) (fun _ : ℕ=>Fin.last k)) fun stack=>
  Comp.bind (Comp.emitN .arrayWrite (k+1)
    (fun v : Fin (k+1)=>(none : Option (StoredMarkedJumpRow F.augment L v)))) fun initial=>
    have hs : ∀d<F.augment.depth (Fin.last k),stack d=F.augment.ancestorAt (Fin.last k) d := by
      intro d hd
      have hh:=F.augment_depth_last
      omega
    let run:=storedMarkedJumpDfs F.augment input marked L (k+1) (Fin.last k) 0
      (F.augment_depth_last.symm) stack hs initial
    have hp : ∀p,marked p=true→(run.val p).isSome=true := by
      intro p hm
      exact storedMarkedJumpDfs_present F.augment input marked L (k+1) (Fin.last k) 0
        F.augment_depth_last.symm stack hs initial p (F.augment_isAncestor_last p) hm (by omega)
    let table : Fin (k+1)→Fin L→Fin (k+1) :=
      fun p i=>((run.val p).map (fun row=>row.values i)).getD (Fin.last k)
    have correct : ∀p : Fin (k+1),marked p=true→∀i : Fin L,
        table p i=F.augment.ancestorUp p (2^i.val) := by
      intro p hm i
      have hsome:=hp p hm
      cases hrow : run.val p with
      | none=>simp only [hrow,Option.isSome_none,Bool.false_eq_true] at hsome
      | some row=>
          change ((run.val p).map (fun row=>row.values i)).getD (Fin.last k)=_
          rw [hrow]
          exact row.correct i
    {val:=⟨table,correct⟩,trace:=run.trace}
/-- Canonical reference; production passes the returned cached row count. -/
noncomputable def buildStoredMarkedJumpRows {k : ℕ} (F : RootedForest k)
    (marked : Fin (k+1)→Bool) :=
  buildStoredMarkedJumpRowsWithLevels F marked (Nat.log 2 (k+2)+1)

end SSSP.Primitives
