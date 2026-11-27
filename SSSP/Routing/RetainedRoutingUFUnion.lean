import SSSP.Routing.RetainedRoutingUFRelabelCorrect

/-! Actual scalar-column union for the compressed routing instance. Component
member lists are erased specifications
     the implementation reads cached sizes,
walks next pointers, and splices the two lists in constant extra work. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Routing
open SSSP.Model SSSP.Primitives

/-- The five current column versions. There is no historical component-map
closure or member-list lookup in this runtime record. -/
structure RoutingUFColumns (capacity r : ℕ) (live : List (ScalarSpan capacity)) where
  comp : RetainedScalarArray capacity (Fin r) r
  next : RetainedScalarArray capacity (Fin r) r
  sizes : RetainedScalarArray capacity ℕ r
  heads : RetainedScalarArray capacity (Fin r) r
  tails : RetainedScalarArray capacity (Fin r) r
  compOwned : ScalarArrayOwnership live comp
  nextOwned : ScalarArrayOwnership live next
  sizesOwned : ScalarArrayOwnership live sizes
  headsOwned : ScalarArrayOwnership live heads
  tailsOwned : ScalarArrayOwnership live tails
  separate : [tails.span,heads.span,sizes.span,next.span,comp.span].Pairwise ScalarSpan.Disjoint
  numComps : ℕ

namespace RoutingUFColumns
variable {capacity r : ℕ} {live : List (ScalarSpan capacity)}

def ofState {reference : SmallLargeUF r} (state : RetainedRoutingUF r reference live) : RoutingUFColumns capacity r live where
  comp:=state.comp
  next:=state.next
  sizes:=state.sizes
  heads:=state.heads
  tails:=state.tails
  compOwned:=state.compOwned
  nextOwned:=state.nextOwned
  sizesOwned:=state.sizesOwned
  headsOwned:=state.headsOwned
  tailsOwned:=state.tailsOwned
  separate:=state.separate
  numComps:=state.numComps

theorem next_comp_disjoint (state : RoutingUFColumns capacity r live) : state.next.span.Disjoint state.comp.span :=by
  have pair := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp state.separate).2).2).2
  exact (List.pairwise_cons.mp pair).1 _ (by simp)

/-- Merge `small` into `big`, using sizes already returned by actual reads.
The erased caller proof will establish smaller-to-larger choice. The new chain
is small++big, matching the existing mathematical union specification. -/
noncomputable def merge (state : RoutingUFColumns capacity r live)
    (small big : Fin r) (smallSize bigSize : ℕ) : Comp (RoutingUFColumns capacity r live) :=by
  let sh:=readRetainedScalar state.heads state.headsOwned small
  let st:=readRetainedScalar state.tails state.tailsOwned small
  let bh:=readRetainedScalar state.heads state.headsOwned big
  let relabeled:=Comp.invoke fun _=>relabelRoutingChain state.next state.nextOwned smallSize sh.val big
    state.comp state.compOwned state.next_comp_disjoint
  have compOwned : ScalarArrayOwnership live relabeled.val.val :=by
    refine ⟨?_,state.compOwned.2⟩
    rw [relabeled.val.property]
    exact state.compOwned.1
  let next:=writeRetainedScalar state.next state.nextOwned st.val bh.val
  let heads:=writeRetainedScalar state.heads state.headsOwned big sh.val
  let total:=Comp.emit .wordAdd (smallSize+bigSize)
  let bigSizes:=writeRetainedScalar state.sizes state.sizesOwned big total.val
  let zero:=Comp.emit .wordAdd (0+0)
  let sizes:=writeRetainedScalar bigSizes.val (writeRetainedScalar_owned _ _ _ _) small zero.val
  let count:=Comp.emit .wordSub (state.numComps-1)
  let current : RoutingUFColumns capacity r live := {
    comp:=relabeled.val.val
    next:=next.val
    sizes:=sizes.val
    heads:=heads.val
    tails:=state.tails
    compOwned:=compOwned
    nextOwned:=writeRetainedScalar_owned _ _ _ _
    sizesOwned:=writeRetainedScalar_owned _ _ _ _
    headsOwned:=writeRetainedScalar_owned _ _ _ _
    tailsOwned:=state.tailsOwned
    numComps:=count.val
    separate:=by
      simp only [next,heads,sizes,bigSizes,writeRetainedScalar_span,relabeled,Comp.invoke_val]
      rw [(relabelRoutingChain _ _ _ _ _ _ _ _).val.property]
      exact state.separate }
  exact ⟨current,sh.trace++st.trace++bh.trace++relabeled.trace++next.trace++heads.trace++
    total.trace++bigSizes.trace++zero.trace++sizes.trace++count.trace⟩

structure UnionResult (capacity r : ℕ) (live : List (ScalarSpan capacity)) where
  merged : Bool
  winner : Fin r
  loser : Fin r
  current : RoutingUFColumns capacity r live

/-- Both decisions consume the returned comparison and returned branch value.
No member-list length or component-map function is evaluated by this body. -/
noncomputable def unite (state : RoutingUFColumns capacity r live) (u v : Fin r) :
    Comp (UnionResult capacity r live) :=by
  let cu:=readRetainedScalar state.comp state.compOwned u
  let cv:=readRetainedScalar state.comp state.compOwned v
  let compared:=Comp.wordEq cu.val.val cv.val.val
  let branch:=Comp.emit .branch compared.val
  let run : Comp (UnionResult capacity r live) :=if branch.val then
    Comp.pure ⟨false,cu.val,cv.val,state⟩
  else
    let a:=readRetainedScalar state.sizes state.sizesOwned cu.val
    let b:=readRetainedScalar state.sizes state.sizesOwned cv.val
    let comparedSize:=Comp.wordLe a.val b.val
    let branchSize:=Comp.emit .branch comparedSize.val
    let merged : Comp (UnionResult capacity r live) :=if branchSize.val then
      let result:=Comp.invoke fun _=>state.merge cu.val cv.val a.val b.val
      ⟨⟨true,cv.val,cu.val,result.val⟩,result.trace⟩
    else
      let result:=Comp.invoke fun _=>state.merge cv.val cu.val b.val a.val
      ⟨⟨true,cu.val,cv.val,result.val⟩,result.trace⟩
    ⟨merged.val,a.trace++b.trace++comparedSize.trace++branchSize.trace++merged.trace⟩
  exact ⟨run.val,cu.trace++cv.trace++compared.trace++branch.trace++run.trace⟩

end RoutingUFColumns
end SSSP.Routing
