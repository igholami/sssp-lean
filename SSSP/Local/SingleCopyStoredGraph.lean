import SSSP.Local.LocalSmallBranch
import SSSP.Primitives.BucketConstruction

/-! Actual endpoint/length arrays and bucketed adjacency for the small branch's
single-copy bidirected graph. The physical projection is the vertex ID itself. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable (G : PosGraph)
abbrev SingleCopyArcRecord := Fin G.n×Fin G.n×ℝ

def singleCopyArcValue (i : Fin (2*G.m)) : SingleCopyArcRecord G :=
  ((singleCopyStateGraph G).src i,(singleCopyStateGraph G).dst i,(singleCopyStateGraph G).len i)

def readSingleCopyArc (i : Fin (2*G.m)) : Comp (SingleCopyArcRecord G) :=
  let left:=Comp.emit .wordCmp (decide (i.val<G.m))
  let branch:=Comp.emit .branch left.val
  let run:=if h : branch.val=true then
      let e : Fin G.m:=⟨i.val,of_decide_eq_true h⟩
      Comp.bind (Comp.emit .arrayRead (G.u e)) fun u=>
      Comp.bind (Comp.emit .arrayRead (G.v e)) fun v=>
      Comp.bind (Comp.emit .arrayRead (G.w e)) fun weight=>Comp.pure (u,v,weight)
    else
      let edge:=Comp.emit .wordSub (i.val-G.m)
      have hi : edge.val<G.m := by
        change i.val-G.m<G.m
        have hh:=i.isLt
        omega
      let e : Fin G.m:=⟨edge.val,hi⟩
      Comp.bind (Comp.emit .arrayRead (G.v e)) fun u=>
      Comp.bind (Comp.emit .arrayRead (G.u e)) fun v=>
      Comp.bind (Comp.emit .arrayRead (G.w e)) fun weight=>
        ⟨(u,v,weight),edge.trace⟩
  ⟨run.val,left.trace++branch.trace++run.trace⟩

@[simp] theorem readSingleCopyArc_val (i : Fin (2*G.m)) : (readSingleCopyArc G i).val=singleCopyArcValue G i := by
  unfold readSingleCopyArc
  simp only [Comp.emit_val]
  by_cases h : i.val<G.m <;>
    simp [h,Comp.bind_val',Comp.emit_val,Comp.pure_val,singleCopyArcValue,singleCopyStateGraph]

 theorem readSingleCopyArc_cost (i : Fin (2*G.m)) : (readSingleCopyArc G i).cost≤6 := by
  by_cases h : i.val<G.m <;>
    simp [readSingleCopyArc,h,Comp.cost,Comp.emit,Comp.bind,Comp.pure]

def copySingleCopyArcs : List (Fin (2*G.m))→(Fin (2*G.m)→SingleCopyArcRecord G)→Comp (Fin (2*G.m)→SingleCopyArcRecord G)
  | [],out=>Comp.pure out
  | i::rest,out=>Comp.bind (readSingleCopyArc G i) fun record=>
      Comp.bind (Comp.emitN .arrayWrite 3 (Function.update out i record)) fun next=>copySingleCopyArcs rest next

 theorem copySingleCopyArcs_val (nodes : List (Fin (2*G.m))) (out : Fin (2*G.m)→SingleCopyArcRecord G) (i : Fin (2*G.m)) :
    (copySingleCopyArcs G nodes out).val i=if i∈nodes then singleCopyArcValue G i else out i := by
  induction nodes generalizing out with
  | nil=>rfl
  | cons j rest ih=>
    simp only [copySingleCopyArcs,Comp.bind_val',Comp.emitN_val,readSingleCopyArc_val,ih]
    by_cases hm : i∈rest
    · simp [hm]
    · by_cases he : i=j
      · subst j;simp [hm]
      · simp [hm,he,Function.update_of_ne he]

 theorem copySingleCopyArcs_cost (nodes : List (Fin (2*G.m))) (out : Fin (2*G.m)→SingleCopyArcRecord G) :
    (copySingleCopyArcs G nodes out).cost≤9*nodes.length := by
  induction nodes generalizing out with
  | nil=>rfl
  | cons i rest ih=>
    have hread:=readSingleCopyArc_cost G i
    simp only [copySingleCopyArcs,Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
    have hrest:=ih (Function.update out i (readSingleCopyArc G i).val)
    simp only [List.length_cons]
    omega

noncomputable def buildSingleCopyArcTable :
    Comp {table : Fin (2*G.m)→SingleCopyArcRecord G //∀i,table i=singleCopyArcValue G i} :=
  let zero:=Comp.emit .realZero (0 : ℝ)
  let vertex : Fin G.n:=⟨0,G.n_pos⟩
  let initial:=Comp.emitN .arrayWrite (6*G.m) (fun _ : Fin (2*G.m)=>(vertex,vertex,zero.val))
  let run:=copySingleCopyArcs G (List.finRange (2*G.m)) initial.val
  ⟨⟨run.val,by intro i;rw [copySingleCopyArcs_val];exact if_pos (List.mem_finRange i)⟩,
    zero.trace++initial.trace++run.trace⟩

 theorem buildSingleCopyArcTable_cost : (buildSingleCopyArcTable G).cost≤24*G.m+1 := by
  have hc:=copySingleCopyArcs_cost G (List.finRange (2*G.m)) (fun _=>(⟨0,G.n_pos⟩,⟨0,G.n_pos⟩,(0:ℝ)))
  simp only [List.length_finRange] at hc
  simp only [buildSingleCopyArcTable,Comp.cost,List.length_append,Comp.emit,Comp.emitN,
    List.length_cons,List.length_nil,List.length_replicate]
  change 1+6*G.m+(copySingleCopyArcs G (List.finRange (2*G.m)) _).cost≤_
  exact Nat.le_trans (Nat.add_le_add_left hc _) (by omega)
end SSSP.Local
