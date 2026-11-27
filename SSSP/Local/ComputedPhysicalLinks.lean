import SSSP.Local.LocalSmallBranch
import SSSP.Primitives.TreeForest

/-! Actual arc-array reads produce certified physical links. The connectivity
lemma lifts paths within a returned node's terminal component to its children. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical

noncomputable def readPhysicalArcLinks {phys : Multigraph} (D : StateGraph phys) :
    List (Fin D.M)→Comp (List (PhysLink D))
  | []=>Comp.pure []
  | e::rest=>
      Comp.bindWith (Comp.emit .arrayRead (D.src e)) fun x hx=>
      Comp.bindWith (Comp.emit .arrayRead (D.dst e)) fun y hy=>
      Comp.bindWith (Comp.emit .arrayRead (D.len e)) fun weight hw=>
      Comp.bind (readPhysicalArcLinks D rest) fun tail=>
        Comp.emitN .arrayWrite 3
          (({x:=x,y:=y,weight:=weight,weight_nonneg:=by simpa only [hx,hw,Comp.emit_val] using D.len_nonneg e,
             certified:=by simpa only [hx,hy,hw,Comp.emit_val] using D.arc_feasible e} : PhysLink D)::tail)

@[simp] theorem readPhysicalArcLinks_val {phys : Multigraph} (D : StateGraph phys)
    (edges : List (Fin D.M)) :
    (readPhysicalArcLinks D edges).val=edges.map (fun e=>
      ({x:=D.src e,y:=D.dst e,weight:=D.len e,weight_nonneg:=D.len_nonneg e,
        certified:=D.arc_feasible e} : PhysLink D)) := by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
      change (({x:=D.src e,y:=D.dst e,weight:=D.len e,weight_nonneg:=D.len_nonneg e,certified:=D.arc_feasible e} : PhysLink D)::(readPhysicalArcLinks D rest).val)=_
      rw [ih,List.map_cons]

@[simp] theorem readPhysicalArcLinks_cost {phys : Multigraph} (D : StateGraph phys)
    (edges : List (Fin D.M)) : (readPhysicalArcLinks D edges).cost=6*edges.length := by
  induction edges with
  | nil=>rfl
  | cons e rest ih=>
      simp only [readPhysicalArcLinks,Comp.bindWith,Comp.cost,Comp.emit,Comp.bind,Comp.emitN,
        List.length_append,List.length_cons,List.length_nil,List.length_replicate]
      change (readPhysicalArcLinks D rest).trace.length=6*rest.length at ih
      omega

noncomputable def buildPhysicalArcLinks {phys : Multigraph} (D : StateGraph phys) :
    Comp (List (PhysLink D)):=readPhysicalArcLinks D (List.finRange D.M)

@[simp] theorem buildPhysicalArcLinks_val {phys : Multigraph} (D : StateGraph phys) :
    (buildPhysicalArcLinks D).val=allArcLinks D:=readPhysicalArcLinks_val D _

@[simp] theorem buildPhysicalArcLinks_cost {phys : Multigraph} (D : StateGraph phys) :
    (buildPhysicalArcLinks D).cost=6*D.M := by
  simp only [buildPhysicalArcLinks,readPhysicalArcLinks_cost,List.length_finRange]

 def physicalChildStep {phys : Multigraph} {D : StateGraph phys} {k : ℕ}
    (F : RootedForest k) (leaf : Fin D.N→Fin k) (links : List (PhysLink D))
    (C : Fin k) (bound : ℝ) (a b : Fin k) : Prop :=
  F.parent a=some C ∧ F.parent b=some C ∧
    ∃lk∈links,lk.weight≤bound ∧
      ((F.IsAncestor a (leaf lk.x) ∧ F.IsAncestor b (leaf lk.y)) ∨
       (F.IsAncestor b (leaf lk.x) ∧ F.IsAncestor a (leaf lk.y)))

private theorem child_unique {k : ℕ} (F : RootedForest k) (C a b v : Fin k)
    (ha : F.parent a=some C) (hb : F.parent b=some C)
    (hav : F.IsAncestor a v) (hbv : F.IsAncestor b v) : a=b :=
  F.isAncestor_of_eq_depth hav hbv ((F.depth_parent a C ha).trans (F.depth_parent b C hb).symm)

/-- An exact SCC component on the terminals below `C` supplies connecting
physical links for all its children. The output link array is read from arcs. -/
theorem physicalArcLinks_children_connected {phys : Multigraph} (D : StateGraph phys)
    {k : ℕ} (F : RootedForest k) (leaf : Fin D.N→Fin k) (C : Fin k)
    (P : Fin D.M→Prop) (bound : ℝ)
    (harc : ∀e,P e→D.len e≤bound)
    (hcomponent : ∀x,F.IsAncestor C (leaf x)→∀y,
      StateDirSCC D P x y ↔ F.IsAncestor C (leaf y))
    (hchild : ∀x,F.IsAncestor C (leaf x)→
      ∃c,F.parent c=some C ∧ F.IsAncestor c (leaf x))
    (hterminal : ∀c,F.parent c=some C→∃x,F.IsAncestor c (leaf x))
    (c1 c2 : Fin k) (hp1 : F.parent c1=some C) (hp2 : F.parent c2=some C) :
    Relation.ReflTransGen
      (physicalChildStep F leaf (buildPhysicalArcLinks D).val C bound) c1 c2 := by
  rw [buildPhysicalArcLinks_val]
  obtain ⟨x,hx⟩:=hterminal c1 hp1
  obtain ⟨y,hy⟩:=hterminal c2 hp2
  have hxC:=F.isAncestor_trans (F.isAncestor_parent hp1) hx
  have hyC:=F.isAncestor_trans (F.isAncestor_parent hp2) hy
  obtain ⟨⟨walk,hwalk⟩,hreturn⟩:=(hcomponent x hxC y).mpr hyC
  have lift : ∀{a b : Fin D.N} (q : D.Walk a b),StateWalkAllArcs P q→
      StateDirReach D P b x→∀ca cb,F.parent ca=some C→F.parent cb=some C→
      F.IsAncestor ca (leaf a)→F.IsAncestor cb (leaf b)→
      Relation.ReflTransGen (physicalChildStep F leaf (allArcLinks D) C bound) ca cb := by
    intro a b q
    induction q with
    | nil a=>
        intro _ _ ca cb hca hcb hla hlb
        have he:=child_unique F C ca cb (leaf a) hca hcb hla hlb
        subst cb
        exact Relation.ReflTransGen.refl
    | cons e hsrc hdst rest ih=>
        rename_i a b z
        intro hq hzx ca cb hca hcb hla hlz
        have haC:=F.isAncestor_trans (F.isAncestor_parent hca) hla
        have hxa:=(hcomponent x hxC a).mpr haC
        have hxb : StateDirSCC D P x b:=
          ⟨stateDirReach_trans hxa.1 ⟨.cons e hsrc hdst (.nil _),hq.1,trivial⟩,
           stateDirReach_trans ⟨rest,hq.2⟩ hzx⟩
        obtain ⟨cm,hcm,hlm⟩:=hchild b ((hcomponent x hxC b).mp hxb)
        apply Relation.ReflTransGen.head (b:=cm) ?_ (ih hq.2 hzx cm cb hcm hcb hlm hlz)
        refine ⟨hca,hcm,_,mem_allArcLinks D e,harc e hq.1,Or.inl ?_⟩
        exact ⟨hsrc ▸ hla,hdst ▸ hlm⟩
  exact lift walk hwalk hreturn c1 c2 hp1 hp2 hx hy

end SSSP.Local
