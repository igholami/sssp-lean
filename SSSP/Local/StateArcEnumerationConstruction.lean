import SSSP.Local.StateArcFiltering

/-! Actual complete radial arc enumeration from physical edge endpoints and
retained per-vertex copy buckets. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

 def appendStoredArcs : List (StoredArcRecord P) → List (StoredArcRecord P) → Comp (List (StoredArcRecord P))
  | [],tail => Comp.pure tail
  | r::rest,tail => Comp.bind (appendStoredArcs rest tail) fun out => Comp.emit .arrayWrite (r::out)
@[simp] theorem appendStoredArcs_val (xs ys : List (StoredArcRecord P)) :
    (appendStoredArcs P xs ys).val=xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendStoredArcs,Comp.bind_val',Comp.emit_val,ih]
@[simp] theorem appendStoredArcs_cost (xs ys : List (StoredArcRecord P)) :
    (appendStoredArcs P xs ys).cost=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendStoredArcs,Comp.bind_cost',Comp.emit_cost,ih]

noncomputable def buildEdgeArcList (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P)) :
    List (Fin G.m) → Comp (List (StoredArcRecord P))
  | [] => Comp.pure []
  | e::rest => Comp.bind (buildPhysicalEdgeArcs P tables copies e) fun front =>
      Comp.bind (buildEdgeArcList tables copies rest) fun tail => appendStoredArcs P front tail

 theorem buildEdgeArcList_mem (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hc : ∀v z,z∈copies v ↔ P.statePhys z=v) (edges : List (Fin G.m))
    (x y : StateVertex P) (kind : ArcKind G.m) :
    (x,y,kind)∈(buildEdgeArcList P tables copies edges).val ↔
      ∃e∈edges,kind∈edgeArcKinds e ∧ P.HasArc x y kind := by
  induction edges with
  | nil => simp [buildEdgeArcList,Comp.pure_val]
  | cons e rest ih =>
    simp only [buildEdgeArcList,Comp.bind_val',appendStoredArcs_val,List.mem_append,
      buildPhysicalEdgeArcs_mem P tables copies hc,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨d,hd,h⟩)
      · exact ⟨e,Or.inl rfl,h⟩
      · exact ⟨d,Or.inr hd,h⟩
    · rintro ⟨d,(rfl|hd),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨d,hd,h⟩

 def buildPhaseSwitchArcs : List (StateVertex P) → Comp (List (StoredArcRecord P))
  | [] => Comp.pure []
  | z::rest => Comp.bind (Comp.emit .arrayRead z.val.2.isInward) fun inward =>
      Comp.bind (Comp.emit .branch inward) fun inward =>
      Comp.bind (buildPhaseSwitchArcs rest) fun tail =>
        if inward then Comp.emit .arrayWrite ((z,P.outNativeState (P.statePhys z),.phaseSwitch)::tail)
        else Comp.pure tail


 theorem buildPhaseSwitchArcs_val (states : List (StateVertex P)) :
    (buildPhaseSwitchArcs P states).val=states.filterMap (fun z=>
      if z.val.2.isInward then some (z,P.outNativeState (P.statePhys z),ArcKind.phaseSwitch) else none) := by
  induction states with
  | nil => rfl
  | cons z rest ih =>
    simp only [buildPhaseSwitchArcs,Comp.bind_val',Comp.emit_val,ih,List.filterMap_cons]
    cases z.val.2.isInward <;> rfl

 theorem buildPhaseSwitchArcs_mem (states : List (StateVertex P)) (x y : StateVertex P) (kind : ArcKind G.m) :
    (x,y,kind)∈(buildPhaseSwitchArcs P states).val ↔
      x∈states ∧ kind=.phaseSwitch ∧ P.HasArc x y .phaseSwitch := by
  rw [buildPhaseSwitchArcs_val,List.mem_filterMap]
  constructor
  · rintro ⟨z,hz,he⟩
    by_cases hi : z.val.2.isInward=true
    · simp only [hi,if_pos,Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨hx,hy,hk⟩ := he
      subst x; subst y; subst kind
      exact ⟨hz,rfl,rfl,hi,rfl⟩
    · simp [hi] at he
  · rintro ⟨hx,hk,hphys,hi,hkind⟩
    have hy : P.outNativeState (P.statePhys x)=y := by
      apply Subtype.ext
      exact Prod.ext hphys hkind.symm
    exact ⟨x,hx,by simp only [show x.val.2.isInward=true from hi,if_pos,hy,hk]⟩

 theorem buildPhaseSwitchArcs_cost (states : List (StateVertex P)) :
    (buildPhaseSwitchArcs P states).cost ≤ 3*states.length := by
  induction states with
  | nil => rfl
  | cons z rest ih =>
    simp only [buildPhaseSwitchArcs,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
    cases z.val.2.isInward <;> simp [Comp.emit_cost,Comp.pure_cost,List.length_cons] <;> omega

noncomputable def buildStoredArcList (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (states : List (StateVertex P)) : Comp (List (StoredArcRecord P)) :=
  Comp.bind (buildEdgeArcList P tables copies (List.finRange G.m)) fun edges =>
    Comp.bind (buildPhaseSwitchArcs P states) fun switches => appendStoredArcs P edges switches

 theorem buildStoredArcList_complete (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hc : ∀v z,z∈copies v ↔ P.statePhys z=v) (states : List (StateVertex P)) (hs : ∀z,z∈states)
    (x y : StateVertex P) (kind : ArcKind G.m) :
    (x,y,kind)∈(buildStoredArcList P tables copies states).val ↔ P.HasArc x y kind := by
  simp only [buildStoredArcList,Comp.bind_val',appendStoredArcs_val,List.mem_append,
    buildEdgeArcList_mem P tables copies hc,buildPhaseSwitchArcs_mem,List.mem_finRange,true_and,hs]
  cases kind <;> simp [edgeArcKinds,List.mem_cons,HasArc]

noncomputable def enumerateStoredStateArcs (tables : StoredRadialTables P) :
    Comp {arcs : List (StoredArcRecord P) //∀x y kind,(x,y,kind)∈arcs ↔ P.HasArc x y kind} :=
  let copies := enumerateStateCopies P tables.coordinate tables.coordinate_eq tables.native tables.native_eq
  let states := decodeStateCopies P copies.val
  let buckets := buildStateCopyBuckets P copies.val
  let arcs := buildStoredArcList P tables buckets.val states.val
  ⟨⟨arcs.val,buildStoredArcList_complete P tables buckets.val (buildStateCopyBuckets_mem P copies.val)
      states.val (decodeStateCopies_complete P copies.val)⟩,
    copies.trace++states.trace++buckets.trace++arcs.trace⟩

end SSSP.Local
