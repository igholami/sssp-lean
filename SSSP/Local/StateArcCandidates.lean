import SSSP.Local.StateGraph

/-! Actual bounded cross products of copy lists for physical edge candidates. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model RadialParams
variable {G : PosGraph} (P : RadialParams G)
abbrev StoredArcRecord := StateVertex P × StateVertex P × ArcKind G.m

 def addTargetCandidates (kind : ArcKind G.m) (source : StateVertex P) :
    List (StateVertex P) → List (StoredArcRecord P) → Comp (List (StoredArcRecord P))
  | [],out => Comp.pure out
  | target::rest,out => Comp.bind (Comp.emit .arrayWrite ((source,target,kind)::out))
      (addTargetCandidates kind source rest)

@[simp] theorem addTargetCandidates_val (kind : ArcKind G.m) (source : StateVertex P)
    (targets : List (StateVertex P)) (out : List (StoredArcRecord P)) :
    (addTargetCandidates P kind source targets out).val =
      targets.reverse.map (fun target => (source,target,kind)) ++ out := by
  induction targets generalizing out with
  | nil => rfl
  | cons target rest ih =>
    simp [addTargetCandidates,Comp.bind_val',Comp.emit_val,ih,List.reverse_cons,List.map_append,List.append_assoc]

@[simp] theorem addTargetCandidates_cost (kind : ArcKind G.m) (source : StateVertex P)
    (targets : List (StateVertex P)) (out : List (StoredArcRecord P)) :
    (addTargetCandidates P kind source targets out).cost=targets.length := by
  induction targets generalizing out with
  | nil => rfl
  | cons target rest ih => simp [addTargetCandidates,Comp.bind_cost',Comp.emit_cost,ih,Nat.add_comm]

 def addSourceCandidates (kind : ArcKind G.m) (targets : List (StateVertex P)) :
    List (StateVertex P) → List (StoredArcRecord P) → Comp (List (StoredArcRecord P))
  | [],out => Comp.pure out
  | source::rest,out => Comp.bind (addTargetCandidates P kind source targets out)
      (addSourceCandidates kind targets rest)

@[simp] theorem addSourceCandidates_val (kind : ArcKind G.m)
    (targets sources : List (StateVertex P)) (out : List (StoredArcRecord P)) :
    (addSourceCandidates P kind targets sources out).val =
      sources.reverse.flatMap (fun source => targets.reverse.map (fun target => (source,target,kind))) ++ out := by
  induction sources generalizing out with
  | nil => rfl
  | cons source rest ih =>
    simp [addSourceCandidates,Comp.bind_val',ih,List.reverse_cons,List.flatMap_append,List.append_assoc]

@[simp] theorem addSourceCandidates_cost (kind : ArcKind G.m)
    (targets sources : List (StateVertex P)) (out : List (StoredArcRecord P)) :
    (addSourceCandidates P kind targets sources out).cost=sources.length*targets.length := by
  induction sources generalizing out with
  | nil => simp [addSourceCandidates,Comp.pure_cost]
  | cons source rest ih =>
    simp [addSourceCandidates,Comp.bind_cost',ih,Nat.add_mul,Nat.add_comm]

 def addKindCandidates (sources targets : List (StateVertex P)) :
    List (ArcKind G.m) → List (StoredArcRecord P) → Comp (List (StoredArcRecord P))
  | [],out => Comp.pure out
  | kind::rest,out => Comp.bind (addSourceCandidates P kind targets sources out)
      (addKindCandidates sources targets rest)

@[simp] theorem addKindCandidates_val (sources targets : List (StateVertex P))
    (kinds : List (ArcKind G.m)) (out : List (StoredArcRecord P)) :
    (addKindCandidates P sources targets kinds out).val = kinds.reverse.flatMap (fun kind =>
      sources.reverse.flatMap (fun source => targets.reverse.map (fun target => (source,target,kind)))) ++ out := by
  induction kinds generalizing out with
  | nil => rfl
  | cons kind rest ih =>
    simp [addKindCandidates,Comp.bind_val',ih,List.reverse_cons,List.flatMap_append,List.append_assoc]

@[simp] theorem addKindCandidates_cost (sources targets : List (StateVertex P))
    (kinds : List (ArcKind G.m)) (out : List (StoredArcRecord P)) :
    (addKindCandidates P sources targets kinds out).cost=kinds.length*sources.length*targets.length := by
  induction kinds generalizing out with
  | nil => simp [addKindCandidates,Comp.pure_cost]
  | cons kind rest ih =>
    simp only [addKindCandidates,Comp.bind_cost',addSourceCandidates_cost,ih,List.length_cons]
    ring

 theorem addKindCandidates_mem (sources targets : List (StateVertex P))
    (kinds : List (ArcKind G.m)) (out : List (StoredArcRecord P)) (x y : StateVertex P) (kind : ArcKind G.m) :
    (x,y,kind)∈(addKindCandidates P sources targets kinds out).val ↔
      (x,y,kind)∈out ∨ (x∈sources ∧ y∈targets ∧ kind∈kinds) := by
  rw [addKindCandidates_val]
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_reverse,Prod.mk.injEq]
  constructor
  · rintro (⟨k,hk,z,hz,t,ht,hx,hy,hkind⟩ | ho)
    · subst z; subst t; subst k
      exact Or.inr ⟨hz,ht,hk⟩
    · exact Or.inl ho
  · rintro (ho | ⟨hx,hy,hk⟩)
    · exact Or.inr ho
    · exact Or.inl ⟨kind,hk,x,hx,y,hy,rfl,rfl,rfl⟩

end SSSP.Local
