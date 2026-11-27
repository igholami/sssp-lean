import SSSP.Outer.OuterGlobalEvents

/-! Costs of the actual global event scans, concatenations and endpoint
relabeling. Window and global-search factors are retained explicitly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  (p : OuterGridPreparation D cert hmst) {n : ℕ} (index : AugState D cert hmst ≃ Fin n)
  (parts : StoredOuterPartPartition (mkOuterGridCtxOf D cert hmst p.inputs) index)
  (terminals : OuterGlobalTerminals p index parts)

 theorem buildOuterAlignedClasses_length (trees : OuterBlockSelections D cert hmst)
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (buildOuterAlignedClasses p index trees blocks).val.length ≤
      (blocks.map (fun B => (trees B).selected.length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    unfold buildOuterAlignedClasses
    simp only [appendClassifiedEvents_val,List.length_append,Comp.emit_val,List.map_cons,List.sum_cons]
    split
    · have h := buildOuterNamedBlockClasses_length p index B (by assumption) (trees B).selected
      omega
    · simp only [Comp.pure_val,List.length_nil]
      omega

 theorem buildOuterAlignedClasses_cost (trees : OuterBlockSelections D cert hmst)
    (blocks : List (Fin (outerRadialParams D cert hmst).numBlocks)) :
    (buildOuterAlignedClasses p index trees blocks).cost ≤
      2*blocks.length+(48+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*
        (blocks.map (fun B => (trees B).selected.length)).sum := by
  induction blocks with
  | nil => rfl
  | cons B rest ih =>
    unfold buildOuterAlignedClasses
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    split
    · rename_i hal
      have hflag : p.inputs.aligned B=true := hal
      have hc := buildOuterNamedBlockClasses_cost p index B hflag (trees B).selected
      have hl := buildOuterNamedBlockClasses_length p index B hflag (trees B).selected
      change 1+1+(buildOuterNamedBlockClasses p index B hflag (trees B).selected).cost+
        (buildOuterAlignedClasses p index trees rest).cost+
        (appendClassifiedEvents (buildOuterNamedBlockClasses p index B hflag (trees B).selected).val
          (buildOuterAlignedClasses p index trees rest).val).cost ≤ _
      rw [appendClassifiedEvents_cost]
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      nlinarith
    · change 1+1+0+(buildOuterAlignedClasses p index trees rest).cost+
        (appendClassifiedEvents [] (buildOuterAlignedClasses p index trees rest).val).cost ≤ _
      rw [appendClassifiedEvents_cost]
      simp only [List.length_nil,List.length_cons,List.map_cons,List.sum_cons]
      nlinarith

@[simp] theorem buildOuterCorridorClasses_length (cuts : List (Fin G.m))
    (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    (buildOuterCorridorClasses p n cuts hcuts).val.length=cuts.length := by
  have h := congrArg List.length (buildOuterCorridorClasses_originals p n cuts hcuts)
  simpa only [List.length_map] using h

@[simp] theorem relabelOuterGlobalEvents_length
    (mapping : Fin (n+G.n) → Fin (terminals.partition.size+G.n))
    (events : List (ClassifiedJoinRecord p.support.grid (n+G.n))) :
    (relabelOuterGlobalEvents terminals mapping events).val.length=events.length := by
  induction events with
  | nil => rfl
  | cons e rest ih => simp only [relabelOuterGlobalEvents,Comp.bind_val',Comp.emit_val,List.length_cons,ih]

 theorem buildOuterGlobalEvents_length
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).val.length ≤
      n+cuts.length+((List.finRange _).map (fun B => (terminals.trees B).selected.length)).sum := by
  have ha := buildOuterActivationClasses_length p index threshold hthreshold (List.finRange n)
  have hb := buildOuterAlignedClasses_length p index terminals.trees (List.finRange _)
  simp only [List.length_finRange] at ha
  unfold buildOuterGlobalEvents
  simp only [Comp.bind_val',relabelOuterGlobalEvents_length,appendClassifiedEvents_val,List.length_append,
    buildOuterCorridorClasses_length]
  omega

 theorem buildOuterGlobalEvents_cost
    (threshold : Fin n → WithTop ℝ)
    (hthreshold : ∀v,threshold v=augTheta D cert hmst (index.symm v))
    (cuts : List (Fin G.m)) (hcuts : ∀e∈cuts,e∈D.cutEdges) :
    (buildOuterGlobalEvents p index parts terminals threshold hthreshold cuts hcuts).cost ≤
      (75+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*n+
      (50+32*(Nat.clog 2 (p.support.grid.len+2)+1))*cuts.length+
      (61+32*(Nat.clog 2 (5*outerFExp D cert+3)+1))*
        ((List.finRange _).map (fun B => (terminals.trees B).selected.length)).sum+
      7*G.n+2*(outerRadialParams D cert hmst).numBlocks := by
  let activations := buildOuterActivationClasses p index threshold hthreshold (List.finRange n)
  let corridors := buildOuterCorridorClasses p n cuts hcuts
  let blocks := buildOuterAlignedClasses p index terminals.trees (List.finRange _)
  let first := appendClassifiedEvents activations.val corridors.val
  let events := appendClassifiedEvents first.val blocks.val
  let mapping := buildOuterTerminalEndpointMap terminals
  have ha := buildOuterActivationClasses_cost p index threshold hthreshold (List.finRange n)
  have hal := buildOuterActivationClasses_length p index threshold hthreshold (List.finRange n)
  have hc := buildOuterCorridorClasses_cost p n cuts hcuts
  have hcl := buildOuterCorridorClasses_length p (n := n) cuts hcuts
  have hb := buildOuterAlignedClasses_cost p index terminals.trees (List.finRange _)
  have hbl := buildOuterAlignedClasses_length p index terminals.trees (List.finRange _)
  have hm := buildOuterTerminalEndpointMap_cost terminals
  have hf := appendClassifiedEvents_cost activations.val corridors.val
  have he := appendClassifiedEvents_cost first.val blocks.val
  have hr := relabelOuterGlobalEvents_cost terminals mapping.val events.val
  have hfl : first.val.length=activations.val.length+corridors.val.length := by
    rw [appendClassifiedEvents_val,List.length_append]
  have hel : events.val.length=activations.val.length+corridors.val.length+blocks.val.length := by
    rw [appendClassifiedEvents_val,List.length_append,hfl]
  change activations.cost≤_ at ha
  change activations.val.length≤_ at hal
  change corridors.cost≤_ at hc
  change corridors.val.length=_ at hcl
  change blocks.cost≤_ at hb
  change blocks.val.length≤_ at hbl
  change mapping.cost≤_ at hm
  change first.cost=_ at hf
  change events.cost=_ at he
  simp only [List.length_finRange] at ha hal hb
  rw [hfl] at he
  rw [hel] at hr
  unfold buildOuterGlobalEvents
  simp only [Comp.bind_cost']
  change activations.cost+(corridors.cost+(blocks.cost+(first.cost+(events.cost+
    (mapping.cost+(relabelOuterGlobalEvents terminals mapping.val events.val).cost))))) ≤ _
  nlinarith

end SSSP.Outer
