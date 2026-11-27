import SSSP.Outer.StoredNumericGridTables
import SSSP.Outer.WitnessedIndexedSeeds

/-! Actual block-indexed base sweeps retaining the attaining physical edge ID.
Native block IDs and ordinary physical columns are read from returned arrays. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}
  {tables : AuxEdgeTables D cert}
  (prep : StoredOuterGraphPreparation D cert hmst tables) (stars : PreparedNumericOuterStars prep)
  (columns : StoredNumericGridTables prep stars)

noncomputable def buildNumericIncomingWitnesses : Comp (Fin stars.blocks.size →
    WitnessedMinimum (Fin prep.edges.incidences.records.size)) :=
  let input := storedOuterSeedInput (hmst:=hmst) prep.edges.incidences
  let seed := buildWitnessMacroSeeds input.macroFlag input.source input.target columns.nativeBlock input.weight
  let graph := buildStoredAugmentedQuotientGraph prep.radial.state.network stars.blocks
  let values := propagateWitnessDAGMin graph.val (storedAugmentedQuotientGraph_isDAG prep.radial.state.network stars.blocks) seed.val
  ⟨values.val,seed.trace++graph.trace++values.trace⟩

 theorem buildNumericIncomingWitnesses_value (z : AugState D cert hmst) :
    WitnessedMinimum.value ((buildNumericIncomingWitnesses prep stars columns).val
      (stars.blocks.stateBlock (prep.special.index z)))=augI_0 D cert hmst z := by
  have hnative : columns.nativeBlock=(fun v =>stars.blocks.stateBlock
      (prep.special.index (.ord ((outerRadialParams D cert hmst).inNativeState v)))) :=
    funext columns.nativeBlock_state_eq
  have hval : witnessTableValue (buildNumericIncomingWitnesses prep stars columns).val=
      (buildStoredOuterIncomingValues prep.radial.state.network stars.blocks
        (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences)).val := by
    unfold buildNumericIncomingWitnesses buildStoredOuterIncomingValues
    simp only [propagateWitnessDAGMin_value,buildWitnessMacroSeeds_value]
    rw [hnative]
  exact (congrFun hval _).trans (buildStoredOuterIncomingValues_correct prep.radial.state.network
    stars.blocks (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences) z)

 theorem buildNumericIncomingWitnesses_origin (B : Fin stars.blocks.size) (w : ℝ)
    (e : Fin prep.edges.incidences.records.size)
    (h : (buildNumericIncomingWitnesses prep stars columns).val B=some (w,e)) :
    prep.edges.incidences.records[e.val].macroFlag=true ∧ prep.edges.incidences.records[e.val].weight=w := by
  let input := storedOuterSeedInput (hmst:=hmst) prep.edges.incidences
  let seed := (buildWitnessMacroSeeds input.macroFlag input.source input.target columns.nativeBlock input.weight).val
  obtain ⟨s,hs,_⟩ := propagateWitnessDAGMin_origin
    (buildStoredAugmentedQuotientGraph prep.radial.state.network stars.blocks).val
    (storedAugmentedQuotientGraph_isDAG prep.radial.state.network stars.blocks) seed B w e h
  have hh := buildWitnessMacroSeeds_origin input.macroFlag input.source input.target columns.nativeBlock input.weight s w e hs
  exact ⟨hh.1,hh.2.1⟩

noncomputable def readNumericPhysicalWitness
    (physical : Fin G.n → WitnessedMinimum (Fin prep.edges.incidences.records.size))
    (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    Comp (WitnessedMinimum (Fin prep.edges.incidences.records.size)) :=
  Comp.bind (Comp.emit .arrayRead (prep.ordinary.physical i)) fun v => Comp.emit .arrayRead (physical v)

@[simp] theorem readNumericPhysicalWitness_val
    (physical : Fin G.n → WitnessedMinimum (Fin prep.edges.incidences.records.size))
    (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    (readNumericPhysicalWitness prep physical i).val=physical (prep.ordinary.physical i) := rfl
@[simp] theorem readNumericPhysicalWitness_cost
    (physical : Fin G.n → WitnessedMinimum (Fin prep.edges.incidences.records.size))
    (i : Fin prep.ordinary.packing.arrays.inverse.size) :
    (readNumericPhysicalWitness prep physical i).cost=2 := rfl

noncomputable def buildNumericOutgoingWitnessSeeds : Comp (Fin stars.blocks.size →
    WitnessedMinimum (Fin prep.edges.incidences.records.size)) :=
  let input := storedOuterSeedInput (hmst:=hmst) prep.edges.incidences
  let physical := buildWitnessMacroSeeds input.macroFlag input.source input.target (fun v => v) input.weight
  let copied := buildDependentTable (readNumericPhysicalWitness prep physical.val)
  let seeds := buildWitnessIndexedSeeds columns.ordinaryBlock copied.val
  ⟨seeds.val,physical.trace++copied.trace++seeds.trace⟩

noncomputable def buildNumericOutgoingWitnesses : Comp (Fin stars.blocks.size →
    WitnessedMinimum (Fin prep.edges.incidences.records.size)) :=
  let seed := buildNumericOutgoingWitnessSeeds prep stars columns
  let graph := buildStoredAugmentedReverseQuotientGraph prep.radial.state.network stars.blocks
  let values := propagateWitnessDAGMin graph.val (storedAugmentedReverseQuotientGraph_isDAG prep.radial.state.network stars.blocks) seed.val
  ⟨values.val,seed.trace++graph.trace++values.trace⟩

 theorem buildNumericOutgoingWitnessSeeds_value :
    witnessTableValue (buildNumericOutgoingWitnessSeeds prep stars columns).val=
      (buildStoredOuterOutgoingSeeds stars.blocks
        (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences)).val := by
  let input := storedOuterSeedInput (hmst:=hmst) prep.edges.incidences
  let physical := (buildWitnessMacroSeeds input.macroFlag input.source input.target (fun v => v) input.weight).val
  let copied := (buildDependentTable (readNumericPhysicalWitness prep physical)).val
  let numeric := (buildMacroSeeds input.macroFlag input.source input.target (fun v => v) input.weight).val
  have hcopied : witnessTableValue copied=(fun i =>numeric (prep.ordinary.physical i)) := by
    funext i
    change WitnessedMinimum.value ((buildDependentTable (readNumericPhysicalWitness prep physical)).val i)=_
    rw [buildDependentTable_val,readNumericPhysicalWitness_val]
    exact congrFun (buildWitnessMacroSeeds_value input.macroFlag input.source input.target (fun v => v) input.weight) _
  have hnumeric : witnessTableValue (buildNumericOutgoingWitnessSeeds prep stars columns).val=
      (buildIndexedSeeds columns.ordinaryBlock (fun i =>numeric (prep.ordinary.physical i))).val := by
    change witnessTableValue (buildWitnessIndexedSeeds columns.ordinaryBlock copied).val=_
    rw [buildWitnessIndexedSeeds_value,hcopied]
  rw [hnumeric]
  funext B
  have hbounds : ∀lo : WithTop ℝ,
      lo≤(buildIndexedSeeds columns.ordinaryBlock (fun i =>numeric (prep.ordinary.physical i))).val B ↔
      lo≤(buildStoredOuterOutgoingSeeds stars.blocks input).val B := by
    intro lo
    rw [buildIndexedSeeds_correct,buildStoredOuterOutgoingSeeds_correct]
    constructor
    · intro h e y hm hB
      have hb : columns.ordinaryBlock (prep.ordinary.packing.index y)=B := by
        rw [columns.ordinaryBlock_state_eq]
        exact hB
      have hy := h (prep.ordinary.packing.index y) hb
      rw [prep.ordinary.physical_eq,Equiv.symm_apply_apply] at hy
      exact (buildStoredMacroSeeds_correct input (fun v => v) _ lo).mp hy e hm.1 hm.2
    · intro h i hi
      apply (buildStoredMacroSeeds_correct input (fun v => v) _ lo).mpr
      intro e he hinc
      apply h e (prep.ordinary.packing.index.symm i) ⟨he,by simpa only [prep.ordinary.physical_eq] using hinc⟩
      have hb := StoredNumericGridTables.ordinaryBlock_state_eq (prep:=prep) (stars:=stars) (out:=columns) (prep.ordinary.packing.index.symm i)
      simpa only [Equiv.apply_symm_apply,hi] using hb.symm
  exact le_antisymm ((hbounds _).mp (le_refl _)) ((hbounds _).mpr (le_refl _))

 theorem buildNumericOutgoingWitnesses_value (z : AugState D cert hmst) :
    WitnessedMinimum.value ((buildNumericOutgoingWitnesses prep stars columns).val
      (stars.blocks.stateBlock (prep.special.index z)))=augO_0 D cert hmst z := by
  have hval : witnessTableValue (buildNumericOutgoingWitnesses prep stars columns).val=
      (buildStoredOuterOutgoingValues prep.radial.state.network stars.blocks
        (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences)).val := by
    unfold buildNumericOutgoingWitnesses buildStoredOuterOutgoingValues
    rw [propagateWitnessDAGMin_value,buildNumericOutgoingWitnessSeeds_value]
  exact (congrFun hval _).trans (buildStoredOuterOutgoingValues_correct prep.radial.state.network
    stars.blocks (storedOuterSeedInput (hmst:=hmst) prep.edges.incidences) z)

 theorem buildNumericOutgoingWitnessSeeds_origin (B : Fin stars.blocks.size) (w : ℝ)
    (e : Fin prep.edges.incidences.records.size)
    (h : (buildNumericOutgoingWitnessSeeds prep stars columns).val B=some (w,e)) :
    prep.edges.incidences.records[e.val].macroFlag=true ∧ prep.edges.incidences.records[e.val].weight=w := by
  let input := storedOuterSeedInput (hmst:=hmst) prep.edges.incidences
  let physical := (buildWitnessMacroSeeds input.macroFlag input.source input.target (fun v => v) input.weight).val
  let copied := (buildDependentTable (readNumericPhysicalWitness prep physical)).val
  obtain ⟨i,hi,hvalue⟩ := buildWitnessIndexedSeeds_origin columns.ordinaryBlock copied B w e h
  have hp : physical (prep.ordinary.physical i)=some (w,e) := by
    simpa only [copied,buildDependentTable_val,readNumericPhysicalWitness_val] using hvalue
  have hh := buildWitnessMacroSeeds_origin input.macroFlag input.source input.target (fun v => v) input.weight _ w e hp
  exact ⟨hh.1,hh.2.1⟩

 theorem buildNumericOutgoingWitnesses_origin (B : Fin stars.blocks.size) (w : ℝ)
    (e : Fin prep.edges.incidences.records.size)
    (h : (buildNumericOutgoingWitnesses prep stars columns).val B=some (w,e)) :
    prep.edges.incidences.records[e.val].macroFlag=true ∧ prep.edges.incidences.records[e.val].weight=w := by
  obtain ⟨s,hs,_⟩ := propagateWitnessDAGMin_origin
    (buildStoredAugmentedReverseQuotientGraph prep.radial.state.network stars.blocks).val
    (storedAugmentedReverseQuotientGraph_isDAG prep.radial.state.network stars.blocks)
    (buildNumericOutgoingWitnessSeeds prep stars columns).val B w e h
  exact buildNumericOutgoingWitnessSeeds_origin prep stars columns s w e hs

 theorem buildNumericIncomingWitnesses_cost :
    (buildNumericIncomingWitnesses prep stars columns).cost≤
      10*stars.blocks.size+36*prep.radial.state.network.arcs.size+49*prep.edges.incidences.records.size+2 := by
  let input := storedOuterSeedInput (hmst:=hmst) prep.edges.incidences
  let seed := buildWitnessMacroSeeds input.macroFlag input.source input.target columns.nativeBlock input.weight
  let graph := buildStoredAugmentedQuotientGraph prep.radial.state.network stars.blocks
  have hs := buildWitnessMacroSeeds_cost input.macroFlag input.source input.target columns.nativeBlock input.weight
  have hg := buildStoredAugmentedQuotientGraph_cost prep.radial.state.network stars.blocks
  have hl := storedAugmentedQuotientGraph_arcs_le prep.radial.state.network stars.blocks
  change graph.val.l≤prep.radial.state.network.arcs.size at hl
  have hv := propagateWitnessDAGMin_cost graph.val
    (storedAugmentedQuotientGraph_isDAG prep.radial.state.network stars.blocks) seed.val
  unfold buildNumericIncomingWitnesses
  simp only [Comp.cost,List.length_append]
  change seed.cost+graph.cost+(propagateWitnessDAGMin graph.val _ seed.val).cost≤_
  change seed.cost≤stars.blocks.size+49*prep.edges.incidences.records.size+1 at hs
  change graph.cost≤stars.blocks.size+19*prep.radial.state.network.arcs.size at hg
  change (propagateWitnessDAGMin graph.val _ seed.val).cost≤8*stars.blocks.size+17*graph.val.l+1 at hv
  omega

 theorem buildNumericOutgoingWitnessSeeds_cost :
    (buildNumericOutgoingWitnessSeeds prep stars columns).cost≤
      G.n+49*prep.edges.incidences.records.size+stars.blocks.size+30*prep.ordinary.packing.arrays.inverse.size+2 := by
  let input := storedOuterSeedInput (hmst:=hmst) prep.edges.incidences
  let physical := buildWitnessMacroSeeds input.macroFlag input.source input.target (fun v => v) input.weight
  let copied := buildDependentTable (readNumericPhysicalWitness prep physical.val)
  have hp := buildWitnessMacroSeeds_cost input.macroFlag input.source input.target (fun v => v) input.weight
  have hc : copied.cost=4*prep.ordinary.packing.arrays.inverse.size := by
    rw [buildDependentTable_cost]
    simp only [readNumericPhysicalWitness_cost,List.map_const',List.sum_replicate,List.length_finRange,smul_eq_mul]
    omega
  have hs := buildWitnessIndexedSeeds_cost columns.ordinaryBlock copied.val
  unfold buildNumericOutgoingWitnessSeeds
  simp only [Comp.cost,List.length_append]
  change physical.cost+copied.cost+(buildWitnessIndexedSeeds columns.ordinaryBlock copied.val).cost≤_
  change physical.cost≤G.n+49*prep.edges.incidences.records.size+1 at hp
  omega

 theorem buildNumericOutgoingWitnesses_cost :
    (buildNumericOutgoingWitnesses prep stars columns).cost≤
      10*stars.blocks.size+36*prep.radial.state.network.arcs.size+49*prep.edges.incidences.records.size+
      G.n+30*prep.ordinary.packing.arrays.inverse.size+3 := by
  let seed := buildNumericOutgoingWitnessSeeds prep stars columns
  let graph := buildStoredAugmentedReverseQuotientGraph prep.radial.state.network stars.blocks
  have hs := buildNumericOutgoingWitnessSeeds_cost prep stars columns
  have hg := buildStoredAugmentedReverseQuotientGraph_cost prep.radial.state.network stars.blocks
  have hl := storedAugmentedReverseQuotientGraph_arcs_le prep.radial.state.network stars.blocks
  change graph.val.l≤prep.radial.state.network.arcs.size at hl
  have hv := propagateWitnessDAGMin_cost graph.val
    (storedAugmentedReverseQuotientGraph_isDAG prep.radial.state.network stars.blocks) seed.val
  unfold buildNumericOutgoingWitnesses
  simp only [Comp.cost,List.length_append]
  change seed.cost+graph.cost+(propagateWitnessDAGMin graph.val _ seed.val).cost≤_
  change graph.cost≤stars.blocks.size+19*prep.radial.state.network.arcs.size at hg
  change (propagateWitnessDAGMin graph.val _ seed.val).cost≤8*stars.blocks.size+17*graph.val.l+1 at hv
  change seed.cost≤_ at hs
  omega

noncomputable def readNumericBaseWitness {k : ℕ} {α : Type}
    (incoming outgoing : Fin k → WitnessedMinimum α) (B : Fin k) : Comp (WitnessedMinimum α) :=
  Comp.bind (Comp.emit .arrayRead (incoming B)) fun left =>
  Comp.bind (Comp.emit .arrayRead (outgoing B)) fun right => selectBaseWitness left right

@[simp] theorem readNumericBaseWitness_val {k : ℕ} {α : Type}
    (incoming outgoing : Fin k → WitnessedMinimum α) (B : Fin k) :
    (readNumericBaseWitness incoming outgoing B).val=(selectBaseWitness (incoming B) (outgoing B)).val := rfl
 theorem readNumericBaseWitness_cost {k : ℕ} {α : Type}
    (incoming outgoing : Fin k → WitnessedMinimum α) (B : Fin k) :
    (readNumericBaseWitness incoming outgoing B).cost≤9 := by
  have h := selectBaseWitness_cost (incoming B) (outgoing B)
  simp only [readNumericBaseWitness,Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  omega

structure StoredNumericBaseWitnesses where
  incoming : Fin stars.blocks.size → WitnessedMinimum (Fin prep.edges.incidences.records.size)
  outgoing : Fin stars.blocks.size → WitnessedMinimum (Fin prep.edges.incidences.records.size)
  base : Fin stars.blocks.size → WitnessedMinimum (Fin prep.edges.incidences.records.size)
  incoming_eq : ∀z,WitnessedMinimum.value (incoming (stars.blocks.stateBlock (prep.special.index z)))=augI_0 D cert hmst z
  outgoing_eq : ∀z,WitnessedMinimum.value (outgoing (stars.blocks.stateBlock (prep.special.index z)))=augO_0 D cert hmst z
  base_eq : ∀z,WitnessedMinimum.value (base (stars.blocks.stateBlock (prep.special.index z)))=augB_0 D cert hmst z
  incoming_origin : ∀B w e,incoming B=some (w,e) →
    prep.edges.incidences.records[e.val].macroFlag=true ∧ prep.edges.incidences.records[e.val].weight=w
  outgoing_origin : ∀B w e,outgoing B=some (w,e) →
    prep.edges.incidences.records[e.val].macroFlag=true ∧ prep.edges.incidences.records[e.val].weight=w
  base_origin : ∀B w e,base B=some (w,e) →
    prep.edges.incidences.records[e.val].macroFlag=true ∧ prep.edges.incidences.records[e.val].weight=w

noncomputable def buildStoredNumericBaseWitnesses : Comp (StoredNumericBaseWitnesses prep stars) := by
  let incoming := buildNumericIncomingWitnesses prep stars columns
  let outgoing := buildNumericOutgoingWitnesses prep stars columns
  let base := buildDependentTable (readNumericBaseWitness incoming.val outgoing.val)
  have hbase : ∀B,base.val B=(selectBaseWitness (incoming.val B) (outgoing.val B)).val := by
    intro B
    rw [buildDependentTable_val,readNumericBaseWitness_val]
  exact {
    val := {
      incoming := incoming.val
      outgoing := outgoing.val
      base := base.val
      incoming_eq := buildNumericIncomingWitnesses_value prep stars columns
      outgoing_eq := buildNumericOutgoingWitnesses_value prep stars columns
      base_eq := by
        intro z
        rw [hbase,selectBaseWitness_value,buildNumericIncomingWitnesses_value,buildNumericOutgoingWitnesses_value]
        rfl
      incoming_origin := buildNumericIncomingWitnesses_origin prep stars columns
      outgoing_origin := buildNumericOutgoingWitnesses_origin prep stars columns
      base_origin := by
        intro B w e he
        have selected := selectBaseWitness_origin (incoming.val B) (outgoing.val B) w e ((hbase B).symm.trans he)
        rcases selected with hi | ho
        · exact buildNumericIncomingWitnesses_origin prep stars columns B w e hi
        · exact buildNumericOutgoingWitnesses_origin prep stars columns B w e ho }

    trace := incoming.trace++outgoing.trace++base.trace }

 theorem buildStoredNumericBaseWitnesses_cost :
    (buildStoredNumericBaseWitnesses prep stars columns).cost≤
      31*stars.blocks.size+72*prep.radial.state.network.arcs.size+98*prep.edges.incidences.records.size+
        G.n+30*prep.ordinary.packing.arrays.inverse.size+5 := by
  let incoming := buildNumericIncomingWitnesses prep stars columns
  let outgoing := buildNumericOutgoingWitnesses prep stars columns
  have hi := buildNumericIncomingWitnesses_cost prep stars columns
  have ho := buildNumericOutgoingWitnesses_cost prep stars columns
  have hb : (buildDependentTable (readNumericBaseWitness incoming.val outgoing.val)).cost≤11*stars.blocks.size := by
    rw [buildDependentTable_cost]
    have hsum : ∀bs : List (Fin stars.blocks.size),
        (bs.map (fun B => (readNumericBaseWitness incoming.val outgoing.val B).cost)).sum≤9*bs.length := by
      intro bs
      induction bs with
      | nil => simp
      | cons B rest ih =>
          have hh := readNumericBaseWitness_cost incoming.val outgoing.val B
          simp only [List.map_cons,List.sum_cons,List.length_cons]
          omega
    have hh := hsum (List.finRange stars.blocks.size)
    rw [List.length_finRange] at hh
    omega
  unfold buildStoredNumericBaseWitnesses
  simp only [Comp.cost,List.length_append]
  change incoming.cost+outgoing.cost+(buildDependentTable (readNumericBaseWitness incoming.val outgoing.val)).cost≤_
  change incoming.cost≤_ at hi
  change outgoing.cost≤_ at ho
  omega

def StoredNumericBaseWitnesses.view (values : StoredNumericBaseWitnesses prep stars) : OuterBaseValues D cert hmst where
  incoming := fun z => WitnessedMinimum.value (values.incoming (stars.blocks.stateBlock (prep.special.index z)))
  outgoing := fun z => WitnessedMinimum.value (values.outgoing (stars.blocks.stateBlock (prep.special.index z)))
  base := fun z => WitnessedMinimum.value (values.base (stars.blocks.stateBlock (prep.special.index z)))
  incoming_eq := funext values.incoming_eq
  outgoing_eq := funext values.outgoing_eq
  base_eq := funext values.base_eq

end SSSP.Outer
