import SSSP.Auxiliary.OwnerFamilyTopology
import SSSP.Auxiliary.OwnerFamilyNumerical
import SSSP.Auxiliary.OwnerTreeGapCorrectness

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
  (data : PhysicalOwnerPreprocessing (D := D) (cert := cert))
  {hmst : T.IsMST} (topology : OwnerFamilyTopology data hmst)

noncomputable def readOwnerFamilyVertices (f : Fin topology.groups.size) :
    List (Fin (topology.familySize f)) → Comp (List (Fin (auxGraph D cert).n))
  | [] => Comp.pure []
  | i::rest =>
      Comp.bind (Comp.emit .arrayRead (data.catalog.rep (topology.familyOrder f i))) fun vertex =>
      Comp.bind (readOwnerFamilyVertices f rest) fun tail =>
        Comp.emit .arrayWrite (vertex::tail)

theorem readOwnerFamilyVertices_val (f : Fin topology.groups.size)
    (positions : List (Fin (topology.familySize f))) :
    (readOwnerFamilyVertices data topology f positions).val =
      positions.map (fun i=>data.catalog.rep (topology.familyOrder f i)) := by
  induction positions with
  | nil => rfl
  | cons i rest ih =>
      simp only [readOwnerFamilyVertices,Comp.bind_val',Comp.emit_val,ih,List.map_cons]

theorem readOwnerFamilyVertices_cost (f : Fin topology.groups.size)
    (positions : List (Fin (topology.familySize f))) :
    (readOwnerFamilyVertices data topology f positions).cost=2*positions.length := by
  induction positions with
  | nil => rfl
  | cons i rest ih =>
      simp only [readOwnerFamilyVertices,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons]
      omega

structure OwnerFamilyGapArray (f : Fin topology.groups.size) where
  registers : Array Comp.SignedReal
  size_eq : registers.size=topology.familySize f-1
  values : registers.toList.map Comp.SignedReal.val =
    adjacentGapValues (D_T (auxMST D cert))
      (familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2)

noncomputable def buildOwnerFamilyGapArray
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀v,rootDistances v=auxR D cert v) (f : Fin topology.groups.size) :
    Comp (OwnerFamilyGapArray data topology f) :=
  let vertices := readOwnerFamilyVertices data topology f (List.finRange (topology.familySize f))
  have hv : vertices.val=familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2 :=
    (readOwnerFamilyVertices_val data topology f _).trans (topology.familyOrder_reps f)
  Comp.bind (⟨⟨vertices.val,hv⟩,vertices.trace⟩ :
    Comp {vs : List (Fin (auxGraph D cert).n) //
      vs=familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2}) fun actual =>
    let query := readSignedTreeGap index rootDistances
    let run := appendSignedGaps query actual.val #[]
    have hs : run.val.toList.map Comp.SignedReal.val =
        adjacentGapValues (D_T (auxMST D cert)) actual.val := by
      simpa using appendSignedGaps_denote query (D_T (auxMST D cert))
        (readSignedOwnerGap_all D cert index rootDistances hd) actual.val #[]
    have hlen : actual.val.length=topology.familySize f := by
      rw [actual.property,←topology.familyOrder_reps]
      simp
    { val := ⟨run.val,by
        have h := congrArg List.length hs
        simpa only [List.length_map,Array.length_toList,adjacentGapValues_length,hlen] using h,
        by rw [actual.property] at hs; exact hs⟩
      trace := run.trace }

theorem buildOwnerFamilyGapArray_cost
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀v,rootDistances v=auxR D cert v) (f : Fin topology.groups.size) :
    (buildOwnerFamilyGapArray data topology index rootDistances hd f).cost ≤
      (20*treeQueryOverhead+10)*topology.familySize f := by
  let query := readSignedTreeGap index rootDistances
  let vertices := (readOwnerFamilyVertices data topology f (List.finRange (topology.familySize f))).val
  have hv : vertices.length=topology.familySize f := by
    dsimp only [vertices]
    rw [readOwnerFamilyVertices_val]
    simp
  have hq := appendSignedGaps_cost query (20*treeQueryOverhead+7)
    (readSignedTreeGap_cost index rootDistances) vertices #[]
  rw [hv] at hq
  have hn : topology.familySize f-1≤topology.familySize f := Nat.sub_le _ _
  have hm := Nat.mul_le_mul_left (20*treeQueryOverhead+8) hn
  unfold buildOwnerFamilyGapArray
  simp only [Comp.bind_cost']
  change (readOwnerFamilyVertices data topology f (List.finRange (topology.familySize f))).cost+
    (appendSignedGaps query vertices #[]).cost≤_
  rw [readOwnerFamilyVertices_cost,List.length_finRange]
  nlinarith

/-- Mathematical denotation of a retained gap register. Runtime signed programs
read its two components and never evaluate this subtraction. -/
noncomputable def OwnerFamilyGapArray.denote {f : Fin topology.groups.size}
    (gaps : OwnerFamilyGapArray data topology f) (i : ℕ) : ℝ :=
  if hi : i<gaps.registers.size then gaps.registers[i].val else 0

theorem OwnerFamilyGapArray.denote_eq {f : Fin topology.groups.size}
    (gaps : OwnerFamilyGapArray data topology f) (i : ℕ) :
    gaps.denote data topology i = familyGap D cert (topology.familyID f).1 (topology.familyID f).2 i := by
  have hlen : (familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2).length =
      topology.familySize f := by
    rw [←topology.familyOrder_reps]
    simp
  unfold OwnerFamilyGapArray.denote familyGap
  by_cases hi : i<gaps.registers.size
  · rw [dif_pos hi]
    have hi' : i+1<(familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2).length := by
      rw [hlen]
      have hs := gaps.size_eq
      omega
    rw [dif_pos hi']
    have he := congrArg (fun vs=>vs[i]?) gaps.values
    have hg : i<gaps.registers.toList.length := by simpa using hi
    have hl : i<(adjacentGapValues (D_T (auxMST D cert))
        (familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2)).length := by
      rw [adjacentGapValues_length]
      omega
    simp only [List.getElem?_map,List.getElem?_eq_getElem hg,List.getElem?_eq_getElem hl,
      Option.map_some,Option.some.injEq,Array.getElem_toList] at he
    exact he.trans (adjacentGapValues_get _ _ i hi')
  · rw [dif_neg hi]
    have hi' : ¬i+1<(familyOrderedAtoms D cert (topology.familyID f).1 (topology.familyID f).2).length := by
      rw [hlen]
      have hs := gaps.size_eq
      omega
    rw [dif_neg hi']

noncomputable def populateOwnerFamilyGaps
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀v,rootDistances v=auxR D cert v) :
    List (Fin topology.groups.size) →
      (∀f,Option (OwnerFamilyGapArray data topology f)) →
      Comp (∀f,Option (OwnerFamilyGapArray data topology f))
  | [],out=>Comp.pure out
  | f::fs,out=>
      Comp.bind (buildOwnerFamilyGapArray data topology index rootDistances hd f) fun gaps=>
      Comp.bind (Comp.emit .arrayWrite (Function.update out f (some gaps))) fun next=>
        populateOwnerFamilyGaps index rootDistances hd fs next

theorem populateOwnerFamilyGaps_present
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀v,rootDistances v=auxR D cert v)
    (fs : List (Fin topology.groups.size)) (out : ∀f,Option (OwnerFamilyGapArray data topology f))
    (f : Fin topology.groups.size) (hf : f∈fs ∨ (out f).isSome=true) :
    ((populateOwnerFamilyGaps data topology index rootDistances hd fs out).val f).isSome=true := by
  induction fs generalizing out with
  | nil=>simpa [populateOwnerFamilyGaps] using hf
  | cons g gs ih=>
      simp only [populateOwnerFamilyGaps,Comp.bind_val',Comp.emit_val]
      apply ih
      by_cases he : f=g
      · subst f;right;simp
      · rcases hf with hf|hf
        · exact Or.inl ((List.mem_cons.mp hf).resolve_left he)
        · right;rwa [Function.update_of_ne he]

theorem populateOwnerFamilyGaps_cost
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀v,rootDistances v=auxR D cert v)
    (fs : List (Fin topology.groups.size)) (out : ∀f,Option (OwnerFamilyGapArray data topology f)) :
    (populateOwnerFamilyGaps data topology index rootDistances hd fs out).cost ≤
      (20*treeQueryOverhead+10)*(fs.map topology.familySize).sum+fs.length := by
  induction fs generalizing out with
  | nil=>simp [populateOwnerFamilyGaps]
  | cons f fs ih=>
      have hg:=buildOwnerFamilyGapArray_cost data topology index rootDistances hd f
      have ht:=ih (Function.update out f (some (buildOwnerFamilyGapArray data topology index rootDistances hd f).val))
      simp only [populateOwnerFamilyGaps,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,
        List.map_cons,List.sum_cons,List.length_cons]
      nlinarith

structure OwnerFamilyGapTable where
  entries : ∀f,Option (OwnerFamilyGapArray data topology f)
  present : ∀f,(entries f).isSome=true

noncomputable def buildOwnerFamilyGapTable
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀v,rootDistances v=auxR D cert v) : Comp (OwnerFamilyGapTable data topology) :=
  Comp.bind (Comp.emitN .arrayWrite topology.groups.size
    (fun f : Fin topology.groups.size=>(none : Option (OwnerFamilyGapArray data topology f)))) fun initial=>
    let run:=populateOwnerFamilyGaps data topology index rootDistances hd (List.finRange topology.groups.size) initial
    {val:=⟨run.val,fun f=>populateOwnerFamilyGaps_present data topology index rootDistances hd _ initial f
      (Or.inl (List.mem_finRange f))⟩,trace:=run.trace}

noncomputable def OwnerFamilyGapTable.get (table : OwnerFamilyGapTable data topology)
    (f : Fin topology.groups.size) : OwnerFamilyGapArray data topology f :=
  (table.entries f).get (table.present f)

theorem buildOwnerFamilyGapTable_cost
    (index : TreeQueryIndex (auxRootedForest D cert))
    (rootDistances : Fin (auxGraph D cert).n → ℝ)
    (hd : ∀v,rootDistances v=auxR D cert v) :
    (buildOwnerFamilyGapTable data topology index rootDistances hd).cost ≤
      (20*treeQueryOverhead+12)*(auxGraph D cert).n := by
  have hm : ((List.finRange topology.groups.size).map topology.familySize).sum≤(auxGraph D cert).n := by
    have he : topology.familySize = fun f=>topology.groups[f].2.length := by
      funext f
      simp only [OwnerFamilyTopology.familySize,ownerFamilyMembers,List.length_map]
    rw [he]
    exact familyHeader_member_count data topology
  have hf : topology.groups.size≤(auxGraph D cert).n := by
    have h:=(ownerFamilyGroups_count_le_members data hmst).trans (ownerFamilyGroups_member_total data hmst)
    simpa only [←topology.groups_eq,Array.length_toList] using h
  have ht:=populateOwnerFamilyGaps_cost data topology index rootDistances hd (List.finRange topology.groups.size)
    (fun f=>(none : Option (OwnerFamilyGapArray data topology f)))
  simp only [List.length_finRange] at ht
  unfold buildOwnerFamilyGapTable
  simp only [Comp.bind_cost',Comp.emitN_cost,Comp.emitN_val]
  change topology.groups.size+(populateOwnerFamilyGaps data topology index rootDistances hd
    (List.finRange topology.groups.size) (fun f=>(none : Option (OwnerFamilyGapArray data topology f)))).cost≤_
  nlinarith

end SSSP.Auxiliary
