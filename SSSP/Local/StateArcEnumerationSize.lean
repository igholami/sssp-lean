import SSSP.Local.StateArcEnumerationCost
import SSSP.Local.StateArcEnumeration
import Mathlib.Data.List.Nodup

/-! Tight output-size bounds use uniqueness of the accepted target, rather
than the size of the constant candidate cross product. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

theorem addKindCandidates_empty_nodup
    (sources targets : List (StateVertex P)) (kinds : List (ArcKind G.m))
    (hs : sources.Nodup) (ht : targets.Nodup) (hk : kinds.Nodup) :
    (addKindCandidates P sources targets kinds []).val.Nodup := by
  have hprod := (List.nodup_reverse.mpr hk).product
    ((List.nodup_reverse.mpr hs).product (List.nodup_reverse.mpr ht))
  have hinj : Function.Injective (fun p : ArcKind G.m × StateVertex P × StateVertex P => (p.2.1,p.2.2,p.1)) := by
    intro a b h
    apply Prod.ext
    · exact congrArg (fun p : StoredArcRecord P => p.2.2) h
    · apply Prod.ext
      · exact congrArg (fun p : StoredArcRecord P => p.1) h
      · exact congrArg (fun p : StoredArcRecord P => p.2.1) h
  have hm := hprod.map hinj
  change (List.map (fun p : ArcKind G.m × StateVertex P × StateVertex P => (p.2.1,p.2.2,p.1))
    (List.product kinds.reverse (List.product sources.reverse targets.reverse))).Nodup at hm
  rw [addKindCandidates_val,List.append_nil]
  simpa only [List.product,List.map_flatMap,List.map_map,Function.comp_def] using hm

theorem filteredDirection_length_le
    (tables : StoredRadialTables P) (e : Fin G.m)
    (sources targets : List (StateVertex P)) (hs : sources.Nodup) (ht : targets.Nodup)
    (physical : Fin G.n) (hphysical : ∀y∈targets,P.statePhys y=physical) :
    ((addKindCandidates P sources targets (edgeArcKinds e) []).val.filter
      (fun r => (classifyStoredArc P tables r.1 r.2.1 r.2.2).val)).length ≤ sources.length := by
  let output := (addKindCandidates P sources targets (edgeArcKinds e) []).val.filter
    (fun r => (classifyStoredArc P tables r.1 r.2.1 r.2.2).val)
  have hkind : (edgeArcKinds (G := G) e).Nodup := by simp [edgeArcKinds]
  have hn : output.Nodup := (addKindCandidates_empty_nodup P sources targets _ hs ht hkind).filter _
  have hmem : ∀x y k,(x,y,k)∈output → x∈sources ∧ y∈targets ∧ k∈edgeArcKinds e ∧ P.HasArc x y k := by
    intro x y k h
    obtain ⟨hc,ha⟩ := List.mem_filter.mp h
    have hm := (addKindCandidates_mem P sources targets (edgeArcKinds e) [] x y k).mp hc
    simp only [List.not_mem_nil,false_or] at hm
    exact ⟨hm.1,hm.2.1,hm.2.2,(classifyStoredArc_correct P tables x y k).mp ha⟩
  have hmap : (output.map Prod.fst).Nodup := hn.map_on (by
    rintro ⟨x,y,k⟩ hr ⟨x',y',k'⟩ hs he
    change x=x' at he
    subst x'
    obtain ⟨_,hy,hk,ha⟩ := hmem x y k hr
    obtain ⟨_,hy',hk',ha'⟩ := hmem x y' k' hs
    have hp : P.statePhys y=P.statePhys y' := (hphysical y hy).trans (hphysical y' hy').symm
    have hks : ∃f,(k=.intrastate f ∨ k=.nearTransfer f ∨ k=.farTransfer f ∨ k=.pivotRadial f ∨ k=.macroReset f) ∧
        (k'=.intrastate f ∨ k'=.nearTransfer f ∨ k'=.farTransfer f ∨ k'=.pivotRadial f ∨ k'=.macroReset f) := by
      refine ⟨e,?_,?_⟩
      · simpa only [edgeArcKinds,List.mem_cons,List.not_mem_nil,or_false] using hk
      · simpa only [edgeArcKinds,List.mem_cons,List.not_mem_nil,or_false] using hk'
    obtain ⟨hy,hk⟩ := P.edgeTarget_unique x y y' k k' ha ha' hp hks
    exact Prod.ext rfl (Prod.ext hy hk))
  have hsub : output.map Prod.fst ⊆ sources := by
    intro x hx
    obtain ⟨⟨u,v,k⟩,hr,he⟩ := List.mem_map.mp hx
    exact he ▸ (hmem u v k hr).1
  have hl := hmap.length_le_of_subset hsub
  simpa only [List.length_map] using hl

theorem buildPhysicalEdgeArcs_length_tight
    (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hc : ∀v z,z∈copies v ↔ P.statePhys z=v)
    (hn : ∀v,(copies v).Nodup) (hb : ∀v,(copies v).length≤4) (e : Fin G.m) :
    (buildPhysicalEdgeArcs P tables copies e).val.length≤8 := by
  have hleft := filteredDirection_length_le P tables e (copies (G.u e)) (copies (G.v e))
    (hn _) (hn _) (G.v e) (fun y hy => (hc _ _).mp hy)
  have hright := filteredDirection_length_le P tables e (copies (G.v e)) (copies (G.u e))
    (hn _) (hn _) (G.u e) (fun y hy => (hc _ _).mp hy)
  have he : (buildPhysicalEdgeCandidates P copies e).val =
      (addKindCandidates P (copies (G.v e)) (copies (G.u e)) (edgeArcKinds e) []).val ++
      (addKindCandidates P (copies (G.u e)) (copies (G.v e)) (edgeArcKinds e) []).val := by
    simp only [buildPhysicalEdgeCandidates,Comp.bind_val',Comp.emit_val,addKindCandidates_val,List.append_nil]
  simp only [buildPhysicalEdgeArcs,Comp.bind_val',filterStoredArcCandidates_val]
  rw [he,List.filter_append,List.length_append]
  have hl := hb (G.u e)
  have hr := hb (G.v e)
  omega

theorem buildStateCopyBuckets_nodup (copies : StateCopyEnumeration P) (v : Fin G.n) :
    ((buildStateCopyBuckets P copies).val v).Nodup := by
  change ((buildBuckets P.statePhys id (decodeStateCopies P copies).val).val v).Nodup
  rw [buildBuckets_val,List.map_id]
  exact (decodeStateCopies_nodup P copies).filter _

def inwardKindTag : CopyKind → Fin 2
  | .inLower => 1
  | _ => 0

theorem inwardKindTag_injective : ∀a b : CopyKind,a.isInward=true → b.isInward=true →
    inwardKindTag a=inwardKindTag b → a=b := by decide

theorem buildPhaseSwitchArcs_length_tight (states : List (StateVertex P)) (hn : states.Nodup) :
    (buildPhaseSwitchArcs P states).val.length≤2*G.n := by
  have hlength : (buildPhaseSwitchArcs P states).val.length =
      (states.filter (fun z => z.val.2.isInward)).length := by
    clear hn
    induction states with
    | nil => rfl
    | cons z rest ih =>
      simp only [buildPhaseSwitchArcs,Comp.bind_val',Comp.emit_val,List.filter_cons]
      cases z.val.2.isInward <;> simp only [Bool.false_eq_true,↓reduceIte,Comp.emit_val,Comp.pure_val,List.length_cons,ih]
  let inward := states.filter (fun z => z.val.2.isInward)
  let key := fun z : StateVertex P => (P.statePhys z,inwardKindTag z.val.2)
  have hmap : (inward.map key).Nodup := (hn.filter _).map_on (by
    intro x hx y hy he
    have hi := (List.mem_filter.mp hx).2
    have hj := (List.mem_filter.mp hy).2
    have hp := congrArg Prod.fst he
    have hk := inwardKindTag_injective x.val.2 y.val.2 hi hj (congrArg Prod.snd he)
    exact Subtype.ext (Prod.ext hp hk))
  have hc := hmap.length_le_card
  rw [hlength]
  simp only [List.length_map,Fintype.card_prod,Fintype.card_fin] at hc
  change inward.length≤_
  omega

theorem buildEdgeArcList_length_tight
    (tables : StoredRadialTables P) (copies : Fin G.n → List (StateVertex P))
    (hc : ∀v z,z∈copies v ↔ P.statePhys z=v)
    (hn : ∀v,(copies v).Nodup) (hb : ∀v,(copies v).length≤4) (edges : List (Fin G.m)) :
    (buildEdgeArcList P tables copies edges).val.length≤8*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have he := buildPhysicalEdgeArcs_length_tight P tables copies hc hn hb e
    simp only [buildEdgeArcList,Comp.bind_val',appendStoredArcs_val,List.length_append,List.length_cons]
    omega

theorem enumerateStoredStateArcs_length_tight (tables : StoredRadialTables P) :
    (enumerateStoredStateArcs P tables).val.val.length≤8*G.m+2*G.n := by
  let copies := (enumerateStateCopies P tables.coordinate tables.coordinate_eq tables.native tables.native_eq).val
  let states := (decodeStateCopies P copies).val
  let buckets := (buildStateCopyBuckets P copies).val
  have he := buildEdgeArcList_length_tight P tables buckets (buildStateCopyBuckets_mem P copies)
    (buildStateCopyBuckets_nodup P copies) (buildStateCopyBuckets_length P copies) (List.finRange G.m)
  have hs := buildPhaseSwitchArcs_length_tight P states (decodeStateCopies_nodup P copies)
  rw [List.length_finRange] at he
  change (buildStoredArcList P tables buckets states).val.length≤_
  simp only [buildStoredArcList,Comp.bind_val',appendStoredArcs_val,List.length_append]
  omega

end SSSP.Local
