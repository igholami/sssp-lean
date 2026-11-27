import SSSP.Auxiliary.AuxiliaryTreeMembership
import SSSP.Primitives.ComponentDepthMinimum
import SSSP.Primitives.GraphComponentLabels
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 {edges : List (Fin (auxGraph D cert).m)}
 (components : GraphComponentData (auxGraph D cert).toMultigraph edges)
 (hedges : edges.toFinset=treePieceEdgeSet D cert)
 (depth : Fin (auxGraph D cert).n → ℕ)
 (hdepth : ∀v,depth v=(auxRooted D cert).depth v)

structure TreePieceMinima where
 entries : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n)
 correct : ∀c,entries c=minimumDepth depth ((List.finRange (auxGraph D cert).n).filter
   (fun v=>decide (components.representative v=c)))

noncomputable def buildTreePieceMinima : Comp (TreePieceMinima components depth) :=
 let run := buildDepthMinima components.representative depth (List.finRange (auxGraph D cert).n)
 {val := ⟨run.val,buildDepthMinima_val _ _ _⟩,trace := run.trace}

theorem buildTreePieceMinima_cost :
 (buildTreePieceMinima components depth).cost ≤ 8*(auxGraph D cert).n := by
 have h := buildDepthMinima_cost components.representative depth (List.finRange (auxGraph D cert).n)
 simp only [List.length_finRange] at h
 change (buildDepthMinima _ _ _).cost ≤ _
 omega

variable (minima : TreePieceMinima components depth)

theorem TreePieceMinima.present (v : Fin (auxGraph D cert).n) :
 (minima.entries (components.representative v)).isSome := by
 apply Option.isSome_iff_ne_none.mpr
 intro h
 rw [minima.correct] at h
 have he := (minimumDepth_none _ _).mp h
 have hv : v∈(List.finRange (auxGraph D cert).n).filter
   (fun u=>decide (components.representative u=components.representative v)) := by simp
 rw [he] at hv
 exact List.not_mem_nil hv

noncomputable def TreePieceMinima.seed (v : Fin (auxGraph D cert).n) : Fin (auxGraph D cert).n :=
 (minima.entries (components.representative v)).get (minima.present components depth v)

include hedges hdepth in
theorem TreePieceMinima.seed_spec (v : Fin (auxGraph D cert).n) :
 minima.seed components depth v=treePieceRoot D cert v := by
 let seed := minima.seed components depth v
 have hseed : minima.entries (components.representative v)=some seed :=
   (Option.some_get (minima.present components depth v)).symm
 rw [minima.correct] at hseed
 have hs := minimumDepth_spec depth _ seed hseed
 have hkey : components.representative seed=components.representative v :=
   of_decide_eq_true (List.mem_filter.mp hs.1).2
 have hrelated := (components.same_iff v seed).mp hkey.symm
 have hmem : seed∈treePieceOf D cert v := by
   apply Finset.mem_filter.mpr
   refine ⟨Finset.mem_univ _,?_⟩
   rw [← hedges]
   exact hrelated
 have hrootkey : components.representative (treePieceRoot D cert v)=components.representative v := by
   apply ((components.same_iff v _).mpr ?_).symm
   rw [hedges]
   exact (Finset.mem_filter.mp (treePieceRoot_mem D cert v)).2
 have hmin : depth seed≤depth (treePieceRoot D cert v) := hs.2 _ (by simp [hrootkey])
 have hanc := treePieceRoot_isAncestor D cert hmem
 have hde : (auxRooted D cert).depth seed=(auxRooted D cert).depth (treePieceRoot D cert v) := by
   rw [hdepth,hdepth] at hmin
   exact le_antisymm hmin hanc.1
 have h := hanc.2
 rw [← hde] at h
 simp only [RootedTree.ancestorAt,Nat.sub_self,RootedTree.ancestorUp] at h
 exact h

noncomputable def readTreePieceMinimum (v : Fin (auxGraph D cert).n) :
 Comp {root : Fin (auxGraph D cert).n // root=treePieceRoot D cert v} :=
 Comp.bind (Comp.emit .arrayRead
   (⟨components.representative v,rfl⟩ : {key : Fin (auxGraph D cert).n // key=components.representative v})) fun key =>
 have he : minima.entries key.val=some (minima.seed components depth v) := by
   rw [key.property]
   exact (Option.some_get (minima.present components depth v)).symm
 Comp.bind (Comp.emit .arrayRead
   (⟨minima.entries key.val,he⟩ : {value : Option (Fin (auxGraph D cert).n) //
     value=some (minima.seed components depth v)})) fun stored =>
 let root := stored.val.get (by rw [stored.property]; rfl)
 have hr : root=minima.seed components depth v := by simp only [root,stored.property,Option.get_some]
 Comp.pure ⟨root,hr.trans (minima.seed_spec components hedges depth hdepth v)⟩

theorem readTreePieceMinimum_cost (v : Fin (auxGraph D cert).n) :
 (readTreePieceMinimum components hedges depth hdepth minima v).cost=2 := rfl

noncomputable def cacheTreePieceRoots : List (Fin (auxGraph D cert).n) →
 Comp (Fin (auxGraph D cert).n → Fin (auxGraph D cert).n)
 | [] => Comp.emitN .arrayWrite (auxGraph D cert).n (fun _=>auxRoot D cert)
 | v::vs => Comp.bind (cacheTreePieceRoots vs) fun cache =>
   Comp.bind (readTreePieceMinimum components hedges depth hdepth minima v) fun root =>
     Comp.emit .arrayWrite (Function.update cache v root.val)

theorem cacheTreePieceRoots_correct (vs : List (Fin (auxGraph D cert).n))
 (v : Fin (auxGraph D cert).n) (hv : v∈vs) :
 (cacheTreePieceRoots components hedges depth hdepth minima vs).val v=treePieceRoot D cert v := by
 induction vs with
 | nil => simp at hv
 | cons w ws ih =>
   simp only [cacheTreePieceRoots,Comp.bind_val',Comp.emit_val]
   by_cases he : v=w
   · subst v
     rw [Function.update_self]
     exact (readTreePieceMinimum components hedges depth hdepth minima w).val.property
   · rw [Function.update_of_ne he]
     exact ih (List.mem_of_ne_of_mem he hv)

theorem cacheTreePieceRoots_cost (vs : List (Fin (auxGraph D cert).n)) :
 (cacheTreePieceRoots components hedges depth hdepth minima vs).cost ≤ (auxGraph D cert).n+3*vs.length := by
 induction vs with
 | nil => simp [cacheTreePieceRoots]
 | cons v vs ih =>
   simp only [cacheTreePieceRoots,Comp.bind_cost',readTreePieceMinimum_cost,Comp.emit_cost,List.length_cons]
   omega

structure TreePieceRootCache where
 root : Fin (auxGraph D cert).n → Fin (auxGraph D cert).n
 correct : ∀v,root v=treePieceRoot D cert v

noncomputable def buildTreePieceRootCache : Comp (TreePieceRootCache (D := D) (cert := cert)) :=
 Comp.bind (buildTreePieceMinima components depth) fun minima =>
 let run := cacheTreePieceRoots components hedges depth hdepth minima (List.finRange (auxGraph D cert).n)
 {val := ⟨run.val,fun v=>cacheTreePieceRoots_correct components hedges depth hdepth minima _ v (List.mem_finRange v)⟩,
  trace := run.trace}

theorem buildTreePieceRootCache_cost :
 (buildTreePieceRootCache components hedges depth hdepth).cost ≤ 12*(auxGraph D cert).n := by
 have hm := buildTreePieceMinima_cost components depth
 have hc := cacheTreePieceRoots_cost components hedges depth hdepth
   (buildTreePieceMinima components depth).val (List.finRange (auxGraph D cert).n)
 simp only [List.length_finRange] at hc
 simp only [buildTreePieceRootCache,Comp.bind_cost']
 change (buildTreePieceMinima components depth).cost+
   (cacheTreePieceRoots components hedges depth hdepth (buildTreePieceMinima components depth).val
      (List.finRange (auxGraph D cert).n)).cost ≤ _
 omega

end SSSP.Auxiliary
