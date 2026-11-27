import SSSP.Local.ForestPairBottleneckCertificates

/-! Transfer numerical real-threshold forest semantics to a stored state
graph through its exact threshold SCC transport. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation

def RealPairBoundaries {n k : ℕ} (F : RootedForest k) (height : Fin k→ℝ)
 (leaf : Fin n→Fin k) (scc : (ℝ→Prop)→Fin n→Fin n→Prop) (a : Fin n) (H : ℝ) : Prop :=
 (∀s t,forestBottleneckValue F height leaf a s≤(H : WithTop ℝ) →
   forestBottleneckValue F height leaf a t≤(H : WithTop ℝ) →
   (forestBottleneckValue F height leaf s t<(H : WithTop ℝ) ↔scc (fun w =>w<H) s t)) ∧
 (∃P : ℝ→Prop,P 0 ∧(∀{x y},x≤y →P y →P x) ∧(∀w,P w →w≤2*H) ∧
   ∀s,forestBottleneckValue F height leaf a s≤(H : WithTop ℝ) →∀t,
    (scc P s t ↔forestBottleneckValue F height leaf s t≤(H : WithTop ℝ)))

structure RealThresholdPairSemantics {n k : ℕ} (F : RootedForest k)
 (height : Fin k→ℝ) (leaf : Fin n→Fin k)
 (scc : (ℝ→Prop)→Fin n→Fin n→Prop) : Prop where
 global_scc : ∀s t,F.sameComponent (leaf s) (leaf t) ↔scc (fun _ =>True) s t
 strict_boundary : ∀a b (H : ℝ),forestBottleneckValue F height leaf a b=(H : WithTop ℝ) →0<H →
  ∀s t,forestBottleneckValue F height leaf a s≤(H : WithTop ℝ) →
   forestBottleneckValue F height leaf a t≤(H : WithTop ℝ) →
   (forestBottleneckValue F height leaf s t<(H : WithTop ℝ) ↔scc (fun w =>w<H) s t)
 upper_boundary : ∀a b (H : ℝ),forestBottleneckValue F height leaf a b=(H : WithTop ℝ) →0<H →
  ∃P : ℝ→Prop,P 0 ∧(∀{x y},x≤y →P y →P x) ∧(∀w,P w →w≤2*H) ∧
   ∀s,forestBottleneckValue F height leaf a s≤(H : WithTop ℝ) →∀t,
    (scc P s t ↔forestBottleneckValue F height leaf s t≤(H : WithTop ℝ))

theorem RealThresholdPairSemantics.toStateGraph {n k : ℕ} {F : RootedForest k}
 {height : Fin k→ℝ} {leaf : Fin n→Fin k} {scc : (ℝ→Prop)→Fin n→Fin n→Prop}
 (spec : RealThresholdPairSemantics F height leaf scc)
 {phys : Multigraph} (D : StateGraph phys) (code : Fin D.N≃Fin n)
 (transport : ∀P : ℝ→Prop,P 0 →(∀{x y},x≤y →P y →P x) →∀s t,
  StateDirSCC D (fun e =>P (D.len e)) s t ↔scc P (code s) (code t)) :
 PairBottleneckSemantics D F height (fun s =>leaf (code s)) := by
 refine ⟨?_,?_,?_⟩
 · intro s t
   exact (spec.global_scc _ _).trans (transport (fun _ =>True) trivial (fun _ _ =>trivial) s t).symm
 · intro a b H hq hH s t hs ht
   exact (spec.strict_boundary _ _ H hq hH _ _ hs ht).trans
    (transport (fun w =>w<H) hH (fun hxy hy =>hxy.trans_lt hy) s t).symm
 · intro a b H hq hH
   obtain ⟨P,h0,hdown,hbound,hP⟩ := spec.upper_boundary _ _ H hq hH
   exact ⟨fun e =>P (D.len e),fun e he =>hbound _ he,fun s hs t =>
    (transport P h0 hdown s t).trans (hP _ hs _)⟩
theorem hierarchyCertificateOfReindexedPairs {n k : ℕ} (F : RootedForest k)
 (height : Fin k→ℝ) (rawLeaf : Fin n→Fin k)
 {phys : Multigraph} (D : StateGraph phys) (code : Fin D.N≃Fin n)
 (scc : (ℝ→Prop)→Fin n→Fin n→Prop)
 (semantics : RealThresholdPairSemantics F height rawLeaf scc)
 (transport : ∀P : ℝ→Prop,P 0 →(∀{x y},x≤y →P y →P x) →∀s t,
  StateDirSCC D (fun e =>P (D.len e)) s t ↔scc P (code s) (code t))
 (injective : Function.Injective rawLeaf)
 (terminal : ∀s u,F.parent u≠some (rawLeaf s))
 (complete : ∀C,∃s,F.IsAncestor C (rawLeaf s))
 (zero : ∀s,height (rawLeaf s)=0)
 (strict : ∀u p,F.parent u=some p →height u<height p)
 (parent_positive : ∀u p,F.parent u=some p →0<height p)
 (positive : ∀C,(∀s,rawLeaf s≠C) →0<height C)
 (witness : ∀C,(∀s,rawLeaf s≠C) →∃a b,F.lca (rawLeaf a) (rawLeaf b)=some C)
 (degree : ∀C,(∀s,rawLeaf s≠C) →2≤(children F C).length) :
 ForestHierarchyCertificate D F height (fun s =>rawLeaf (code s)) := by
 let leaf := fun s =>rawLeaf (code s)
 have hphysical : ∀C,(∀s,leaf s≠C) →∀v,rawLeaf v≠C := by
   intro C hn v hv
   apply hn (code.symm v)
   simpa only [leaf,Equiv.apply_symm_apply] using hv
 have hcomplete : ∀C,∃s,F.IsAncestor C (leaf s) := by
   intro C
   obtain ⟨s,hs⟩ := complete C
   exact ⟨code.symm s,by simpa only [leaf,Equiv.apply_symm_apply] using hs⟩
 have hpositive : ∀C,(∀s,leaf s≠C) →0<height C := fun C hn =>positive C (hphysical C hn)
 have hwitness : ∀C,(∀s,leaf s≠C) →∃a b,F.lca (leaf a) (leaf b)=some C := by
   intro C hn
   obtain ⟨a,b,hab⟩ := witness C (hphysical C hn)
   exact ⟨code.symm a,code.symm b,by simpa only [leaf,Equiv.apply_symm_apply] using hab⟩
 have pair := semantics.toStateGraph D code transport
 have spec := forestBottleneckSpecOfPairs F height leaf hcomplete (fun s =>zero (code s))
   strict parent_positive hpositive hwitness pair
 apply spec.hierarchy (injective.comp code.injective) (fun s u =>terminal (code s) u) ?_ hpositive
 intro C hn
 have hc := degree C (hphysical C hn)
 have he : (children F C).toFinset=Finset.univ.filter (fun c =>F.parent c=some C) := by
   ext c
   simp only [List.mem_toFinset,mem_children_iff,Finset.mem_filter,Finset.mem_univ,true_and]
 rw [←he,List.toFinset_card_of_nodup (children_nodup F C)]
 exact hc

end SSSP.Local
