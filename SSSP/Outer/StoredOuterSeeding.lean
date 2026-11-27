import SSSP.Outer.Algorithm
import SSSP.Local.HierarchyLinkPruning

/-! Source initialization on an explicitly supplied retained hierarchy. The
stored default uses the result of the executed physical-link pruning pass. -/
set_option autoImplicit false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Evaluation

noncomputable def mkOuterSeededForHierarchy {G : PosGraph} (s : Fin G.n)
 (R : OuterHierarchyResult G) (H : OrderedHierarchy R.D_out) : SeededOrderedHierarchy R.D_out where
 toOrderedHierarchy := H
 sources := [(s,0)]
 initOffer := fun x=>if x=R.nativeEntry s then (0 : WithTop ℝ) else ⊤
 init_feasible := fun x=>by
  split_ifs with hx
  · rw [hx,R.nativeEntry_proj s,targetDist_single,G.toMultigraph.dist_self];rfl
  · exact le_top

noncomputable def mkOuterSeededStored {G : PosGraph} (s : Fin G.n) (R : OuterHierarchyResult G) :
 SeededOrderedHierarchy R.D_out :=
 mkOuterSeededForHierarchy s R (buildPrunedOrderedHierarchy R.H_out R.c0_eq R.isAnc_root).val

theorem mkOuterSeededStored_c0 {G : PosGraph} (s : Fin G.n) (R : OuterHierarchyResult G) :
 (mkOuterSeededStored s R).c0 = 2 := by
 change (buildPrunedOrderedHierarchy R.H_out R.c0_eq R.isAnc_root).val.c0 = 2
 exact (buildPrunedOrderedHierarchy_c0 R.H_out R.c0_eq R.isAnc_root).trans R.c0_eq

theorem mkOuterSeededForHierarchy_exists_protected {G : PosGraph} (s : Fin G.n)
 (R : OuterHierarchyResult G) (H : OrderedHierarchy R.D_out) (v : Fin G.n) :
 ∃y : Fin R.D_out.N,R.D_out.proj y=v ∧(mkOuterSeededForHierarchy s R H).Protected y := by
 obtain ⟨d,hd,_,⟨p,hp⟩,hmin⟩ := G.toMultigraph.dist_eq_coe_of_reachable (G.connected s v)
 have hgeo : ∀q : G.toMultigraph.Walk s v,p.len≤q.len := fun q=>by rw [hp];exact hmin q
 obtain ⟨y,hyv,w,hwlen⟩ := R.geodesic_realized s v p hgeo
 refine ⟨y,hyv,⟨{
   start := R.nativeEntry s
   walk := w
   startVal := 0
   init_eq := by simp [mkOuterSeededForHierarchy]
   tight := by simp only [mkOuterSeededForHierarchy,zero_add,hwlen,hp,hyv,targetDist_single,hd] }⟩⟩

theorem mkOuterSeededStored_exists_protected {G : PosGraph} (s : Fin G.n)
 (R : OuterHierarchyResult G) (v : Fin G.n) :
 ∃y : Fin R.D_out.N,R.D_out.proj y=v ∧(mkOuterSeededStored s R).Protected y :=
 mkOuterSeededForHierarchy_exists_protected s R _ v
end SSSP.Outer
