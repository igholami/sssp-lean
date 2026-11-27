import SSSP.Auxiliary.AtomComponentRuntime
import SSSP.Auxiliary.AtomCatalog
import SSSP.Auxiliary.AtomVertexPacking
import SSSP.Auxiliary.AtomEdgeBuckets
import SSSP.Auxiliary.OwnerExitConstruction
import SSSP.Auxiliary.TreePieceRuntime
import SSSP.Auxiliary.OwnerAtomPreorder
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

theorem buildAtomComponentRuntime_ordered (lower upper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v) :
 (buildAtomComponentRuntime lower upper hl hu).val.components.edges=
 (List.finRange (auxGraph D cert).m).filter (fun e=>decide (e∈atomEdgeSet D cert)) := by
 unfold buildAtomComponentRuntime
 simp only [Comp.bind_val',Comp.pure_val]
 exact scaledAtomComponents_edges_ordered _ _

structure OwnerPreprocessingFront where
 atoms : AtomComponentRuntime (D := D) (cert := cert)
 treePieces : TreePieceRuntime (D := D) (cert := cert)
 catalog : AtomCatalog (D := D) (cert := cert)
 vertices : AtomVertexPacking atoms.components
 edgeBuckets : AtomEdgeBuckets atoms.components
 exitIndex : OwnerExitIndex D cert
 preorder : {vs : List (Fin (auxGraph D cert).n) // vs=auxPreorder D cert}
 atomPreorder : {vs : List (Fin (auxGraph D cert).n) //
   vs=(auxPreorder D cert).filter (fun v=>decide (v∈atomReps D cert))}

noncomputable def buildOwnerPreprocessingFront (hmst : T.IsMST)
 (lower upper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v)
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 Comp (OwnerPreprocessingFront (D := D) (cert := cert)) :=
 let atomRun := buildAtomComponentRuntime lower upper hl hu
 Comp.bind (⟨⟨atomRun.val,rfl⟩,atomRun.trace⟩ : Comp {out : AtomComponentRuntime (D := D) (cert := cert) //
   out=atomRun.val}) fun atomData =>
 let atoms := atomData.val
 have hordered : atoms.components.edges=(List.finRange (auxGraph D cert).m).filter
   (fun e=>decide (e∈atomEdgeSet D cert)) :=
   (congrArg (fun out : AtomComponentRuntime (D := D) (cert := cert)=>out.components.edges) atomData.property).trans
     (buildAtomComponentRuntime_ordered lower upper hl hu)
 Comp.bind (buildTreePieceRuntime atoms.radii.components flags flags_spec depth hdepth) fun treePieces =>
 Comp.bind (buildAtomCatalog atoms.components hmst) fun catalog =>
 Comp.bind (buildAtomVertexPacking atoms.components) fun vertices =>
 Comp.bind (buildAtomEdgeBuckets atoms.components hordered) fun edgeBuckets =>
 Comp.bind (buildOwnerExitIndex atoms) fun exitIndex =>
 Comp.bind (buildOwnerPreorderFromParents parent hparent) fun preorder =>
 Comp.bind (buildOwnerAtomPreorder catalog preorder) fun atomPreorder =>
 Comp.pure ⟨atoms,treePieces,catalog,vertices,edgeBuckets,exitIndex,preorder,atomPreorder⟩

private theorem bindRealBound {α β : Type} (run : Comp α) (next : α → Comp β)
 (A B : ℝ) {C : ℝ} (ha : (run.cost : ℝ)≤A)
 (hb : ∀a,((next a).cost : ℝ)≤B) (hc : A+B≤C) :
 ((Comp.bind run next).cost : ℝ)≤C := by
 rw [Comp.bind_cost',Nat.cast_add]
 exact (add_le_add ha (hb run.val)).trans hc

theorem buildOwnerPreprocessingFront_cost (hmst : T.IsMST)
 (lower upper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v)
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 ((buildOwnerPreprocessingFront hmst lower upper hl hu flags flags_spec depth hdepth parent hparent).cost : ℝ) ≤
 692*(((auxGraph D cert).m : ℝ)+(auxGraph D cert).n*tau (auxGraph D cert).n)+
 (87+(radiusFingerCharge (Nat.clog 2 (16*D.h+2)) : ℝ))*(auxGraph D cert).n+
 8*Nat.clog 2 (16*D.h+2)+10 := by
 let n : ℝ := (auxGraph D cert).n
 let m : ℝ := (auxGraph D cert).m
 let base := m+n*tau (auxGraph D cert).n
 have hbase : m≤base := by
   have hn : 0≤n := Nat.cast_nonneg _
   have ht := (tau_pos (auxGraph D cert).n).le
   dsimp only [base]
   nlinarith
 unfold buildOwnerPreprocessingFront
 refine bindRealBound _ _
   (551*base+(53+(radiusFingerCharge (Nat.clog 2 (16*D.h+2)):ℝ))*n+8*Nat.clog 2 (16*D.h+2)+10)
   (135*base+34*n+6*m) ?_ ?_ (by dsimp only [base,n,m] at *; nlinarith)
 · change ((buildAtomComponentRuntime lower upper hl hu).cost : ℝ)≤_
   exact buildAtomComponentRuntime_cost lower upper hl hu
 · intro atomData
   refine bindRealBound _ _ (135*base) (34*n+6*m) ?_ ?_ (by linarith)
   · exact buildTreePieceRuntime_cost _ _ _ _ _
   · intro treePieces
     refine bindRealBound _ _ (9*n) (25*n+6*m) ?_ ?_ (by linarith)
     · dsimp only [n]; exact_mod_cast buildAtomCatalog_cost atomData.val.components hmst
     · intro catalog
       refine bindRealBound _ _ (11*n) (14*n+6*m) ?_ ?_ (by linarith)
       · dsimp only [n]; exact_mod_cast buildAtomVertexPacking_cost atomData.val.components
       · intro vertices
         refine bindRealBound _ _ (n+4*m) (13*n+2*m) ?_ ?_ (by linarith)
         · rw [buildAtomEdgeBuckets_cost]
           have hlens : atomData.val.components.edges.length≤(auxGraph D cert).m := by
             simpa only [Fintype.card_fin] using atomData.val.components.edges_nodup.length_le_card
           have hlen : (atomData.val.components.edges.length : ℝ)≤m := by dsimp only [m]; exact_mod_cast hlens
           simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
           dsimp only [n,m] at *
           linarith
         · intro edgeBuckets
           refine bindRealBound _ _ (2*m) (13*n) ?_ ?_ (by linarith)
           · dsimp only [m]; exact_mod_cast buildOwnerExitIndex_cost atomData.val
           · intro exitIndex
             refine bindRealBound _ _ (9*n) (4*n) ?_ ?_ (by linarith)
             · dsimp only [n]; exact_mod_cast buildOwnerPreorderFromParents_cost parent hparent
             · intro preorder
               refine bindRealBound _ _ (4*n) 0 ?_ ?_ (by linarith)
               · dsimp only [n]; exact_mod_cast buildOwnerAtomPreorder_cost catalog preorder
               · intro atomPreorder
                 simp only [Comp.pure_cost,Nat.cast_zero,le_refl]

end SSSP.Auxiliary
