import SSSP.Auxiliary.PhysicalAtomRuntime
import SSSP.Auxiliary.AtomCatalog
import SSSP.Auxiliary.AtomVertexPacking
import SSSP.Auxiliary.AtomEdgeBuckets
import SSSP.Auxiliary.OwnerExits
import SSSP.Primitives.IndexMembership
import SSSP.Auxiliary.TreePieceRuntime
import SSSP.Auxiliary.OwnerAtomPreorder
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def buildPhysicalOwnerExitIndex (data : PhysicalAtomRuntime (D := D) (cert := cert)) :
 Comp (OwnerExitIndex D cert) :=
 let flags := buildIndexMembership data.components.edges
 {val := {
   upper := data.radii.upper
   lower := data.radii.lower
   piece := data.radii.components.components.representative
   atom := data.components.components.representative
   internal := flags.val
   upper_eq := data.radii.upper_spec
   lower_eq := data.radii.lower_spec
   piece_eq := congrFun data.radii.components.representative_spec
   atom_eq := congrFun data.components.representative_spec
   internal_eq := fun e=>by rw [buildIndexMembership_val,← List.mem_toFinset,data.components.edges_spec]
 },trace := flags.trace}

theorem buildPhysicalOwnerExitIndex_cost (data : PhysicalAtomRuntime (D := D) (cert := cert)) :
 (buildPhysicalOwnerExitIndex data).cost≤2*(auxGraph D cert).m := by
 have hn : data.components.edges.length≤(auxGraph D cert).m := by
   simpa only [Fintype.card_fin] using data.components.edges_nodup.length_le_card
 change (buildIndexMembership data.components.edges).cost≤_
 rw [buildIndexMembership_cost]
 omega

structure PhysicalOwnerPreprocessing where
 atoms : PhysicalAtomRuntime (D := D) (cert := cert)
 treePieces : TreePieceRuntime (D := D) (cert := cert)
 catalog : AtomCatalog (D := D) (cert := cert)
 vertices : AtomVertexPacking atoms.components
 edgeBuckets : AtomEdgeBuckets atoms.components
 exitIndex : OwnerExitIndex D cert
 preorder : {vs : List (Fin (auxGraph D cert).n) // vs=auxPreorder D cert}
 atomPreorder : {vs : List (Fin (auxGraph D cert).n) //
   vs=(auxPreorder D cert).filter (fun v=>decide (v∈atomReps D cert))}

noncomputable def buildPhysicalOwnerPreprocessing (hmst : T.IsMST)
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v)
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v)
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 Comp (PhysicalOwnerPreprocessing (D := D) (cert := cert)) :=
 Comp.bind (buildPhysicalAtomRuntime lower upper rawLower rawUpper hl hu hrl hru) fun atoms =>
 Comp.bind (buildTreePieceRuntime atoms.radii.components flags flags_spec depth hdepth) fun treePieces =>
 Comp.bind (buildAtomCatalog atoms.components hmst) fun catalog =>
 Comp.bind (buildAtomVertexPacking atoms.components) fun vertices =>
 Comp.bind (buildAtomEdgeBuckets atoms.components atoms.ordered) fun edgeBuckets =>
 Comp.bind (buildPhysicalOwnerExitIndex atoms) fun exitIndex =>
 Comp.bind (buildOwnerPreorderFromParents parent hparent) fun preorder =>
 Comp.bind (buildOwnerAtomPreorder catalog preorder) fun atomPreorder =>
 Comp.pure ⟨atoms,treePieces,catalog,vertices,edgeBuckets,exitIndex,preorder,atomPreorder⟩

private theorem bindRealBound {α β : Type} (run : Comp α) (next : α → Comp β)
 (A B : ℝ) {C : ℝ} (ha : (run.cost : ℝ)≤A)
 (hb : ∀a,((next a).cost : ℝ)≤B) (hc : A+B≤C) :
 ((Comp.bind run next).cost : ℝ)≤C := by
 rw [Comp.bind_cost',Nat.cast_add]
 exact (add_le_add ha (hb run.val)).trans hc

theorem buildPhysicalOwnerPreprocessing_cost (hmst : T.IsMST)
 (lower upper rawLower rawUpper : Fin (auxGraph D cert).n → ℝ)
 (hl : ∀v,lower v=auxr D cert v) (hu : ∀v,upper v=auxR D cert v)
 (hrl : ∀v,128*rawLower v=auxr D cert v) (hru : ∀v,128*rawUpper v=auxR D cert v)
 (flags : Fin (auxGraph D cert).m → Bool)
 (flags_spec : ∀e,flags e=true ↔ e∈(auxMST D cert).edges)
 (depth : Fin (auxGraph D cert).n → ℕ) (hdepth : ∀v,depth v=(auxRooted D cert).depth v)
 (parent : Fin (auxGraph D cert).n → Option (Fin (auxGraph D cert).n))
 (hparent : parent=(auxRooted D cert).parent) :
 ((buildPhysicalOwnerPreprocessing hmst lower upper rawLower rawUpper hl hu hrl hru flags flags_spec depth hdepth parent hparent).cost : ℝ) ≤
 605*(((auxGraph D cert).m : ℝ)+(auxGraph D cert).n*tau (auxGraph D cert).n)+
 (87+(physicalRadiusFingerCharge (Nat.clog 2 (16*D.h+2)) : ℝ))*(auxGraph D cert).n+
 8*Nat.clog 2 (16*D.h+2)+10 := by
 let n : ℝ := (auxGraph D cert).n
 let m : ℝ := (auxGraph D cert).m
 let base := m+n*tau (auxGraph D cert).n
 have hbase : m≤base := by
   have hn : 0≤n := Nat.cast_nonneg _
   have ht := (tau_pos (auxGraph D cert).n).le
   dsimp only [base]
   nlinarith
 unfold buildPhysicalOwnerPreprocessing
 refine bindRealBound _ _
   (464*base+(53+(physicalRadiusFingerCharge (Nat.clog 2 (16*D.h+2)):ℝ))*n+8*Nat.clog 2 (16*D.h+2)+10)
   (135*base+34*n+6*m) ?_ ?_ (by dsimp only [base,n,m] at *; nlinarith)
 · change ((buildPhysicalAtomRuntime lower upper rawLower rawUpper hl hu hrl hru).cost : ℝ)≤_
   exact buildPhysicalAtomRuntime_cost lower upper rawLower rawUpper hl hu hrl hru
 · intro atoms
   refine bindRealBound _ _ (135*base) (34*n+6*m) ?_ ?_ (by linarith)
   · exact buildTreePieceRuntime_cost _ _ _ _ _
   · intro treePieces
     refine bindRealBound _ _ (9*n) (25*n+6*m) ?_ ?_ (by linarith)
     · dsimp only [n]; exact_mod_cast buildAtomCatalog_cost atoms.components hmst
     · intro catalog
       refine bindRealBound _ _ (11*n) (14*n+6*m) ?_ ?_ (by linarith)
       · dsimp only [n]; exact_mod_cast buildAtomVertexPacking_cost atoms.components
       · intro vertices
         refine bindRealBound _ _ (n+4*m) (13*n+2*m) ?_ ?_ (by linarith)
         · rw [buildAtomEdgeBuckets_cost]
           have hlens : atoms.components.edges.length≤(auxGraph D cert).m := by
             simpa only [Fintype.card_fin] using atoms.components.edges_nodup.length_le_card
           have hlen : (atoms.components.edges.length : ℝ)≤m := by dsimp only [m]; exact_mod_cast hlens
           simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
           dsimp only [n,m] at *
           linarith
         · intro edgeBuckets
           refine bindRealBound _ _ (2*m) (13*n) ?_ ?_ (by linarith)
           · dsimp only [m]; exact_mod_cast buildPhysicalOwnerExitIndex_cost atoms
           · intro exitIndex
             refine bindRealBound _ _ (9*n) (4*n) ?_ ?_ (by linarith)
             · dsimp only [n]; exact_mod_cast buildOwnerPreorderFromParents_cost parent hparent
             · intro preorder
               refine bindRealBound _ _ (4*n) 0 ?_ ?_ (by linarith)
               · dsimp only [n]; exact_mod_cast buildOwnerAtomPreorder_cost catalog preorder
               · intro atomPreorder
                 simp only [Comp.pure_cost,Nat.cast_zero,le_refl]

end SSSP.Auxiliary
