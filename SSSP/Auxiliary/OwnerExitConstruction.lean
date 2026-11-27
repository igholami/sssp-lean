import SSSP.Auxiliary.AtomComponentRuntime
import SSSP.Auxiliary.OwnerExits
import SSSP.Primitives.IndexMembership
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def buildOwnerExitIndex (data : AtomComponentRuntime (D := D) (cert := cert)) :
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
   internal_eq := fun e=>by
     rw [buildIndexMembership_val,← List.mem_toFinset,data.components.edges_spec]
 },trace := flags.trace}

theorem buildOwnerExitIndex_cost (data : AtomComponentRuntime (D := D) (cert := cert)) :
 (buildOwnerExitIndex data).cost ≤ 2*(auxGraph D cert).m := by
 have hn : data.components.edges.length ≤ (auxGraph D cert).m := by
   simpa only [Fintype.card_fin] using data.components.edges_nodup.length_le_card
 change (buildIndexMembership data.components.edges).cost ≤ _
 rw [buildIndexMembership_cost]
 omega

end SSSP.Auxiliary
