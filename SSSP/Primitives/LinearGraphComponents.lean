import SSSP.Primitives.ComponentFloodMinima
import SSSP.Primitives.GraphFloodRelation

/-! Linear-time retained-edge connected components: one shared DFS, one keyed
word-min scan, and one representative scan. No union-find term is present. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

noncomputable def buildNetworkGraphComponents {G : Multigraph} {edges : List (Fin G.m)}
    (network : EdgeSearchNetwork G edges) : Comp (GraphComponentData G edges) :=
  Comp.bind (buildRootedFloodComponents network.graph network.floodRelation) fun roots=>
    let least:=roots.buildLeast
    ⟨{
      representative:=least.val.representative
      related:=least.val.related
      least:=least.val.least
      same_iff:=least.val.same_iff
      representatives:=least.val.representatives
      representatives_nodup:=least.val.nodup
      representatives_mem:=least.val.member_iff
      representative_mem:=least.val.representative_mem },least.trace⟩

 theorem buildNetworkGraphComponents_cost {G : Multigraph} {edges : List (Fin G.m)}
    (network : EdgeSearchNetwork G edges) : (buildNetworkGraphComponents network).cost≤30*G.n+6*edges.length := by
  let roots:=buildRootedFloodComponents network.graph network.floodRelation
  have hr:=buildRootedFloodComponents_cost network.graph network.floodRelation
  have hm:=roots.val.buildLeast_cost
  rw [buildNetworkGraphComponents,Comp.bind_cost']
  change roots.cost+roots.val.buildLeast.cost≤_
  change roots.cost≤14*G.n+3*(2*edges.length) at hr
  change roots.val.buildLeast.cost≤16*G.n at hm
  omega

noncomputable def buildLinearGraphComponentData (G : Multigraph) (edges : List (Fin G.m)) :
    Comp (GraphComponentData G edges) :=
  Comp.bind (buildEdgeSearchNetwork G edges) buildNetworkGraphComponents

 theorem buildLinearGraphComponentData_cost (G : Multigraph) (edges : List (Fin G.m)) :
    (buildLinearGraphComponentData G edges).cost≤34*G.n+23*edges.length := by
  have hn:=buildEdgeSearchNetwork_cost G edges
  have hc:=buildNetworkGraphComponents_cost (buildEdgeSearchNetwork G edges).val
  rw [buildLinearGraphComponentData,Comp.bind_cost']
  omega
end SSSP.Primitives
