import SSSP.Primitives.MSTSelection
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
variable {G : Multigraph} {hconn : ∀x y : Fin G.n,G.Reachable x y} {hn : 1≤G.n}

theorem MSTSelection.selected_length (selection : MSTSelection G hconn hn) :
 selection.selected.length+1=G.n := by
 have hc := selection.tree.card_edges hn
 rw [←selection.selected_spec,List.toFinset_card_of_nodup selection.selected_nodup] at hc
 exact hc

theorem MSTSelection.mem_selected (selection : MSTSelection G hconn hn) (e : Fin G.m) :
 e∈selection.selected ↔e∈selection.tree.edges := by
 rw [←selection.selected_spec]
 exact List.mem_toFinset.symm
end SSSP.Primitives
