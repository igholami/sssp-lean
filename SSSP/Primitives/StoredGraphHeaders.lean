import SSSP.Model.Graph
import SSSP.Routing.PivotGraph
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model SSSP.Routing

def graphWithHeaders (G : Multigraph) (n m : ℕ) (hn : n=G.n) (hm : m=G.m) : Multigraph where
  n := n
  m := m
  u := fun i => Fin.cast hn.symm (G.u (Fin.cast hm i))
  v := fun i => Fin.cast hn.symm (G.v (Fin.cast hm i))
  w := fun i => G.w (Fin.cast hm i)
  w_nonneg := fun i => G.w_nonneg (Fin.cast hm i)
  adj := fun x => hm.symm ▸ (G.adj (Fin.cast hn x))
  adj_mem := by subst n;subst m;simpa using G.adj_mem
  adj_nodup := by subst n;subst m;simpa using G.adj_nodup
  adj_sum_len := by subst n;subst m;simpa using G.adj_sum_len

theorem graphWithHeaders_eq (G : Multigraph) (n m : ℕ) (hn : n=G.n) (hm : m=G.m) :
    graphWithHeaders G n m hn hm=G := by
  subst n;subst m
  rfl

def pivotGraphWithHeaders (G : PivotGraph) (t M : ℕ) (ht : t=G.t) (hM : M=G.M) : PivotGraph where
  t := t
  M := M
  u := fun i => Fin.cast ht.symm (G.u (Fin.cast hM i))
  v := fun i => Fin.cast ht.symm (G.v (Fin.cast hM i))
  a := fun i => G.a (Fin.cast hM i)
  loopless := by subst t;subst M;exact G.loopless
  a_pos := fun i => G.a_pos (Fin.cast hM i)

theorem pivotGraphWithHeaders_eq (G : PivotGraph) (t M : ℕ) (ht : t=G.t) (hM : M=G.M) :
    pivotGraphWithHeaders G t M ht hM=G := by
  subst t;subst M
  rfl
end SSSP.Primitives
