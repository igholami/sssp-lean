import SSSP.Local.RuntimeTinyJoinOrder

/-! The constructed finite separate grid covers every significant actual
runtime block edge. This is a graph/scale proof; no operation count is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {data : OwnerConstructionData (reducedGraph G T) (reducedSpanningTree G T) (localB G.n)}
    {computed : ComputedRuntimeThresholds (localRadialParams G T data.decomp)}
    (p : RuntimeNamedSupportPrelude G T data computed)

 theorem runtimeBlockEdge_le_scale (hlarge : 2*(L G.n)^4<G.n)
    (B : Fin computed.prepared.partition.size) (e : Fin (computed.trees B).block.graph.m) :
    (computed.trees B).block.graph.w e≤3*(data.decomp.h : ℝ)*
      ((localRadialParams G T data.decomp).K : ℝ)^2*(p.scales B).val := by
  let P := localRadialParams G T data.decomp
  let block := (computed.trees B).block
  let x := computed.prepared.packing.index.symm (block.embed (block.graph.u e))
  let y := computed.prepared.packing.index.symm (block.embed (block.graph.v e))
  have hedge := block.local_arc (block.graph.u e) (block.graph.v e) e (Or.inl ⟨rfl,rfl⟩)
  have harc : (computed.prepared.packing.index y,block.graph.w e)∈
      (radialMacroFreeGraph P computed.prepared.packing.index computed.prepared.arcs).adj
        (computed.prepared.packing.index x) := by
    simpa only [x,y,Equiv.apply_symm_apply] using hedge
  obtain ⟨kind,hkind,hfree,hweight⟩ := (radialMacroFreeGraph_mem P computed.prepared.packing.index
    computed.prepared.arcs computed.prepared.arcs_complete x y (block.graph.w e)).mp harc
  have hx : computed.prepared.partition.stateBlock (computed.prepared.packing.index x)=B := by
    simpa only [x,Equiv.apply_symm_apply] using
      ((block.range_iff (block.embed (block.graph.u e))).mpr ⟨block.graph.u e,rfl⟩)
  have hy : computed.prepared.partition.stateBlock (computed.prepared.packing.index y)=B := by
    simpa only [y,Equiv.apply_symm_apply] using
      ((block.range_iff (block.embed (block.graph.v e))).mpr ⟨block.graph.v e,rfl⟩)
  have hsame := (computed.prepared.partition.same_iff x y).mp (hx.trans hy.symm)
  obtain ⟨edge,hk⟩ := radialInternal_macroFree_kind P hkind hfree hsame
  subst kind
  change block.graph.w e=(reducedGraph G T).w edge at hweight
  have hxB : P.blockOf x=computed.prepared.partition.canonicalEquiv B := by
    have hh := computed.prepared.partition.canonicalEquiv_block x
    rw [hx] at hh
    exact hh.symm
  have hbound := block_intrastate_edge_le G T hlarge data.decomp hxB hkind
  rw [hweight]
  rw [(p.scales B).property]
  exact hbound

 theorem runtimeSeparateCoefficient_le :
    3*(data.decomp.h : ℝ)*((localRadialParams G T data.decomp).K : ℝ)^2≤
      (2 : ℝ)^runtimeSeparateSteps G T data := by
  let block:=localB G.n
  let q:=Nat.clog 2 (block+2)
  have hp:=Nat.le_pow_clog (by decide : 1<2) (block+2)
  have hK:=(localK_bounds block).2
  have hKsq : (2^localLogK block)^2≤(16*(block+1))^2 :=
    Nat.pow_le_pow_left (Nat.le_of_lt hK) 2
  have hsize : 3*(block+1)*(2^localLogK block)^2≤2048*(block+2)^3 :=by
    have hm:=Nat.mul_le_mul_left (3*(block+1)) hKsq
    nlinarith
  have hp3:=Nat.pow_le_pow_left hp 3
  have hbound : 3*(block+1)*(2^localLogK block)^2≤2^(3*q+11) :=by
    rw [pow_add]
    norm_num
    have he : (2^q)^3=2^(3*q) :=by rw [←pow_mul,Nat.mul_comm]
    change (block+2)^3≤(2^q)^3 at hp3
    rw [he] at hp3
    nlinarith
  have exponent : 3*q+11≤runtimeSeparateSteps G T data :=by
    change 3*q+11≤12+3*q
    omega
  have hn:=hbound.trans (Nat.pow_le_pow_right (by decide : 1≤2) exponent)
  change (3 : ℝ)*((block+1 : ℕ) : ℝ)*((2^localLogK block : ℕ) : ℝ)^2≤_
  exact_mod_cast hn

 theorem runtimeSeparateEdge_coverage (hlarge : 2*(L G.n)^4<G.n)
    (prelude : StoredLocalTypeIData p) (B : Fin computed.prepared.partition.size)
    (unaligned : (prelude.cutoffs.2 B).classID=none)
    (grid : StoredSeparateGrid (runtimeSeparateSteps G T data) (p.scales B).val (RuntimeSeparateCap p B))
    (e : Fin (computed.trees B).block.graph.m)
    (habove : (prelude.cutoffs.2 B).value≤(computed.trees B).block.graph.w e) :
    ∃i : Fin grid.grid.len,grid.grid.base i≤(computed.trees B).block.graph.w e ∧
      (computed.trees B).block.graph.w e<2*grid.grid.base i := by
  have hlower : (p.scales B).val≤(computed.trees B).block.graph.w e := by
    rw [←(prelude.cutoffs.2 B).unaligned unaligned]
    exact habove
  have hs : 0≤(p.scales B).val := by
    rw [(p.scales B).property]
    exact blockScale_nonneg G T data.decomp _
  have hupper := (runtimeBlockEdge_le_scale p hlarge B e).trans
    (mul_le_mul_of_nonneg_right (runtimeSeparateCoefficient_le (data:=data)) hs)
  exact grid.covers _ hlower hupper

end SSSP.Local
