import SSSP.Local.StoredPivotBottleneck

/-! Explicit preprocessing cost before specializing the local pivot-count bound. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local.OwnerDecomp
open SSSP.Model SSSP.Primitives
open scoped Classical

def pivotBottleneckWork (vertices pivots factor : ℕ) : ℕ :=
  8*vertices+3*Nat.clog 2 (pivots+2)*pivots+200*pivots+
    3*pivots*ufB1 pivots+1100*treeQueryOverhead*(2*pivots+1)+
    2*pivots*(30*(Nat.log 2 factor+1)+12)+1

theorem buildStoredPivotBottleneck_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (D : OwnerDecomp G T b) (corridors : OwnerCorridorData G T b)
    (pivots : List (Fin G.n)) (hn : pivots.Nodup)
    (hpivots : ∀v,v∈pivots ↔v∈pivotSetA G T b)
    (owner : Fin G.n → Fin G.n) (howner : ∀v,owner v=D.owner v)
    (howner_mem : ∀v,owner v∈pivots) (factor : ℕ) :
    (buildStoredPivotBottleneck D corridors pivots hn hpivots owner howner howner_mem factor).cost≤
      pivotBottleneckWork G.n pivots.length factor := by
  let packing:=packVertices pivots hn
  let edges:=collectPivotCorridors corridors pivots
  have he : ∀e∈edges.val,e.src∈pivots ∧e.dst∈pivots := by
    intro e hm
    exact ⟨(collectPivotCorridors_endpoints corridors pivots hpivots e hm).1,
      (collectPivotCorridors_endpoints corridors pivots hpivots e hm).2.1⟩
  let records:=copyPackedPivotCorridors packing.val edges.val he
  have hw : ∀e∈edges.val,0≤e.weight := by
    intro e hm
    rw [(collectPivotCorridors_endpoints corridors pivots hpivots e hm).2.2.2]
    exact b_T_nonneg T _ _
  have hnn:=packedPivotRecords_nonneg packing.val edges.val he hw
  let index:=buildStoredRecordBottleneck records.val.val hnn
  let scaled:=buildScaledBottleneckIndex index.val.index factor
  let owners:=buildPackedOwners packing.val owner howner_mem
  have hp : packing.val.inverse.size=pivots.length := by
    simpa only [Array.length_toList] using congrArg List.length packing.val.inverse_eq
  have hr : records.val.val.length=edges.val.length := copyPackedPivotCorridors_length _ _ _
  have hel : edges.val.length≤pivots.length := collectPivotCorridors_length corridors pivots
  have hpos : 1≤packing.val.inverse.size := by
    have hi:=(packing.val.identifier (owner G.defaultRoot) (howner_mem _)).isLt
    omega
  have hs : index.val.size≤2*pivots.length := by
    have hh:=buildStoredRecordBottleneck_size records.val.val hnn
    change index.val.size=packing.val.inverse.size+records.val.val.length at hh
    omega
  have hcpack:=packVertices_cost pivots hn
  have hcedges:=collectPivotCorridors_cost corridors pivots
  have hcrecords:=copyPackedPivotCorridors_cost packing.val edges.val he
  have hcindex:=buildStoredRecordBottleneck_cost records.val.val hnn hpos
  have hcscaled:=buildScaledBottleneckIndex_cost index.val.index factor
  have hcowners:=buildPackedOwners_cost packing.val owner howner_mem
  change packing.cost=2*G.n+4*pivots.length at hcpack
  change edges.cost≤19*pivots.length at hcedges
  change records.cost=14*edges.val.length at hcrecords
  change index.cost≤_ at hcindex
  simp only [hp,hr] at hcindex
  change scaled.cost≤ index.val.size*(30*(Nat.log 2 factor+1)+12) at hcscaled
  change owners.cost=6*G.n at hcowners
  have hclog:=Nat.clog_mono_right 2 (show edges.val.length+2≤pivots.length+2 by omega)
  have hsort : 3*Nat.clog 2 (edges.val.length+2)*edges.val.length≤
      3*Nat.clog 2 (pivots.length+2)*pivots.length :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hclog) hel
  have hscale : scaled.cost≤2*pivots.length*(30*(Nat.log 2 factor+1)+12) :=
    hcscaled.trans (Nat.mul_le_mul_right _ hs)
  have htree : 1100*treeQueryOverhead*(pivots.length+edges.val.length+1)≤
      1100*treeQueryOverhead*(2*pivots.length+1) := Nat.mul_le_mul_left _ (by omega)
  unfold buildStoredPivotBottleneck
  simp only [Comp.cost,List.length_append]
  change packing.cost+edges.cost+records.cost+index.cost+scaled.cost+owners.cost≤_
  unfold pivotBottleneckWork
  omega

/-- The local fourth-power block size absorbs sorting and scaled-height preprocessing. -/
theorem pivotBottleneckWork_local_linear (N A : ℕ) (hN : 1≤N) (hA : 1≤A)
    (hAN : A≤N) (hcard : A≤2*(1+N/(L N)^4)) (hlarge : 2*(L N)^4<N) :
    pivotBottleneckWork N A N≤100000*N := by
  have hL:=L_ge_one N
  have hLb : L N≤(L N)^4 := by
    have hsq : L N≤(L N)^2 := by nlinarith
    have hfour : (L N)^2≤((L N)^2)^2 := by nlinarith
    nlinarith
  have hLN : L N≤N := by omega
  have hquot : N/(L N)^4*L N≤N :=
    (Nat.mul_le_mul_left (N/(L N)^4) hLb).trans (Nat.div_mul_le_self N ((L N)^4))
  have hprod : A*L N≤4*N := by
    have hh:=Nat.mul_le_mul_right (L N) hcard
    nlinarith
  have hclog : Nat.clog 2 (A+2)≤L N := Nat.clog_mono_right 2 (by omega)
  have hlog : Nat.log 2 N≤L N := (Nat.log_le_clog 2 N).trans
    (Nat.clog_mono_right 2 (by omega : N≤N+2))
  have huf : ufB1 A≤L N+1 := by
    have h1:=ufB1_le_ufB2 A hA
    have h2:=ufB2_le_ufB3 A hA
    have h3 : L A≤L N := Nat.clog_mono_right 2 (by omega)
    unfold ufB3 at h2
    omega
  have hc:=Nat.mul_le_mul_left (3*A) hclog
  have hu:=Nat.mul_le_mul_left (3*A) huf
  have hs:=Nat.mul_le_mul_left (2*A)
    (show 24*(Nat.log 2 N+1)+12≤24*(L N+1)+12 by omega)
  unfold pivotBottleneckWork
  simp only [treeQueryOverhead]
  nlinarith

end SSSP.Local.OwnerDecomp
