import SSSP.Outer.StoredZeroContractionGraph

/-! Walk projection and lifting use only the returned edge records and the
stored partition certificates, independently of their construction algorithm. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local
open scoped Classical

theorem StoredZeroPartition.representative_reachable {G : Multigraph} {s : Fin G.n}
    (partition : StoredZeroPartition G s) (c : Fin partition.size) :
    G.Reachable s (partition.representative c) :=
  (partition.present_iff _).mp (by rw [partition.representative_eq];rfl)

theorem storedZeroGraph_projectWalk {G : Multigraph} {s : Fin G.n}
    (partition : StoredZeroPartition G s) (data : StoredZeroGraphData G partition)
    {x y : Fin G.n} (walk : G.Walk x y) (hx : G.Reachable s x)
    {cx cy : Fin partition.size} (hcx : partition.projection x=some cx)
    (hcy : partition.projection y=some cy) :
    ∃ projected : data.graph.Walk cx cy,projected.len≤walk.len := by
  induction walk generalizing cx cy with
  | nil x =>
    rw [hcx,Option.some.injEq] at hcy
    subst hcy
    exact ⟨Multigraph.Walk.nil (G := data.graph) cx,le_refl _⟩
  | @cons x y z e hstep rest ih =>
    have hy : G.Reachable s y := G.reachable_trans hx ⟨.cons e hstep (.nil y)⟩
    have hsome : (partition.projection y).isSome := (partition.present_iff _).mpr hy
    obtain ⟨middle,hmiddle⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨tail,htail⟩ := ih hy hmiddle hcy
    by_cases he : cx=middle
    · subst middle
      exact ⟨tail,by simp only [Multigraph.Walk.len];linarith [G.w_nonneg e]⟩
    · have hkept : ∃ ec : Fin data.graph.m,data.original ec=e := by
        rcases hstep with ⟨hu,hv⟩ | ⟨hu,hv⟩
        · exact data.complete e cx middle (hu.symm ▸ hcx) (hv.symm ▸ hmiddle) he
        · exact data.complete e middle cx (hu.symm ▸ hmiddle) (hv.symm ▸ hcx) (Ne.symm he)
      obtain ⟨ec,hec⟩ := hkept
      have hstepC : data.graph.EdgeStep cx middle ec := by
        have hs := data.src_eq ec
        have ht := data.dst_eq ec
        rw [hec] at hs ht
        rcases hstep with ⟨hu,hv⟩ | ⟨hu,hv⟩
        · rw [hu,hcx,Option.some.injEq] at hs
          rw [hv,hmiddle,Option.some.injEq] at ht
          exact Or.inl ⟨hs.symm,ht.symm⟩
        · rw [hu,hmiddle,Option.some.injEq] at hs
          rw [hv,hcx,Option.some.injEq] at ht
          exact Or.inr ⟨hs.symm,ht.symm⟩
      refine ⟨.cons ec hstepC tail,?_⟩
      simp only [Multigraph.Walk.len,data.weight_eq,hec]
      linarith

private theorem storedWalkLift {G H : Multigraph} (f : Fin G.n → Fin H.n)
    (hstep : ∀ {x y : Fin G.n} {e : Fin G.m},G.EdgeStep x y e →
      ∃ walk : H.Walk (f x) (f y),walk.len=G.w e)
    {x y : Fin G.n} (walk : G.Walk x y) :
    ∃ lifted : H.Walk (f x) (f y),lifted.len=walk.len := by
  induction walk with
  | nil x => exact ⟨.nil (f x),rfl⟩
  | cons e he rest ih =>
    obtain ⟨first,hfirst⟩ := hstep he
    obtain ⟨tail,htail⟩ := ih
    exact ⟨first.append tail,by simp only [Multigraph.Walk.len_append,Multigraph.Walk.len,hfirst,htail]⟩

theorem storedZeroGraph_liftWalk {G : Multigraph} {s : Fin G.n}
    (partition : StoredZeroPartition G s) (data : StoredZeroGraphData G partition)
    {cx cy : Fin partition.size} (walk : data.graph.Walk cx cy) :
    ∃ lifted : G.Walk (partition.representative cx) (partition.representative cy),lifted.len=walk.len := by
  apply storedWalkLift partition.representative _ walk
  intro a b ec hstep
  have hs := data.src_eq ec
  have ht := data.dst_eq ec
  have hru : G.Reachable s (G.u (data.original ec)) :=
    (partition.present_iff _).mp (by rw [hs];rfl)
  have hrv : G.Reachable s (G.v (data.original ec)) :=
    (partition.present_iff _).mp (by rw [ht];rfl)
  rcases hstep with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have hz1 : SameZeroComp G (partition.representative a) (G.u (data.original ec)) :=
      (partition.same_iff _ _ (partition.representative_reachable a) hru).mp
        (by rw [partition.representative_eq,hs,hu])
    have hz2 : SameZeroComp G (G.v (data.original ec)) (partition.representative b) :=
      (partition.same_iff _ _ hrv (partition.representative_reachable b)).mp
        (by rw [ht,hv,partition.representative_eq])
    obtain ⟨z1,hz1⟩ := exists_zero_walk_of_sameZeroComp G hz1
    obtain ⟨z2,hz2⟩ := exists_zero_walk_of_sameZeroComp G hz2
    refine ⟨z1.append (.cons (data.original ec) (Or.inl ⟨rfl,rfl⟩) z2),?_⟩
    simp only [Multigraph.Walk.len_append,Multigraph.Walk.len,hz1,hz2,data.weight_eq]
    ring
  · have hz1 : SameZeroComp G (partition.representative a) (G.v (data.original ec)) :=
      (partition.same_iff _ _ (partition.representative_reachable a) hrv).mp
        (by rw [partition.representative_eq,ht,hv])
    have hz2 : SameZeroComp G (G.u (data.original ec)) (partition.representative b) :=
      (partition.same_iff _ _ hru (partition.representative_reachable b)).mp
        (by rw [hs,hu,partition.representative_eq])
    obtain ⟨z1,hz1⟩ := exists_zero_walk_of_sameZeroComp G hz1
    obtain ⟨z2,hz2⟩ := exists_zero_walk_of_sameZeroComp G hz2
    refine ⟨z1.append (.cons (data.original ec) (Or.inr ⟨rfl,rfl⟩) z2),?_⟩
    simp only [Multigraph.Walk.len_append,Multigraph.Walk.len,hz1,hz2,data.weight_eq]
    ring

theorem storedZeroGraph_connected {G : Multigraph} {s : Fin G.n}
    (partition : StoredZeroPartition G s) (data : StoredZeroGraphData G partition) :
    ∀ a b : Fin partition.size,data.graph.Reachable a b := by
  intro a b
  obtain ⟨walk⟩ := G.reachable_trans (G.reachable_symm (partition.representative_reachable a))
    (partition.representative_reachable b)
  obtain ⟨projected,_⟩ := storedZeroGraph_projectWalk partition data walk
    (partition.representative_reachable a) (partition.representative_eq a) (partition.representative_eq b)
  exact ⟨projected⟩

def StoredZeroGraphData.posGraph {G : Multigraph} {s : Fin G.n}
    {partition : StoredZeroPartition G s} (data : StoredZeroGraphData G partition) : PosGraph where
  toMultigraph := data.graph
  n_pos := by
    change 1≤partition.size
    have h:=partition.source.isLt
    omega
  w_pos := data.weight_pos
  connected := storedZeroGraph_connected partition data

theorem storedZeroGraph_dist_eq {G : Multigraph} {s : Fin G.n}
    (partition : StoredZeroPartition G s) (data : StoredZeroGraphData G partition)
    (v : Fin G.n) (c : Fin partition.size) (hcv : partition.projection v=some c) :
    G.dist s v=data.posGraph.dist partition.source c := by
  have hrv : G.Reachable s v := (partition.present_iff _).mp (by rw [hcv];rfl)
  have hs_same : SameZeroComp G s (partition.representative partition.source) :=
    (partition.same_iff _ _ (G.reachable_refl s) (partition.representative_reachable _)).mp
      (by rw [partition.source_eq,partition.representative_eq])
  have hv_same : SameZeroComp G v (partition.representative c) :=
    (partition.same_iff _ _ hrv (partition.representative_reachable c)).mp
      (by rw [hcv,partition.representative_eq])
  obtain ⟨d1,hd1,_,⟨p1,hp1⟩,_⟩ := G.dist_eq_coe_of_reachable hrv
  obtain ⟨d2,hd2,_,⟨q2,hq2⟩,_⟩ := data.posGraph.dist_eq_coe_of_reachable
    (storedZeroGraph_connected partition data partition.source c)
  rw [hd1,hd2]
  congr 1
  apply le_antisymm
  · obtain ⟨p2,hp2⟩ := storedZeroGraph_liftWalk partition data q2
    obtain ⟨zs,hzs⟩ := exists_zero_walk_of_sameZeroComp G hs_same
    obtain ⟨zv,hzv⟩ := exists_zero_walk_of_sameZeroComp G (sameZeroComp_symm G hv_same)
    let whole := zs.append (p2.append zv)
    have hle := G.dist_le_walk whole
    rw [hd1] at hle
    have hlen : whole.len=d2 := by
      simp only [whole,Multigraph.Walk.len_append,hzs,hzv,hp2,hq2]
      ring
    rw [hlen] at hle
    exact WithTop.coe_le_coe.mp hle
  · obtain ⟨q1,hq1⟩ := storedZeroGraph_projectWalk partition data p1 (G.reachable_refl s) partition.source_eq hcv
    have hle := data.posGraph.dist_le_walk q1
    rw [hd2] at hle
    have hh := WithTop.coe_le_coe.mp hle
    linarith

end SSSP.Outer
