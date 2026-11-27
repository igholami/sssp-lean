import SSSP.Local.OwnerCorridorConstruction

set_option autoImplicit false
namespace SSSP.Local.OwnerDecomp
open SSSP.Model SSSP.Primitives
open scoped Classical

structure PivotCorridorEdge (G : PosGraph) where
  src : Fin G.n
  dst : Fin G.n
  cut : Fin G.m
  weight : ℝ

/-- Extract one compressed edge using only retained corridor-sweep arrays.
The root has no incoming edge. -/
noncomputable def readPivotCorridor {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (v : Fin G.n) :
    Comp (Option (PivotCorridorEdge G)) :=
  Comp.bind (Comp.emit .arrayRead (data.rooted.forest.parent v)) fun parent =>
    Comp.bind (Comp.emit .branch parent) fun previous =>
      match previous with
      | none => Comp.pure none
      | some p => Comp.bind (Comp.emit .arrayRead (data.nearest p)) fun anchor =>
          Comp.bind (Comp.emit .arrayRead (data.rooted.edge v)) fun incoming =>
            Comp.bind (Comp.emit .arrayRead (data.maximum p)) fun old =>
              Comp.bind (extendCorridorMaximum G.toMultigraph incoming old) fun maximum =>
                Comp.bind (Comp.emit .branch maximum) fun cut =>
                  match cut with
                  | none => Comp.pure none
                  | some e => Comp.bind (Comp.emit .arrayRead (G.w e)) fun weight =>
                      Comp.bind (Comp.emit .realCopy weight) fun copied =>
                        Comp.pure (some ⟨v,anchor,e,copied⟩)

theorem readPivotCorridor_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (v : Fin G.n) :
    (readPivotCorridor data v).cost ≤ 18 := by
  unfold readPivotCorridor
  simp only [Comp.bind_cost',Comp.emit_cost,Comp.emit_val]
  cases hp : data.rooted.forest.parent v with
  | none => simp only [Comp.pure_cost]; omega
  | some p =>
    have h := extendCorridorMaximum_cost G.toMultigraph (data.rooted.edge v) (data.maximum p)
    simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val]
    cases hm : (extendCorridorMaximum G.toMultigraph (data.rooted.edge v) (data.maximum p)).val <;>
      simp only [Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.pure_cost] <;> omega

@[simp] theorem readPivotCorridor_val {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (v : Fin G.n) :
    (readPivotCorridor data v).val = match data.rooted.forest.parent v with
      | none => none
      | some p => ((extendCorridorMaximum G.toMultigraph
          (data.rooted.edge v) (data.maximum p)).val).map
          (fun e => ⟨v,data.nearest p,e,G.w e⟩) := by
  simp only [readPivotCorridor,Comp.bind_val',Comp.emit_val]
  cases hp : data.rooted.forest.parent v with
  | none => rfl
  | some p =>
    simp only [Comp.bind_val',Comp.emit_val]
    cases hm : (extendCorridorMaximum G.toMultigraph (data.rooted.edge v) (data.maximum p)).val <;>
      simp only [Comp.bind_val',Comp.emit_val,Comp.pure_val,Option.map_none,Option.map_some]

/-- Every nonroot pivot produces its genuine nearest-pivot corridor and its
physical path bottleneck, by the verified retained sweep values. -/
theorem readPivotCorridor_correct {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (v : Fin G.n)
    (hv : v ∈ pivotSetA G T b) (hne : v ≠ data.root) :
    ∃ e, (readPivotCorridor data v).val = some e ∧ e.src = v ∧
      IsCorridor G T (pivotSetA G T b) e.dst v ∧ e.weight = b_T T v e.dst := by
  have hparent : treeParent T data.root v ≠ none := by
    intro h
    exact hne ((treeParent_eq_none_iff T data.root v).mp h)
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp hparent
  have hmarked : data.pivot = fun z => decide (z ∈ pivotSetA G T b) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using data.pivot_spec z
  let marked := fun z => decide (z ∈ pivotSetA G T b)
  let a := nearestMarkedAncestor (rootedOfTree T data.root) marked p
  have hcorr := nearestProperAncestor_isCorridor G T b data.root v p data.root_pivot hv hp
  change IsCorridor G T (pivotSetA G T b) a v at hcorr
  let cut := corridorCutEdge G T v a hcorr.2.2.1.symm
  let edge : PivotCorridorEdge G := ⟨v,a,cut,G.w cut⟩
  refine ⟨edge,?_,rfl,hcorr,?_⟩
  · have hroot : ∀ z, treeParent T data.root z = none → data.pivot z = true := by
      intro z hz
      have he := (treeParent_eq_none_iff T data.root z).mp hz
      apply (data.pivot_spec z).mpr
      simpa only [he] using data.root_pivot
    have hnear : data.nearest p = a := by
      rw [data.nearest_spec,data.rooted.forest_eq,hmarked]
    rw [readPivotCorridor_val,data.rooted.forest_eq]
    change (match treeParent T data.root v with
      | none => none
      | some p => ((extendCorridorMaximum G.toMultigraph
          (data.rooted.edge v) (data.maximum p)).val).map
          (fun e => ⟨v,data.nearest p,e,G.w e⟩)) = some edge
    rw [hp]
    dsimp only
    rw [data.maximum_spec,data.rooted.edge_eq,
      corridorIncomingMaximum G T data.root data.pivot hroot v p hp]
    rw [hmarked]
    change ((scanCorridorMaximum G.toMultigraph (treePath T v a).edgeList).val).map
      (fun e => ⟨v,data.nearest p,e,G.w e⟩) = some edge
    rw [scanCorridorMaximum_canonical G T v a hcorr.2.2.1.symm,hnear]
    rfl
  · exact (corridorCutEdge_spec G T v a hcorr.2.2.1.symm).2.2.1

@[simp] theorem readPivotCorridor_root {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) :
    (readPivotCorridor data data.root).val = none := by
  have hp : data.rooted.forest.parent data.root = none := by
    rw [data.rooted.forest_eq]
    exact (treeParent_eq_none_iff T data.root data.root).mpr rfl
  rw [readPivotCorridor_val,hp]


noncomputable def collectPivotCorridors {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) :
    List (Fin G.n) → Comp (List (PivotCorridorEdge G))
  | [] => Comp.pure []
  | v :: vs => Comp.bind (readPivotCorridor data v) fun edge =>
      Comp.bind (collectPivotCorridors data vs) fun tail =>
        match edge with
        | none => Comp.pure tail
        | some e => Comp.emit .arrayWrite (e :: tail)

theorem collectPivotCorridors_cost {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (vs : List (Fin G.n)) :
    (collectPivotCorridors data vs).cost ≤ 19 * vs.length := by
  induction vs with
  | nil => simp [collectPivotCorridors]
  | cons v vs ih =>
    have hv := readPivotCorridor_cost data v
    simp only [collectPivotCorridors,Comp.bind_cost',Comp.bind_val',List.length_cons]
    cases (readPivotCorridor data v).val <;> simp only [Comp.pure_cost,Comp.emit_cost] <;> omega

theorem collectPivotCorridors_mem {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (vs : List (Fin G.n))
    (e : PivotCorridorEdge G) :
    e ∈ (collectPivotCorridors data vs).val ↔
      ∃ v ∈ vs, (readPivotCorridor data v).val = some e := by
  induction vs with
  | nil => simp [collectPivotCorridors]
  | cons v vs ih =>
    simp only [collectPivotCorridors,Comp.bind_val']
    cases hv : (readPivotCorridor data v).val with
    | none =>
      simp only [Comp.pure_val,ih]
      constructor
      · rintro ⟨w,hw,hr⟩
        exact ⟨w,List.mem_cons_of_mem v hw,hr⟩
      · rintro ⟨w,hw,hr⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · rw [hv] at hr; contradiction
        · exact ⟨w,hw,hr⟩
    | some a =>
      simp only [Comp.emit_val,List.mem_cons,ih]
      constructor
      · rintro (rfl | ⟨w,hw,hr⟩)
        · exact ⟨v,Or.inl rfl,hv⟩
        · exact ⟨w,Or.inr hw,hr⟩
      · rintro ⟨w,hw,hr⟩
        rcases hw with rfl | hw
        · exact Or.inl (Option.some.inj (hr.symm.trans hv))
        · exact Or.inr ⟨w,hw,hr⟩

theorem collectPivotCorridors_endpoints {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (vs : List (Fin G.n))
    (hvs : ∀ v, v ∈ vs ↔ v ∈ pivotSetA G T b)
    (e : PivotCorridorEdge G) (he : e ∈ (collectPivotCorridors data vs).val) :
    e.src ∈ vs ∧ e.dst ∈ vs ∧
      IsCorridor G T (pivotSetA G T b) e.dst e.src ∧ e.weight = b_T T e.src e.dst := by
  obtain ⟨v,hv,hread⟩ := (collectPivotCorridors_mem data vs e).mp he
  have hne : v ≠ data.root := by
    intro hh
    subst v
    rw [readPivotCorridor_root] at hread
    contradiction
  obtain ⟨a,ha,has,hac,haw⟩ := readPivotCorridor_correct data v ((hvs v).mp hv) hne
  have heq : a = e := Option.some.inj (ha.symm.trans hread)
  subst e
  exact ⟨has.symm ▸ hv,(hvs a.dst).mpr hac.1,has.symm ▸ hac,has.symm ▸ haw⟩

theorem collectPivotCorridors_length {G : PosGraph} {T : SpanningTree G.toMultigraph}
    {b : ℕ} (data : OwnerCorridorData G T b) (vs : List (Fin G.n)) :
    (collectPivotCorridors data vs).val.length ≤ vs.length := by
  induction vs with
  | nil => simp [collectPivotCorridors]
  | cons v vs ih =>
    simp only [collectPivotCorridors,Comp.bind_val',List.length_cons]
    cases (readPivotCorridor data v).val <;> simp only [Comp.pure_val,Comp.emit_val,List.length_cons] <;> omega

end SSSP.Local.OwnerDecomp
