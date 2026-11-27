import SSSP.Outer.OuterGridConstruction
import SSSP.Local.GridClassificationCounts

/-! Corridor events are read from the retained cut-edge IDs, classified on the
returned global grid, and retain both owner-auxiliary endpoints and weight. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)} {hmst : T.IsMST}

def outerCorridorRecord (n : ℕ) (e : Fin G.m) : WeightedMergeRecord (n+G.n) :=
  (Fin.natAdd n (D.owner (G.u e)), Fin.natAdd n (D.owner (G.v e)), G.w e)

noncomputable def classifyOuterCorridor (p : OuterGridPreparation D cert hmst)
    (n : ℕ) (e : Fin G.m) (he : e ∈ D.cutEdges) :
    Comp {out : ClassifiedJoinRecord p.support.grid (n+G.n) //
      out.original = outerCorridorRecord (D := D) n e} := by
  let u := Comp.emit .arrayRead (G.u e)
  let v := Comp.emit .arrayRead (G.v e)
  let ownerU := Comp.emit .arrayRead (D.owner u.val)
  let ownerV := Comp.emit .arrayRead (D.owner v.val)
  let source := Comp.emit .wordAdd (Fin.natAdd n ownerU.val)
  let target := Comp.emit .wordAdd (Fin.natAdd n ownerV.val)
  let weight := Comp.emit .arrayRead (G.w e)
  let input : WindowedJoinRecord p.support.grid (n+G.n) := {
    original := (source.val, target.val, weight.val)
    lo := 0
    hi := p.support.grid.len
    coverage := by
      have hc := p.inputs.cover_corridor e he
      rw [p.grid_eq] at hc
      obtain ⟨i, hlo, hhi⟩ := hc
      exact ⟨i, hlo, hhi, Nat.zero_le _, Nat.le_of_lt i.isLt⟩ }
  let classified := classifyWindowedJoinRecord p.support.grid input
  exact {
    val := ⟨classified.val.val, classified.val.property⟩
    trace := u.trace ++ v.trace ++ ownerU.trace ++ ownerV.trace ++
      source.trace ++ target.trace ++ weight.trace ++ classified.trace }

theorem classifyOuterCorridor_cost (p : OuterGridPreparation D cert hmst)
    (n : ℕ) (e : Fin G.m) (he : e ∈ D.cutEdges) :
    (classifyOuterCorridor p n e he).cost ≤
      34+32*(Nat.clog 2 (p.support.grid.len+2)+1) := by
  unfold classifyOuterCorridor
  simp only [Comp.cost, List.length_append, Comp.emit, List.length_cons, List.length_nil]
  have hc : ∀ input : WindowedJoinRecord p.support.grid (n+G.n),
      input.lo = 0 → input.hi = p.support.grid.len →
      (classifyWindowedJoinRecord p.support.grid input).trace.length ≤
        27+32*(Nat.clog 2 (p.support.grid.len+2)+1) := by
    intro input hlo hhi
    have hh := classifyWindowedJoinRecord_cost p.support.grid input
    simpa only [hlo, hhi, Nat.sub_zero, Comp.cost] using hh
  calc
    _ ≤ 1+1+1+1+1+1+1+(27+32*(Nat.clog 2 (p.support.grid.len+2)+1)) := by
      gcongr
      exact hc _ rfl rfl
    _ = _ := by omega

noncomputable def buildOuterCorridorClasses (p : OuterGridPreparation D cert hmst) (n : ℕ) :
    (edges : List (Fin G.m)) → (∀ e ∈ edges, e ∈ D.cutEdges) →
      Comp (List (ClassifiedJoinRecord p.support.grid (n+G.n)))
  | [], _ => Comp.pure []
  | e :: rest, he => Comp.bind (classifyOuterCorridor p n e (he e List.mem_cons_self)) fun head =>
      Comp.bind (buildOuterCorridorClasses p n rest (fun f hf => he f (List.mem_cons_of_mem _ hf))) fun tail =>
        Comp.emit .arrayWrite (head.val :: tail)

theorem buildOuterCorridorClasses_originals (p : OuterGridPreparation D cert hmst) (n : ℕ)
    (edges : List (Fin G.m)) (he : ∀ e ∈ edges, e ∈ D.cutEdges) :
    (buildOuterCorridorClasses p n edges he).val.map ClassifiedJoinRecord.original =
      edges.map (outerCorridorRecord (D := D) n) := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    simp only [buildOuterCorridorClasses, Comp.bind_val', Comp.emit_val, List.map_cons,
      (classifyOuterCorridor p n e (he e List.mem_cons_self)).val.property, ih]

theorem buildOuterCorridorClasses_cost (p : OuterGridPreparation D cert hmst) (n : ℕ)
    (edges : List (Fin G.m)) (he : ∀ e ∈ edges, e ∈ D.cutEdges) :
    (buildOuterCorridorClasses p n edges he).cost ≤
      (35+32*(Nat.clog 2 (p.support.grid.len+2)+1))*edges.length := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have hh := classifyOuterCorridor_cost p n e (he e List.mem_cons_self)
    have ht := ih (fun f hf => he f (List.mem_cons_of_mem _ hf))
    simp only [buildOuterCorridorClasses, Comp.bind_cost', Comp.emit_cost, List.length_cons]
    nlinarith

end SSSP.Outer
