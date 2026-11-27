import SSSP.Local.StoredRadialScalarConstruction
import SSSP.Local.NativeShellTreeBound
import SSSP.Primitives.ShellFingerClassification
import SSSP.Primitives.TreeVertexPass

/-! Propagate native indices from computed minimum-coordinate roots, consulting
only bounded neighboring entries of stored per-component geometric grids. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

structure StoredNativeShellForest where
  forest : RootedForest G.n
  component : Fin G.n → Fin G.n
  grids : Fin G.n → Array ℝ
  parent_near : ∀ v p,forest.parent v=some p → ∃ e : Fin G.m,
    P.isNearRadial e=true ∧ G.toMultigraph.EdgeStep v p e
  root_anchor : ∀ v,forest.parent v=none → P.coord v=P.compAnchor v
  grid_eq : ∀ v i (hi : i<(grids (component v)).size),
    (grids (component v))[i]'hi=P.compAnchor v*(P.K : ℝ)^i
  grid_capacity : ∀ v p,forest.parent v=some p →
    2*forest.depth p+5<(grids (component v)).size

theorem StoredNativeShellForest.native_root (input : StoredNativeShellForest P)
    (v : Fin G.n) (hv : input.forest.parent v=none) : P.nativeShell v=0 := by
  by_cases hp : 0<P.coord v
  · exact P.nativeShell_at_compAnchor hp (input.root_anchor v hv)
  · simp [RadialParams.nativeShell,hp]

theorem StoredNativeShellForest.native_bound (input : StoredNativeShellForest P) :
    ∀ v,P.nativeShell v≤2*input.forest.depth v := by
  apply P.nativeShell_bound_from_parent input.forest.parent input.forest.depth
  · intro v p hp
    have hh:=input.forest.depth_parent v p hp
    omega
  · exact input.parent_near
  · exact input.native_root P

theorem StoredNativeShellForest.grid_monotone (input : StoredNativeShellForest P)
    (v : Fin G.n) (hv : 0<P.coord v) :
    ∀ i j : Fin (input.grids (input.component v)).size,i.val≤j.val →
      (input.grids (input.component v))[i.val]≤(input.grids (input.component v))[j.val] := by
  intro i j hij
  rw [input.grid_eq v i.val i.isLt,input.grid_eq v j.val j.isLt]
  have hp : (P.K : ℝ)^i.val≤(P.K : ℝ)^j.val :=
    pow_le_pow_right₀ (by linarith [P.K_real_ge_two]) hij
  exact mul_le_mul_of_nonneg_left hp (le_of_lt (P.compAnchor_pos hv))

noncomputable def readStoredNativeShellCandidate (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) (v : Fin G.n) (parentShell : ℕ) : Comp ℕ :=
  let start := Comp.emit .wordSub (parentShell-2)
  let key := Comp.emit .arrayRead (input.component v)
  let grid := Comp.emit .arrayRead (input.grids key.val)
  let coordinate := Comp.emit .arrayRead (coordinates.coordinate v)
  let size := Comp.emit .arrayRead grid.val.size
  let ending := Comp.emit .wordAdd (start.val+5)
  let safe := Comp.emit .wordCmp (decide (ending.val<size.val))
  let branch := Comp.emit .branch safe.val
  let result := if hs : branch.val=true then
    scanStoredShellFinger grid.val coordinate.val 5 start.val (of_decide_eq_true hs)
    else Comp.pure 0
  {val := result.val,trace := start.trace++key.trace++grid.trace++coordinate.trace++size.trace++
    ending.trace++safe.trace++branch.trace++result.trace}

theorem readStoredNativeShellCandidate_correct (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) (v p : Fin G.n) (hp : input.forest.parent v=some p)
    (parentShell : ℕ) (hshell : parentShell=P.nativeShell p) :
    (readStoredNativeShellCandidate P coordinates input v parentShell).val=P.nativeShell v := by
  subst parentShell
  obtain ⟨e,he,hstep⟩ := input.parent_near v p hp
  have hv : 0<P.coord v := by
    have hn:=(P.isNearRadial_iff e).mp he
    rcases hstep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn.2.1
    · exact hn.2.2.1
  have hb:=input.native_bound P p
  have hc:=input.grid_capacity v p hp
  have hcap : P.nativeShell p-2+5<(input.grids (input.component v)).size := by omega
  have hw:=P.nativeShell_finger_window he hstep
  have hbound : P.nativeShell v+1<(input.grids (input.component v)).size := by omega
  have hi:=P.nativeShell_spec hv
  have hlo : (input.grids (input.component v))[P.nativeShell v]'(by omega)≤P.coord v := by
    rw [input.grid_eq];exact hi.1
  have hhi : P.coord v<(input.grids (input.component v))[P.nativeShell v+1]'hbound := by
    rw [input.grid_eq];exact hi.2
  simp only [readStoredNativeShellCandidate,Comp.emit_val,coordinates.coordinate_eq,
    hcap,decide_true,↓reduceDIte]
  exact scanStoredShellFinger_correct _ _ (input.grid_monotone P v hv) _ hbound hlo hhi
    5 (P.nativeShell p-2) hcap hw.1 hw.2

theorem readStoredNativeShellCandidate_cost (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) (v : Fin G.n) (parentShell : ℕ) :
    (readStoredNativeShellCandidate P coordinates input v parentShell).cost≤33 := by
  unfold readStoredNativeShellCandidate
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split_ifs with hs
  · have hh:=scanStoredShellFinger_cost (input.grids (input.component v))
      (coordinates.coordinate v) 5 (parentShell-2) (of_decide_eq_true hs)
    unfold Comp.cost at hh
    omega
  · simp only [Comp.pure,List.length_nil]
    omega

noncomputable def storedNativeShellStep (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) (v : Fin G.n) (cache : Fin G.n → ℕ) : Comp (Fin G.n → ℕ) :=
  Comp.bind (Comp.emit .arrayRead (input.forest.parent v)) fun parent =>
  Comp.bind (Comp.emit .branch parent) fun parent =>
    match parent with
    | none => Comp.emit .arrayWrite (Function.update cache v 0)
    | some p =>
      Comp.bind (Comp.emit .arrayRead (cache p)) fun previous =>
      Comp.bind (readStoredNativeShellCandidate P coordinates input v previous) fun shell =>
        Comp.emit .arrayWrite (Function.update cache v shell)

theorem storedNativeShellStep_self (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) (v : Fin G.n) (cache : Fin G.n → ℕ)
    (hi : ∀ p,input.forest.parent v=some p → cache p=P.nativeShell p) :
    (storedNativeShellStep P coordinates input v cache).val v=P.nativeShell v := by
  cases hp : input.forest.parent v with
  | none => simp [storedNativeShellStep,hp,Comp.bind_val',Comp.emit_val,input.native_root P v hp]
  | some p =>
    simp only [storedNativeShellStep,Comp.bind_val',Comp.emit_val,hp,Function.update_self]
    exact readStoredNativeShellCandidate_correct P coordinates input v p hp (cache p) (hi p hp)

theorem storedNativeShellStep_other (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) (v z : Fin G.n) (cache : Fin G.n → ℕ) (hne : z≠v) :
    (storedNativeShellStep P coordinates input v cache).val z=cache z := by
  cases hp : input.forest.parent v <;>
    simp [storedNativeShellStep,hp,Comp.bind_val',Comp.emit_val,Function.update_of_ne hne]

theorem storedNativeShellStep_cost (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) (v : Fin G.n) (cache : Fin G.n → ℕ) :
    (storedNativeShellStep P coordinates input v cache).cost≤37 := by
  cases hp : input.forest.parent v with
  | none => simp [storedNativeShellStep,hp,Comp.bind_cost',Comp.emit_cost]
  | some p =>
    have hh:=readStoredNativeShellCandidate_cost P coordinates input v (cache p)
    simp only [storedNativeShellStep,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,hp]
    omega

noncomputable def buildStoredNativeShells (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) :
    Comp {table : Fin G.n → ℕ // ∀ v,table v=P.nativeShell v} := by
  let order := buildTreeParentOrder input.forest
  let initial := Comp.emitN .arrayWrite G.n (fun _ : Fin G.n => 0)
  let run := runVertexPass (storedNativeShellStep P coordinates input) order.val.vertices initial.val
  have he := runVertexPass_correct (storedNativeShellStep P coordinates input)
    (fun p v => input.forest.parent v=some p) P.nativeShell
    (storedNativeShellStep_self P coordinates input)
    (fun v cache z hz => storedNativeShellStep_other P coordinates input v z cache hz)
    order.val.vertices.idxOf (fun p v hp => order.val.before v p hp)
    order.val.vertices (parentOrder_sorted order.val) initial.val (by
      intro v hv
      exact False.elim (hv (order.val.perm.mem_iff.mpr (List.mem_finRange v))))
  exact {val := ⟨run.val,fun v => congrFun he v⟩,trace := order.trace++initial.trace++run.trace}

theorem buildStoredNativeShells_cost (coordinates : StoredRadialCoordinateInput P)
    (input : StoredNativeShellForest P) :
    (buildStoredNativeShells P coordinates input).cost≤59*G.n+1 := by
  let order := buildTreeParentOrder input.forest
  have ho:=buildTreeParentOrder_cost input.forest
  have hr:=runVertexPass_cost (storedNativeShellStep P coordinates input) (fun _ => 37)
    (storedNativeShellStep_cost P coordinates input) order.val.vertices (fun _ => 0)
  have hsum : (order.val.vertices.map (fun _ => 37)).sum=37*order.val.vertices.length := by
    induction order.val.vertices with
    | nil => rfl
    | cons v rest ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih];omega
  rw [hsum,parentOrder_length] at hr
  unfold buildStoredNativeShells
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change order.cost+G.n+(runVertexPass (storedNativeShellStep P coordinates input)
    order.val.vertices (fun _ => 0)).cost≤_
  change order.cost≤21*G.n+1 at ho
  omega

end SSSP.Local
