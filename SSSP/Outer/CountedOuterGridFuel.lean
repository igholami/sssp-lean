import SSSP.Outer.OuterGridAlignment
import SSSP.Local.GridWidthBounds

/-! Compute the merged-grid recursion bound from returned word registers. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace SSSP.Outer
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Auxiliary RadialParams
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D))

private def keepValue {α : Type} (c : Comp α) : Comp {x : α // x=c.val} :=
  ⟨⟨c.val,rfl⟩,c.trace⟩
@[simp] private theorem keepValue_cost {α : Type} (c : Comp α) : (keepValue c).cost=c.cost := rfl

private def countItems {α : Type} : List α→ℕ→Comp ℕ
  | [],acc=>Comp.pure acc
  | _::rest,acc=>Comp.bind (Comp.emit .arrayRead ()) fun _=>
      Comp.bind (Comp.emit .wordAdd (acc+1)) fun next=>countItems rest next
private theorem countItems_val {α : Type} (xs : List α) (acc : ℕ) :
    (countItems xs acc).val=acc+xs.length := by
  induction xs generalizing acc with
  | nil=>simp [countItems]
  | cons item rest ih=>simp [countItems,Comp.bind_val',Comp.emit_val,ih];omega
private theorem countItems_cost {α : Type} (xs : List α) (acc : ℕ) :
    (countItems xs acc).cost=2*xs.length := by
  induction xs generalizing acc with
  | nil=>rfl
  | cons item rest ih=>simp [countItems,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih];omega

private def widthPlusOne (c : ℕ) : Comp ℕ :=
  Comp.bind (Comp.emit .wordAdd (c+c)) fun twice=>
  Comp.bind (Comp.emit .wordAdd (twice+twice)) fun four=>
  Comp.bind (Comp.emit .wordAdd (four+c)) fun five=>Comp.emit .wordAdd (five+1)
private theorem widthPlusOne_val (c : ℕ) : (widthPlusOne c).val=5*c+1 := by
  simp [widthPlusOne,Comp.bind_val',Comp.emit_val];omega
private theorem widthPlusOne_cost (c : ℕ) : (widthPlusOne c).cost=4 := by
  simp [widthPlusOne,Comp.bind_cost',Comp.emit_cost]

private noncomputable def gridWithFuel (xs : List (ℝ×ℝ))
    (hp : ∀p∈xs,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈xs,p.2≤p.1*(2:ℝ)^(5*outerFExp D cert))
    (fuel : ℕ) (hf : fuel=(5*outerFExp D cert+1)*xs.length) :=
  buildMergedDoublingGridTraced fuel xs hp (by
    rw [hf]
    let sorted := (mergeSortComp Prod.fst xs).val
    have hperm := mergeSortComp_perm Prod.fst xs
    have hp' : ∀p∈sorted,0<p.1 ∧p.1≤p.2 :=fun p h=>hp p (hperm.mem_iff.mp h)
    have hw' : ∀p∈sorted,p.2≤p.1*(2:ℝ)^(5*outerFExp D cert) :=fun p h=>hw p (hperm.mem_iff.mp h)
    have h := mergedIntervals_uniform_fuel (5*outerFExp D cert) sorted hp' hw'
    rwa [hperm.length_eq] at h)
private theorem gridWithFuel_eq (xs : List (ℝ×ℝ))
    (hp : ∀p∈xs,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈xs,p.2≤p.1*(2:ℝ)^(5*outerFExp D cert))
    (fuel : ℕ) (hf : fuel=(5*outerFExp D cert+1)*xs.length) :
    gridWithFuel D cert xs hp hw fuel hf=buildUniformWidthGrid (5*outerFExp D cert) xs hp hw := by
  subst fuel
  rfl

/-- The empty case needs no parameter setup. For nonempty supports, every
word used as grid fuel is computed and retained by the traced prefix. -/
noncomputable def buildCountedOuterUniformGrid (xs : List (ℝ×ℝ))
    (hp : ∀p∈xs,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈xs,p.2≤p.1*(2:ℝ)^(5*outerFExp D cert)) :=
  if empty : xs=[] then
    buildUniformWidthGrid 0 xs hp (by subst xs;simp)
  else
    Comp.bind (keepValue (buildOuterFExp D cert)) fun exponent=>
    Comp.bind (keepValue (widthPlusOne exponent.val)) fun width=>
    Comp.bind (keepValue (countItems xs 0)) fun size=>
    Comp.bind (keepValue (wordMultiply width.val size.val)) fun fuel=>
      gridWithFuel D cert xs hp hw fuel.val (by
        rw [fuel.property,wordMultiply_val,width.property,widthPlusOne_val,
          size.property,countItems_val,Nat.zero_add,exponent.property,buildOuterFExp_val])

@[simp] theorem buildCountedOuterUniformGrid_val (xs : List (ℝ×ℝ))
    (hp : ∀p∈xs,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈xs,p.2≤p.1*(2:ℝ)^(5*outerFExp D cert)) :
    (buildCountedOuterUniformGrid D cert xs hp hw).val=
      (buildUniformWidthGrid (5*outerFExp D cert) xs hp hw).val := by
  unfold buildCountedOuterUniformGrid
  split_ifs with empty
  · subst xs;rfl
  · simp only [Comp.bind_val',gridWithFuel_eq]

 theorem buildCountedOuterUniformGrid_cost (xs : List (ℝ×ℝ))
    (hp : ∀p∈xs,0<p.1 ∧p.1≤p.2)
    (hw : ∀p∈xs,p.2≤p.1*(2:ℝ)^(5*outerFExp D cert)) :
    (buildCountedOuterUniformGrid D cert xs hp hw).cost≤
      100*(3*Nat.clog 2 (xs.length+2)*xs.length+(15+25*outerFExp D cert)*xs.length) := by
  have hg := buildUniformWidthGrid_cost (5*outerFExp D cert) xs hp hw
  have he := buildOuterFExp_cost D cert
  have hm := wordMultiply_cost (5*outerFExp D cert+1) xs.length
  have hl := Nat.clog_mono_right 2 (show xs.length+1≤xs.length+2 by omega)
  unfold buildCountedOuterUniformGrid
  split_ifs with empty
  · subst xs
    simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using
      (buildUniformWidthGrid_cost 0 [] hp (by simp))
  · have hn : 1≤xs.length := by cases xs <;> simp_all
    simp only [Comp.bind_cost',keepValue_cost,gridWithFuel_eq]
    simp only [keepValue,widthPlusOne_cost,countItems_cost,widthPlusOne_val,
      countItems_val,Nat.zero_add,buildOuterFExp_val]
    have hc := Nat.mul_le_mul_left (outerFExp D cert+1) hn
    have hb := Nat.mul_le_mul_left (Nat.clog 2 (xs.length+2)) hn
    nlinarith only [hg,he,hm,hl,hc,hb,hn]
end SSSP.Outer
