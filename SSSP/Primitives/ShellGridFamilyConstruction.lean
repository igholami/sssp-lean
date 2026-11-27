import SSSP.Primitives.ShellGridConstruction
import SSSP.Primitives.DependentTable

/-! Construct per-key grids from retained anchor and member-count arrays. Empty
keys receive a fixed-size grid, keeping all raw word keys directly addressable. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

structure StoredShellGridRow (logBase : ℕ) (anchor : ℝ) (members : ℕ) where
  grid : Array ℝ
  size_eq : grid.size=2*members+5
  exact : ∀ i (hi : i<grid.size),grid[i]'hi=anchor*((2 : ℝ)^logBase)^i

noncomputable def buildStoredShellGridRow {n : ℕ} (logBase : ℕ)
    (anchors : Fin n → ℝ) (members : Fin n → ℕ) (key : Fin n) :
    Comp (StoredShellGridRow logBase (anchors key) (members key)) := by
  let anchor := Comp.emit .arrayRead (anchors key)
  let size := Comp.emit .arrayRead (members key)
  let twice := Comp.emit .wordShift (2*size.val)
  let count := Comp.emit .wordAdd (twice.val+4)
  let run := buildStoredShellGrid logBase anchor.val count.val
  have hs : run.val.val.size=2*members key+5 := by
    have hh:=run.val.property.1
    change run.val.val.size=(2*members key+4)+1 at hh
    omega
  exact {
    val := {
      grid := run.val.val
      size_eq := hs
      exact := run.val.property.2 }
    trace := anchor.trace++size.trace++twice.trace++count.trace++run.trace }

@[simp] theorem buildStoredShellGridRow_cost {n : ℕ} (logBase : ℕ)
    (anchors : Fin n → ℝ) (members : Fin n → ℕ) (key : Fin n) :
    (buildStoredShellGridRow logBase anchors members key).cost=
      7+(5*logBase+4)*(2*members key+4) := by
  unfold buildStoredShellGridRow
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  change 1+1+1+1+(buildStoredShellGrid logBase (anchors key) (2*members key+4)).cost=_
  rw [buildStoredShellGrid_cost]
  omega

noncomputable def buildStoredShellGridFamily {n : ℕ} (logBase : ℕ)
    (anchors : Fin n → ℝ) (members : Fin n → ℕ) :
    Comp (∀ key : Fin n,StoredShellGridRow logBase (anchors key) (members key)) :=
  buildDependentTable (buildStoredShellGridRow logBase anchors members)

private theorem grid_sum_map_finite {α : Type} [DecidableEq α] (items : List α)
    (hn : items.Nodup) (weight : α → ℕ) :
    (items.map weight).sum=∑ x∈items.toFinset,weight x := by
  induction items with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨hx,hr⟩:=List.nodup_cons.mp hn
    have hx' : x∉rest.toFinset := by simpa using hx
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert hx',ih hr]

theorem buildStoredShellGridFamily_cost {n : ℕ} (logBase : ℕ)
    (anchors : Fin n → ℝ) (members : Fin n → ℕ) (hmembers : (∑ key,members key)≤n) :
    (buildStoredShellGridFamily logBase anchors members).cost≤(30*logBase+33)*n := by
  have hs : ∀ keys : List (Fin n),
      (keys.map (fun key => 7+(5*logBase+4)*(2*members key+4))).sum=
      7*keys.length+(5*logBase+4)*(2*(keys.map members).sum+4*keys.length) := by
    intro keys
    induction keys with
    | nil => simp
    | cons key rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      ring
  have hc : ((List.finRange n).map members).sum≤n := by
    rw [grid_sum_map_finite _ (List.nodup_finRange n)]
    have hall : (List.finRange n).toFinset=Finset.univ := by ext key;simp
    rw [hall]
    exact hmembers
  unfold buildStoredShellGridFamily
  rw [buildDependentTable_cost]
  simp_rw [buildStoredShellGridRow_cost]
  rw [hs,List.length_finRange]
  have hscaled := Nat.mul_le_mul_left (5*logBase+4)
    (show 2*((List.finRange n).map members).sum+4*n≤6*n by omega)
  nlinarith only [hscaled]

end SSSP.Primitives
