import SSSP.Primitives.SearchSelect

/-! A shared depth-first component flood. Labels are written once; all calls
share the same label array. Fuel bounds recursion depth, not per-root work. -/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

abbrev FloodLabels (n : ℕ) := Fin n → Option (Fin n)

def FloodExtends {n : ℕ} (before after : FloodLabels n) : Prop :=
  ∀v c,before v=some c → after v=some c

def FloodClosed (H : Digraph) (labels : FloodLabels H.k) : Prop :=
  ∀u c,labels u=some c → ∀v∈H.adj u,labels v=some c

def FloodNewClosed (H : Digraph) (before after : FloodLabels H.k) : Prop :=
  ∀u c,before u=none → after u=some c → ∀v∈H.adj u,after v=some c

structure FloodRelation (H : Digraph) where
  related : Fin H.k → Fin H.k → Prop
  refl : ∀u,related u u
  symm : ∀{u v},related u v → related v u
  trans : ∀{u v w},related u v → related v w → related u w
  arc : ∀u v,v∈H.adj u → related u v
  closed : ∀labels,FloodClosed H labels → ∀u v c,labels u=some c → related u v → labels v=some c

def FloodSound {H : Digraph} (R : FloodRelation H) (labels : FloodLabels H.k) : Prop :=
  ∀u c,labels u=some c → R.related u c

def FloodCompatible {H : Digraph} (R : FloodRelation H) (root : Fin H.k) (labels : FloodLabels H.k) : Prop :=
  ∀u c,labels u=some c → R.related root u → c=root

def floodWeightSum {n : ℕ} (weight : Fin n → ℕ) (labels : FloodLabels n) : ℕ :=
  ∑v : Fin n,if labels v=none then weight v else 0

def floodMissing {n : ℕ} (labels : FloodLabels n) : ℕ := floodWeightSum (fun _=>1) labels

def floodPotential (H : Digraph) (labels : FloodLabels H.k) : ℕ :=
  floodWeightSum (fun v=>5+3*(H.adj v).length) labels

def scanFloodChildren {n : ℕ} (visit : Fin n → FloodLabels n → Comp (FloodLabels n)) :
    List (Fin n) → FloodLabels n → Comp (FloodLabels n)
  | [],labels=>Comp.pure labels
  | v::rest,labels=>Comp.bind (Comp.emit .arrayRead v) fun vertex=>
      Comp.bind (visit vertex labels) (scanFloodChildren visit rest)

def componentFlood (H : Digraph) (root : Fin H.k) : ℕ → Fin H.k → FloodLabels H.k → Comp (FloodLabels H.k)
  | 0,_,labels=>Comp.pure labels
  | fuel+1,v,labels=>
    Comp.bind (Comp.emit .arrayRead (labels v)) fun old=>
    Comp.bind (Comp.emit .branch old) fun old=>match old with
    | some _=>Comp.pure labels
    | none=>
      Comp.bind (Comp.emit .arrayWrite (Function.update labels v (some root))) fun marked=>
      let remaining:=Comp.emit .wordSub fuel
      let neighbors:=Comp.emit .arrayRead (H.adj v)
      let run:=scanFloodChildren (fun vertex table=>componentFlood H root remaining.val vertex table) neighbors.val marked
      ⟨run.val,remaining.trace++neighbors.trace++run.trace⟩
termination_by fuel _ _ => fuel
decreasing_by simp [Comp.emit]

 theorem FloodExtends.refl {n : ℕ} (labels : FloodLabels n) : FloodExtends labels labels := fun _ _ h=>h

 theorem FloodExtends.trans {n : ℕ} {a b c : FloodLabels n} (hab : FloodExtends a b) (hbc : FloodExtends b c) :
    FloodExtends a c := fun v r h=>hbc v r (hab v r h)

 theorem floodWeightSum_mono {n : ℕ} (weight : Fin n → ℕ) {a b : FloodLabels n} (hab : FloodExtends a b) :
    floodWeightSum weight b≤floodWeightSum weight a := by
  apply Finset.sum_le_sum
  intro v hv
  cases ha : a v with
  | none=>simp only [ha,ite_true];split_ifs <;> omega
  | some c=>simp only [ha,hab v c ha,Option.some_ne_none,ite_false];exact le_rfl

 theorem floodWeightSum_mark {n : ℕ} (weight : Fin n → ℕ) (labels : FloodLabels n)
    (v root : Fin n) (hv : labels v=none) :
    floodWeightSum weight (Function.update labels v (some root))+weight v=floodWeightSum weight labels := by
  classical
  let old := fun u=>if labels u=none then weight u else 0
  let new := fun u=>if Function.update labels v (some root) u=none then weight u else 0
  have hrest : (∑u∈Finset.univ.erase v,new u)=(∑u∈Finset.univ.erase v,old u) := by
    apply Finset.sum_congr rfl
    intro u hu
    have hne : u≠v := (Finset.mem_erase.mp hu).1
    simp only [new,old,Function.update_of_ne hne]
  have hnew : (∑u : Fin n,new u)=(∑u∈Finset.univ.erase v,new u)+new v :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ v)).symm
  have hold : (∑u : Fin n,old u)=(∑u∈Finset.univ.erase v,old u)+old v :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ v)).symm
  change (∑u : Fin n,new u)+weight v=∑u : Fin n,old u
  rw [hnew,hold,hrest]
  simp [new,old,hv]

 theorem floodMissing_mark {n : ℕ} (labels : FloodLabels n) (v root : Fin n) (hv : labels v=none) :
    floodMissing (Function.update labels v (some root))+1=floodMissing labels :=
  floodWeightSum_mark (fun _=>1) labels v root hv

 theorem floodMissing_zero {n : ℕ} (labels : FloodLabels n) (h : floodMissing labels=0) (v : Fin n) :
    ∃c,labels v=some c := by
  cases hv : labels v with
  | some c=>exact ⟨c,rfl⟩
  | none=>
    have hle : (if labels v=none then 1 else 0)≤floodMissing labels := by
      change _≤∑u : Fin n,if labels u=none then 1 else 0
      exact Finset.single_le_sum (f:=fun u : Fin n=>if labels u=none then (1:ℕ) else 0)
        (fun u _=>Nat.zero_le _) (Finset.mem_univ v)
    simp only [hv,ite_true,h] at hle
    omega

 theorem flood_mark_extends {n : ℕ} (labels : FloodLabels n) (v root : Fin n) (hv : labels v=none) :
    FloodExtends labels (Function.update labels v (some root)) := by
  intro u c hu
  have hne : u≠v := by intro he;subst u;rw [hv] at hu;cases hu
  exact (Function.update_of_ne hne _ _).trans hu

 theorem FloodNewClosed.trans {H : Digraph} {a b c : FloodLabels H.k}
    (hab : FloodNewClosed H a b) (hbc : FloodNewClosed H b c) (hExt : FloodExtends b c) : FloodNewClosed H a c := by
  intro u r hau hcu v hv
  cases hbu : b u with
  | none=>exact hbc u r hbu hcu v hv
  | some s=>
    have he : s=r := Option.some.inj ((hExt u s hbu).symm.trans hcu)
    subst s
    exact hExt v r (hab u r hau hbu v hv)

 theorem FloodClosed.extend {H : Digraph} {a b : FloodLabels H.k}
    (ha : FloodClosed H a) (hab : FloodNewClosed H a b) (hExt : FloodExtends a b) : FloodClosed H b := by
  intro u r hbu v hv
  cases hau : a u with
  | none=>exact hab u r hau hbu v hv
  | some s=>
    have he : s=r := Option.some.inj ((hExt u s hau).symm.trans hbu)
    subst s
    exact hExt v r (ha u r hau v hv)
end SSSP.Primitives
