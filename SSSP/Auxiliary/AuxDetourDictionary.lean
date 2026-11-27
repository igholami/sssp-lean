import SSSP.Routing.PivotGraph
import SSSP.Model.CostModel
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Routing

noncomputable def growAuxDetourDictionary (exponent : ℕ) : List ℝ → Array ℝ → Comp (Array ℝ)
  | [], out => Comp.pure out
  | value :: rest, out =>
    Comp.bind (Comp.emit .arrayRead value) fun value =>
    Comp.bind (Comp.doubleReal exponent value) fun detour =>
    Comp.bind (Comp.emit .arrayWrite (out.push detour)) fun out' => growAuxDetourDictionary exponent rest out'

theorem growAuxDetourDictionary_val (exponent : ℕ) (names : List ℝ) (out : Array ℝ) :
    (growAuxDetourDictionary exponent names out).val.toList =
      out.toList ++ names.map (fun name => (2 : ℝ)^exponent * name) := by
  induction names generalizing out with
  | nil => simp only [growAuxDetourDictionary,Comp.pure_val,List.map_nil,List.append_nil]
  | cons value rest ih =>
    simp only [growAuxDetourDictionary,Comp.bind_val',Comp.emit_val,Comp.doubleReal_val,ih,
      Array.toList_push,List.map_cons,List.append_assoc,List.singleton_append]

theorem growAuxDetourDictionary_cost (exponent : ℕ) (names : List ℝ) (out : Array ℝ) :
    (growAuxDetourDictionary exponent names out).cost = (5*exponent+4) * names.length := by
  induction names generalizing out with
  | nil => rfl
  | cons value rest ih =>
    simp only [growAuxDetourDictionary,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,Comp.doubleReal_cost,ih,List.length_cons,Nat.mul_succ]
    omega

structure AuxDetourDictionary {H : PivotGraph} (cert : RouteCertificate H) where
  entries : Array ℝ
  correct : entries.toList = cert.dict.map (fun name => cert.P * name)

namespace AuxDetourDictionary
variable {H : PivotGraph} {cert : RouteCertificate H} (data : AuxDetourDictionary cert)

theorem size_eq : data.entries.size = cert.dict.length := by
  have h := congrArg List.length data.correct
  simpa only [Array.length_toList,List.length_map] using h

noncomputable def lookup (i : Fin cert.dict.length) : ℝ :=
  data.entries[i.val]'(by rw [data.size_eq]; exact i.isLt)

theorem lookup_eq (i : Fin cert.dict.length) : data.lookup i = cert.P * cert.dict[i.val] := by
  have h := congrArg (fun xs : List ℝ => xs[i.val]?) data.correct
  have hi : i.val < data.entries.size := by rw [data.size_eq]; exact i.isLt
  rw [Array.getElem?_toList,Array.getElem?_eq_getElem hi,List.getElem?_map,List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

noncomputable def read (i : Fin cert.dict.length) : Comp ℝ := Comp.emit .arrayRead (data.lookup i)
@[simp] theorem read_val (i : Fin cert.dict.length) : (data.read i).val = cert.P * cert.dict[i.val] := data.lookup_eq i
@[simp] theorem read_cost (i : Fin cert.dict.length) : (data.read i).cost = 1 := rfl
end AuxDetourDictionary

/-- Precompute `P λ` once per retained route-dictionary name by actual
successive doublings; physical edge scans subsequently use a single read. -/
noncomputable def buildAuxDetourDictionary {H : PivotGraph} (cert : RouteCertificate H)
    (exponent : ℕ) (hP : cert.P = (2 : ℝ)^exponent) : Comp (AuxDetourDictionary cert) := by
  let init := Comp.emit .arrayWrite (#[] : Array ℝ)
  let run := growAuxDetourDictionary exponent cert.dict init.val
  have hr : run.val.toList = cert.dict.map (fun name => cert.P * name) := by
    simpa only [run,init,Comp.emit_val,growAuxDetourDictionary_val,Array.toList_empty,List.nil_append,← hP]
  exact {val := ⟨run.val,hr⟩,trace := init.trace ++ run.trace}

theorem buildAuxDetourDictionary_cost {H : PivotGraph} (cert : RouteCertificate H)
    (exponent : ℕ) (hP : cert.P = (2 : ℝ)^exponent) :
    (buildAuxDetourDictionary cert exponent hP).cost = 1 + (5*exponent+4) * cert.dict.length := by
  unfold buildAuxDetourDictionary Comp.cost
  rw [List.length_append]
  change 1 + (growAuxDetourDictionary exponent cert.dict #[]).cost = _
  rw [growAuxDetourDictionary_cost]
end SSSP.Auxiliary
