import SSSP.Primitives.BucketConstruction

namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives

/-- Store each family-activation record at its precomputed starting marker. -/
def buildActivationBuckets {M : ℕ} {β : Type} (records : List (Fin M × β)) :
    Comp (Fin M → List β) := buildBuckets Prod.fst Prod.snd records

theorem buildActivationBuckets_val {M : ℕ} {β : Type} (records : List (Fin M × β))
    (marker : Fin M) :
    (buildActivationBuckets records).val marker =
      (records.filter (fun r => decide (r.1 = marker))).map Prod.snd :=
  buildBuckets_val _ _ _ _

theorem buildActivationBuckets_cost {M : ℕ} {β : Type} (records : List (Fin M × β)) :
    (buildActivationBuckets records).cost = M + 4 * records.length :=
  buildBuckets_cost _ _ _

theorem buildActivationBuckets_total {M : ℕ} {β : Type} (records : List (Fin M × β)) :
    (∑ marker : Fin M, ((buildActivationBuckets records).val marker).length) = records.length := by
  simp_rw [buildActivationBuckets_val]
  exact bucket_sum_length _ _ _

end SSSP.Auxiliary

namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives

/-- Walk one family's width calendar until its horizon or the calendar end,
creating exactly one activation record at each visited starting marker. -/
noncomputable def buildFamilyActivationRecords {M : ℕ} {β : Type}
    (time : Fin M → ℝ) (family : β) (horizon : ℝ) :
    List (Fin M) → Comp (List (Fin M × β))
  | [] => Comp.pure []
  | marker :: rest =>
    Comp.bind (Comp.emit .arrayRead (time marker)) fun start =>
    Comp.bind (Comp.realLe start horizon) fun due =>
      if due then
        Comp.bind (buildFamilyActivationRecords time family horizon rest) fun records =>
          Comp.emit .arrayWrite ((marker, family) :: records)
      else Comp.pure []

theorem buildFamilyActivationRecords_val {M : ℕ} {β : Type}
    (time : Fin M → ℝ) (family : β) (horizon : ℝ) (cells : List (Fin M)) :
    (buildFamilyActivationRecords time family horizon cells).val =
      (cells.takeWhile (fun marker => decide (time marker ≤ horizon))).map (fun marker => (marker, family)) := by
  induction cells with
  | nil => rfl
  | cons marker rest ih =>
    by_cases hdue : time marker ≤ horizon <;>
      simp [buildFamilyActivationRecords, Comp.bind_val', Comp.emit_val, Comp.realLe,
        hdue, ih]

theorem buildFamilyActivationRecords_cost {M : ℕ} {β : Type}
    (time : Fin M → ℝ) (family : β) (horizon : ℝ) (cells : List (Fin M)) :
    (buildFamilyActivationRecords time family horizon cells).cost ≤
      3 * (cells.takeWhile (fun marker => decide (time marker ≤ horizon))).length + 2 := by
  induction cells with
  | nil => simp [buildFamilyActivationRecords, Comp.pure_cost]
  | cons marker rest ih =>
    by_cases hdue : time marker ≤ horizon
    · simp only [buildFamilyActivationRecords, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
        Comp.realLe, hdue, decide_true, ↓reduceIte, Comp.bind_val', List.takeWhile_cons, Bool.true_eq,
        List.length_cons]
      omega
    · simp [buildFamilyActivationRecords, Comp.bind_cost', Comp.emit_cost, Comp.emit_val,
        Comp.realLe, hdue, Comp.pure_cost]

end SSSP.Auxiliary
