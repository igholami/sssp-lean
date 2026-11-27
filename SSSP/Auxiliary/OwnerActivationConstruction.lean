import SSSP.Auxiliary.OwnerActivationCertificate
import SSSP.Auxiliary.ActivationBuckets
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- Retained numeric registers and marker-ID calendars used by the actual
activation pass. The certificates describe finite preprocessing arrays. -/
structure OwnerActivationCalendarInput (I : OwnerSchedulerIndex D cert hmst) where
  start : Fin I.M → ℝ
  width : Fin I.F → ℝ
  horizon : Fin I.F → ℝ
  cells : Fin I.F → List (Fin I.M)
  width_eq : ∀ f, width f = I.width f
  horizon_eq : ∀ f, horizon f = familyHorizon D cert (I.familyID f).1 (I.familyID f).2
  length_eq : ∀ f, (cells f).length = ownerFamilyCalendarCount D cert hmst I f
  marker_at : ∀ f (i : Fin (cells f).length), OwnerFamilyMarker D cert hmst I f i.val (cells f)[i.val]
  start_at : ∀ f (i : Fin (cells f).length), start ((cells f)[i.val]) = (i.val : ℝ) * I.width f

noncomputable def scanOwnerFamilyActivations {F M : ℕ}
    (start : Fin M → ℝ) (family : Fin F) (width horizon : ℝ) :
    List (Fin M) → List (Fin M × OwnerFamilyActivation F) → Comp (List (Fin M × OwnerFamilyActivation F))
  | [], tail => Comp.pure tail
  | marker :: rest, tail =>
    Comp.bind (Comp.emit .arrayRead (start marker)) fun lo =>
    Comp.bind (Comp.realLe lo horizon) fun due =>
      if due then
        Comp.bind (Comp.realAdd lo width) fun hi =>
        Comp.bind (scanOwnerFamilyActivations start family width horizon rest tail) fun records =>
          Comp.emit .arrayWrite ((marker,{family := family,left := lo,right := hi}) :: records)
      else Comp.pure tail

theorem scanOwnerFamilyActivations_val {F M : ℕ}
    (start : Fin M → ℝ) (family : Fin F) (width horizon : ℝ)
    (cells : List (Fin M)) (tail : List (Fin M × OwnerFamilyActivation F)) :
    (scanOwnerFamilyActivations start family width horizon cells tail).val =
      ((cells.takeWhile (fun m => decide (start m ≤ horizon))).map
        (fun m => (m,{family := family,left := start m,right := start m + width}))) ++ tail := by
  induction cells with
  | nil => rfl
  | cons m rest ih =>
    by_cases hd : start m ≤ horizon <;>
      simp [scanOwnerFamilyActivations,Comp.bind_val',Comp.emit_val,Comp.realLe,Comp.realAdd,hd,ih]

theorem scanOwnerFamilyActivations_cost {F M : ℕ}
    (start : Fin M → ℝ) (family : Fin F) (width horizon : ℝ)
    (cells : List (Fin M)) (tail : List (Fin M × OwnerFamilyActivation F)) :
    (scanOwnerFamilyActivations start family width horizon cells tail).cost ≤
      4 * (cells.takeWhile (fun m => decide (start m ≤ horizon))).length + 2 := by
  induction cells with
  | nil => simp [scanOwnerFamilyActivations,Comp.pure_cost]
  | cons m rest ih =>
    by_cases hd : start m ≤ horizon
    · simp only [scanOwnerFamilyActivations,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,
        Comp.realLe,Comp.realAdd,hd,decide_true,↓reduceIte,List.takeWhile_cons,Bool.true_eq,List.length_cons]
      omega
    · simp [scanOwnerFamilyActivations,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,
        Comp.realLe,hd,Comp.pure_cost]

noncomputable def ownerFamilyActivationRecords (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (f : Fin I.F) : List (Fin I.M × OwnerFamilyActivation I.F) :=
  ((A.cells f).takeWhile (fun m => decide (A.start m ≤ A.horizon f))).map
    fun m => (m,{family := f,left := A.start m,right := A.start m + A.width f})

noncomputable def buildOwnerActivationRecords (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) :
    List (Fin I.F) → Comp (List (Fin I.M × OwnerFamilyActivation I.F))
  | [] => Comp.pure []
  | f :: rest =>
    Comp.bind (buildOwnerActivationRecords I A rest) fun tail =>
    Comp.bind (Comp.emit .arrayRead (A.width f)) fun width =>
    Comp.bind (Comp.emit .arrayRead (A.horizon f)) fun horizon =>
      scanOwnerFamilyActivations A.start f width horizon (A.cells f) tail

theorem buildOwnerActivationRecords_val (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (families : List (Fin I.F)) :
    (buildOwnerActivationRecords D cert hmst I A families).val =
      families.flatMap (ownerFamilyActivationRecords D cert hmst I A) := by
  induction families with
  | nil => rfl
  | cons f rest ih =>
    simp only [buildOwnerActivationRecords,Comp.bind_val',Comp.emit_val,scanOwnerFamilyActivations_val,ih,
      List.flatMap_cons,ownerFamilyActivationRecords]

theorem buildOwnerActivationRecords_cost (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (families : List (Fin I.F)) :
    (buildOwnerActivationRecords D cert hmst I A families).cost ≤
      4 * (families.flatMap (ownerFamilyActivationRecords D cert hmst I A)).length + 4 * families.length := by
  induction families with
  | nil => exact le_refl _
  | cons f rest ih =>
    have hs := scanOwnerFamilyActivations_cost A.start f (A.width f) (A.horizon f) (A.cells f)
      (buildOwnerActivationRecords D cert hmst I A rest).val
    simp only [buildOwnerActivationRecords,Comp.bind_cost',Comp.bind_val',Comp.emit_cost,Comp.emit_val,
      List.flatMap_cons,List.length_append,List.length_cons]
    have he : (ownerFamilyActivationRecords D cert hmst I A f).length =
        ((A.cells f).takeWhile (fun m => decide (A.start m ≤ A.horizon f))).length := by simp only [ownerFamilyActivationRecords,List.length_map]
    omega

noncomputable def buildOwnerActivations (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) : Comp (Fin I.M → List (OwnerFamilyActivation I.F)) :=
  Comp.bind (buildOwnerActivationRecords D cert hmst I A (List.finRange I.F)) fun records =>
    buildActivationBuckets records

theorem buildOwnerActivations_val (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (m : Fin I.M) :
    (buildOwnerActivations D cert hmst I A).val m =
      ((((List.finRange I.F).flatMap (ownerFamilyActivationRecords D cert hmst I A)).filter
        (fun r => decide (r.1 = m))).map Prod.snd) := by
  simp only [buildOwnerActivations,Comp.bind_val',buildOwnerActivationRecords_val,buildActivationBuckets_val]
theorem sorted_takeWhile_le_eq_filter {α : Type} (time : α → ℝ) (horizon : ℝ)
    (xs : List α) (hs : xs.Pairwise (fun a b => time a ≤ time b)) :
    xs.takeWhile (fun a => decide (time a ≤ horizon)) = xs.filter (fun a => decide (time a ≤ horizon)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hp := List.pairwise_cons.mp hs
    by_cases hx : time x ≤ horizon
    · simp only [List.takeWhile_cons,List.filter_cons,hx,decide_true,↓reduceIte]
      rw [ih hp.2]
    · have hr : rest.filter (fun a => decide (time a ≤ horizon)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        exact not_le_of_gt ((lt_of_not_ge hx).trans_le (hp.1 y hy))
      simp [List.takeWhile_cons,List.filter_cons,hx,hr]

theorem OwnerActivationCalendarInput.sorted (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (f : Fin I.F) :
    (A.cells f).Pairwise (fun a b => A.start a ≤ A.start b) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [A.start_at f ⟨i,hi⟩,A.start_at f ⟨j,hj⟩]
  apply mul_le_mul_of_nonneg_right _ (I.width_pos f).le
  exact_mod_cast hij.le

theorem OwnerActivationCalendarInput.nodup (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (f : Fin I.F) : (A.cells f).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij heq
  have ht := congrArg A.start heq
  rw [A.start_at f ⟨i,hi⟩,A.start_at f ⟨j,hj⟩] at ht
  have hreal : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  nlinarith [I.width_pos f]

theorem ownerFamilyActivationRecords_mem (I : OwnerSchedulerIndex D cert hmst)
    (A : OwnerActivationCalendarInput D cert hmst I) (f : Fin I.F) (m : Fin I.M)
    (cell : OwnerFamilyActivation I.F) :
    (m,cell) ∈ ownerFamilyActivationRecords D cert hmst I A f ↔
      m ∈ A.cells f ∧ A.start m ≤ A.horizon f ∧ cell.family = f ∧ cell.left = A.start m ∧
        cell.right = A.start m + A.width f := by
  rw [ownerFamilyActivationRecords,sorted_takeWhile_le_eq_filter A.start (A.horizon f) (A.cells f) (A.sorted D cert hmst I f)]
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨marker,⟨hm,hd⟩,heq⟩
    have hmarker := congrArg Prod.fst heq
    have hcell := congrArg Prod.snd heq
    dsimp only at hmarker hcell
    subst marker
    cases hcell
    exact ⟨hm,hd,rfl,rfl,rfl⟩
  · rintro ⟨hm,hd,hf,hl,hr⟩
    refine ⟨m,⟨hm,hd⟩,?_⟩
    cases cell
    simp_all

end SSSP.Auxiliary
