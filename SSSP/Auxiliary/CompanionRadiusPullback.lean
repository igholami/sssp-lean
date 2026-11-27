import SSSP.Local.CompanionOwnerRadii
import SSSP.Auxiliary.OctaveSpans

set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical

noncomputable def pullbackRadiusStep {n k : ℕ}
    (readOriginal : Fin k → Comp (Option (Fin n)))
    (upper lower : Fin n → ℝ) (x : Fin k)
    (out : (Fin k → ℝ) × (Fin k → ℝ)) : Comp ((Fin k → ℝ) × (Fin k → ℝ)) :=
  Comp.bind (readOriginal x) fun original =>
    Comp.bind (Comp.emit .branch original) fun original =>
      match original with
      | none => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
          Comp.emitN .arrayWrite 2
            (Function.update out.1 x zero,Function.update out.2 x zero)
      | some v => Comp.bind (Comp.emitN .arrayRead 2 (upper v,lower v)) fun values =>
          Comp.emitN .arrayWrite 2
            (Function.update out.1 x values.1,Function.update out.2 x values.2)

theorem pullbackRadiusStep_val {n k : ℕ}
    (readOriginal : Fin k → Comp (Option (Fin n)))
    (upper lower : Fin n → ℝ) (x : Fin k) (out : (Fin k → ℝ) × (Fin k → ℝ)) :
    (pullbackRadiusStep readOriginal upper lower x out).val =
      (Function.update out.1 x (match (readOriginal x).val with | none => 0 | some v => upper v),
       Function.update out.2 x (match (readOriginal x).val with | none => 0 | some v => lower v)) := by
  cases hp : (readOriginal x).val <;>
    simp [pullbackRadiusStep,Comp.bind_val',Comp.emit_val,Comp.emitN_val,hp]

theorem pullbackRadiusStep_cost {n k : ℕ}
    (readOriginal : Fin k → Comp (Option (Fin n)))
    (upper lower : Fin n → ℝ) (x : Fin k) (out : (Fin k → ℝ) × (Fin k → ℝ)) :
    (pullbackRadiusStep readOriginal upper lower x out).cost ≤ (readOriginal x).cost+5 := by
  cases hp : (readOriginal x).val <;>
    simp [pullbackRadiusStep,Comp.bind_cost',Comp.emit_cost,Comp.emitN_cost,
      Comp.emit_val,Comp.emitN_val,hp]

noncomputable def pullbackRadiusLoop {n k : ℕ}
    (readOriginal : Fin k → Comp (Option (Fin n))) (upper lower : Fin n → ℝ) :
    List (Fin k) → Comp ((Fin k → ℝ) × (Fin k → ℝ))
  | [] => Comp.bind (Comp.emit .realZero (0 : ℝ)) fun zero =>
      Comp.emitN .arrayWrite (2*k) ((fun _ => zero),(fun _ => zero))
  | x :: xs => Comp.bind (pullbackRadiusLoop readOriginal upper lower xs) fun out =>
      pullbackRadiusStep readOriginal upper lower x out

theorem pullbackRadiusLoop_cost {n k : ℕ}
    (readOriginal : Fin k → Comp (Option (Fin n))) (upper lower : Fin n → ℝ)
    (xs : List (Fin k)) (W : ℕ) (hw : ∀ x, (readOriginal x).cost ≤ W) :
    (pullbackRadiusLoop readOriginal upper lower xs).cost ≤ 1+2*k+(W+5)*xs.length := by
  induction xs with
  | nil => simp [pullbackRadiusLoop]
  | cons x xs ih =>
    have h := pullbackRadiusStep_cost readOriginal upper lower x
      (pullbackRadiusLoop readOriginal upper lower xs).val
    have hh := hw x
    simp only [pullbackRadiusLoop,Comp.bind_cost',List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem pullbackRadiusLoop_val {n k : ℕ}
    (readOriginal : Fin k → Comp (Option (Fin n))) (upper lower : Fin n → ℝ)
    (xs : List (Fin k)) (x : Fin k) (hx : x ∈ xs) :
    (pullbackRadiusLoop readOriginal upper lower xs).val.1 x =
        (match (readOriginal x).val with | none => 0 | some v => upper v) ∧
      (pullbackRadiusLoop readOriginal upper lower xs).val.2 x =
        (match (readOriginal x).val with | none => 0 | some v => lower v) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [pullbackRadiusLoop,Comp.bind_val',pullbackRadiusStep_val]
    by_cases he : x = y
    · subst x; simp only [Function.update_self]; trivial
    · simp only [Function.update_of_ne he]
      exact ih (List.mem_of_ne_of_mem he hx)

structure AuxiliaryCompanionRadii {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
    (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (shift : ℕ) where
  rawR : Fin (auxGraph D cert).n → ℝ
  rawr : Fin (auxGraph D cert).n → ℝ
  upper_scaled : ∀ x, (2:ℝ)^shift * rawR x = auxR D cert x
  lower_scaled : ∀ x, (2:ℝ)^shift * rawr x = auxr D cert x

/-- Auxiliary root radii equal the owner radii on their original vertices.
Only the actual vertex identifier cache and the companion owner arrays are
read; routing-certificate weights need no unscaling or provenance search. -/
noncomputable def buildAuxiliaryCompanionRadii (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b)
    (cert : RouteCertificate (projectedPivotGraph data.decomp))
    (companion : OwnerCompanionRadii G shift data)
    (readOriginal : Fin (auxGraph data.decomp cert).n → Comp (Option (Fin G.n)))
    (hnone : ∀ x, (readOriginal x).val = none → x = auxRoot data.decomp cert)
    (hsome : ∀ x v, (readOriginal x).val = some v → auxProj data.decomp v = x) :
    Comp (AuxiliaryCompanionRadii data.decomp cert shift) := by
  let run := pullbackRadiusLoop readOriginal companion.rawR companion.rawr
    (List.finRange (auxGraph data.decomp cert).n)
  have hv := fun x => pullbackRadiusLoop_val readOriginal companion.rawR companion.rawr
    _ x (List.mem_finRange x)
  have hR : ∀ x, (2:ℝ)^shift * run.val.1 x = auxR data.decomp cert x := by
    intro x
    rw [(hv x).1]
    cases hp : (readOriginal x).val with
    | none => simp only [mul_zero,hnone x hp,auxR_root]
    | some v =>
      rw [companion.upper_scaled,← hsome x v hp,auxR_auxProj]
  have hr : ∀ x, (2:ℝ)^shift * run.val.2 x = auxr data.decomp cert x := by
    intro x
    rw [(hv x).2]
    cases hp : (readOriginal x).val with
    | none => simp only [mul_zero,hnone x hp,auxr_root]
    | some v =>
      rw [companion.lower_scaled,← hsome x v hp,auxr_auxProj]
  exact {val := ⟨run.val.1,run.val.2,hR,hr⟩,trace := run.trace}

theorem buildAuxiliaryCompanionRadii_cost (G : PosGraph) (shift : ℕ)
    {T : SpanningTree (scaledPosGraph G shift).toMultigraph} {b : ℕ}
    (data : OwnerConstructionData (scaledPosGraph G shift) T b)
    (cert : RouteCertificate (projectedPivotGraph data.decomp))
    (companion : OwnerCompanionRadii G shift data)
    (readOriginal : Fin (auxGraph data.decomp cert).n → Comp (Option (Fin G.n)))
    (hnone : ∀ x, (readOriginal x).val = none → x = auxRoot data.decomp cert)
    (hsome : ∀ x v, (readOriginal x).val = some v → auxProj data.decomp v = x)
    (W : ℕ) (hw : ∀ x, (readOriginal x).cost ≤ W) :
    (buildAuxiliaryCompanionRadii G shift data cert companion readOriginal hnone hsome).cost ≤
      (W+7)*(auxGraph data.decomp cert).n+1 := by
  have h := pullbackRadiusLoop_cost readOriginal companion.rawR companion.rawr
    (List.finRange (auxGraph data.decomp cert).n) W hw
  simp only [List.length_finRange] at h
  change (pullbackRadiusLoop readOriginal companion.rawR companion.rawr
    (List.finRange (auxGraph data.decomp cert).n)).cost ≤ _
  nlinarith

end SSSP.Auxiliary
