import SSSP.Primitives.TreeUnmarkedTraversal
import SSSP.Primitives.PackedVertices
import SSSP.Primitives.TreeUnmarkedPartition

/-! Store local preorder indices, inverse rows, and shape codes for one component. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def encodeStoredShapeBits : List Bool → Comp ℕ
  | [] => Comp.emit .wordAdd 1
  | bit::rest =>
    Comp.bind (encodeStoredShapeBits rest) fun previous =>
    Comp.bind (Comp.emit .wordShift (2*previous)) fun shifted =>
    Comp.bind (Comp.emit .arrayRead bit) fun bit =>
      Comp.emit .wordAdd (shifted+if bit then 1 else 0)

@[simp] theorem encodeStoredShapeBits_val (bits : List Bool) :
    (encodeStoredShapeBits bits).val=bitsToNat bits := by
  induction bits with
  | nil => rfl
  | cons bit rest ih => simp [encodeStoredShapeBits,bitsToNat,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem encodeStoredShapeBits_cost (bits : List Bool) :
    (encodeStoredShapeBits bits).cost=1+3*bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    simp only [encodeStoredShapeBits,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih,List.length_cons]
    omega

def storeLocalIndices {n : ℕ} :
    List (Fin n) → ℕ → (Fin n → ℕ) → Comp (Fin n → ℕ)
  | [],_,out => Comp.pure out
  | v::rest,offset,out =>
    let vertex := Comp.emit .arrayRead v
    let next := Comp.emit .wordAdd (offset+1)
    let stored := Comp.emit .arrayWrite (Function.update out vertex.val offset)
    let tail := storeLocalIndices rest next.val stored.val
    {val := tail.val,trace := vertex.trace++next.trace++stored.trace++tail.trace}

theorem storeLocalIndices_val {n : ℕ} (vertices : List (Fin n)) (offset : ℕ)
    (out : Fin n → ℕ) (hn : vertices.Nodup) (v : Fin n) :
    (storeLocalIndices vertices offset out).val v=
      (vertexPosition offset vertices v).getD (out v) := by
  induction vertices generalizing offset out with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨hw,hr⟩ := List.nodup_cons.mp hn
    simp only [storeLocalIndices,Comp.emit_val,ih _ _ hr]
    by_cases he : v=w
    · subst w
      rw [(vertexPosition_eq_none_iff rest (offset+1) v).mpr hw]
      simp [vertexPosition]
    · simp [vertexPosition,he]

@[simp] theorem storeLocalIndices_cost {n : ℕ} (vertices : List (Fin n)) (offset : ℕ)
    (out : Fin n → ℕ) : (storeLocalIndices vertices offset out).cost=3*vertices.length := by
  induction vertices generalizing offset out with
  | nil => rfl
  | cons v rest ih =>
    unfold storeLocalIndices
    simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
    change 1+1+1+(storeLocalIndices rest (offset+1) (Function.update out v offset)).cost=_
    rw [ih]
    omega

theorem storeLocalIndices_bound {n : ℕ} (B : ℕ) (vertices : List (Fin n)) (offset : ℕ)
    (out : Fin n → ℕ) (ho : ∀ v,out v<B) (hc : offset+vertices.length≤B) :
    ∀ v,(storeLocalIndices vertices offset out).val v<B := by
  induction vertices generalizing offset out with
  | nil => exact ho
  | cons w rest ih =>
    simp only [storeLocalIndices,Comp.emit_val]
    apply ih
    · intro v
      by_cases he : v=w
      · subst w;rw [Function.update_self];simp only [List.length_cons] at hc;omega
      · rw [Function.update_of_ne he];exact ho v
    · simp only [List.length_cons] at hc;omega

theorem storeLocalIndices_member {n : ℕ} (vertices : List (Fin n)) (out : Fin n → ℕ)
    (hn : vertices.Nodup) (v : Fin n) (hv : v∈vertices) :
    ∃ hi : (storeLocalIndices vertices 0 out).val v<vertices.length,
      vertices[(storeLocalIndices vertices 0 out).val v]'hi=v := by
  have hp : vertexPosition 0 vertices v≠none := by
    intro h;exact (vertexPosition_eq_none_iff _ _ _).mp h hv
  cases he : vertexPosition 0 vertices v with
  | none => exact False.elim (hp he)
  | some index =>
    have hval : (storeLocalIndices vertices 0 out).val v=index := by
      rw [storeLocalIndices_val _ _ _ hn,he];rfl
    have hb := (vertexPosition_bounds vertices 0 v index he).2
    have hg := vertexPosition_getElem vertices 0 v index he
    simp only [Nat.zero_add] at hb
    simp only [Nat.sub_zero,List.getElem?_eq_getElem hb,Option.some.injEq] at hg
    exact ⟨by omega,by simpa only [hval] using hg⟩

theorem storeLocalIndices_outside {n : ℕ} (vertices : List (Fin n)) (offset : ℕ)
    (out : Fin n → ℕ) (hn : vertices.Nodup) (v : Fin n) (hv : v∉vertices) :
    (storeLocalIndices vertices offset out).val v=out v := by
  rw [storeLocalIndices_val _ _ _ hn,(vertexPosition_eq_none_iff _ _ _).mpr hv]
  rfl

structure StoredLocalComponent {k : ℕ} (F : RootedForest k) (B : ℕ)
    (root : Fin (k+1)) (before : Fin (k+1) → ℕ) where
  inverse : Array (Fin (k+1))
  inverse_eq : inverse.toList=unmarkedPreorder F B root
  code : Fin (2^(2*B))
  code_eq : code.val=bitsToNat (unmarkedShapeBits F B root)
  indices : Fin (k+1) → ℕ
  indices_bound : ∀ v,indices v<B
  indices_member : ∀ v∈unmarkedPreorder F B root,
    ∃ hi : indices v<(unmarkedPreorder F B root).length,
      (unmarkedPreorder F B root)[indices v]'hi=v
  indices_outside : ∀ v,v∉unmarkedPreorder F B root → indices v=before v

noncomputable def buildStoredLocalComponent {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B) (root : Fin (k+1)) (hr : isMarked F B root=false)
    (before : Fin (k+1) → ℕ) (hb : ∀ v,before v<B) :
    Comp (StoredLocalComponent F B root before) := by
  let preorder := storedUnmarkedPreorder F B input (k+1) root []
  let bits := storedUnmarkedShapeBits F B input (k+1) root []
  let inverse := copyWordListToArray preorder.val #[]
  let code := encodeStoredShapeBits bits.val
  let indices := storeLocalIndices preorder.val 0 before
  have hp : preorder.val=unmarkedPreorder F B root := by
    simpa only [List.append_nil] using storedUnmarkedPreorder_val F B input (k+1) root [] (by omega)
  have hbits : bits.val=unmarkedShapeBits F B root := by
    simpa only [List.append_nil] using storedUnmarkedShapeBits_val F B input (k+1) root [] (by omega)
  have hn : preorder.val.Nodup := hp.symm ▸ unmarkedPreorder_nodup F B root hr
  have hsmall := unmarkedPreorder_length_lt F B root hr
  have hcode : code.val<2^(2*B) := by
    have he : code.val=bitsToNat bits.val := encodeStoredShapeBits_val bits.val
    rw [he]
    have hh := bitsToNat_lt bits.val
    have hl : bits.val.length+1≤2*B := by
      rw [hbits,unmarkedShapeBits_length]
      omega
    exact lt_of_lt_of_le hh (Nat.pow_le_pow_right (by norm_num) hl)
  exact {
    val := {
      inverse := inverse.val
      inverse_eq := by rw [copyWordListToArray_val,hp];rfl
      code := ⟨code.val,hcode⟩
      code_eq := by
        change code.val=bitsToNat (unmarkedShapeBits F B root)
        exact (encodeStoredShapeBits_val bits.val).trans (congrArg bitsToNat hbits)
      indices := indices.val
      indices_bound := storeLocalIndices_bound B preorder.val 0 before hb (by rw [hp];omega)
      indices_member := by
        intro v hv
        obtain ⟨hi,hv'⟩ := storeLocalIndices_member preorder.val before hn v (hp.symm ▸ hv)
        change indices.val v<preorder.val.length at hi
        change preorder.val[indices.val v]'hi=v at hv'
        have hlen := congrArg List.length hp
        have hi' : indices.val v<(unmarkedPreorder F B root).length := by omega
        refine ⟨hi',?_⟩
        have hget := congrArg (fun xs : List (Fin (k+1)) => xs[indices.val v]?) hp
        rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi'] at hget
        exact Option.some.inj (hget.symm.trans (congrArg some hv'))
      indices_outside := by
        intro v hv
        exact storeLocalIndices_outside preorder.val 0 before hn v (hp.symm ▸ hv) }
    trace := preorder.trace++bits.trace++inverse.trace++code.trace++indices.trace }

theorem buildStoredLocalComponent_cost {k : ℕ} (F : RootedForest k) (B : ℕ)
    (input : StoredUnmarkedInput F B) (root : Fin (k+1)) (hr : isMarked F B root=false)
    (before : Fin (k+1) → ℕ) (hb : ∀ v,before v<B) :
    (buildStoredLocalComponent F B input root hr before hb).cost≤
      32*(unmarkedPreorder F B root).length+1 := by
  let preorder := storedUnmarkedPreorder F B input (k+1) root []
  let bits := storedUnmarkedShapeBits F B input (k+1) root []
  have hp := storedUnmarkedPreorder_cost F B input (k+1) root [] (by omega)
  have hs := storedUnmarkedShapeBits_cost F B input (k+1) root [] (by omega)
  have he : preorder.val=unmarkedPreorder F B root := by
    simpa only [List.append_nil] using storedUnmarkedPreorder_val F B input (k+1) root [] (by omega)
  have hbits : bits.val=unmarkedShapeBits F B root := by
    simpa only [List.append_nil] using storedUnmarkedShapeBits_val F B input (k+1) root [] (by omega)
  unfold buildStoredLocalComponent
  simp only [Comp.cost,List.length_append]
  change preorder.cost+bits.cost+(copyWordListToArray preorder.val #[]).cost+
    (encodeStoredShapeBits bits.val).cost+(storeLocalIndices preorder.val 0 before).cost≤_
  rw [copyWordListToArray_cost,encodeStoredShapeBits_cost,storeLocalIndices_cost,
    he,hbits,unmarkedShapeBits_length]
  change preorder.cost+7≤10*(unmarkedPreorder F B root).length at hp
  change bits.cost+7≤11*(unmarkedPreorder F B root).length at hs
  omega

end SSSP.Primitives
