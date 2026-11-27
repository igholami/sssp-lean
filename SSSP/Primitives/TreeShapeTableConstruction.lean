import SSSP.Primitives.TreeShapeParsingConstruction

/-! Materialize the universal micro-tree query table from decoded ancestor rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model
open scoped Classical

def readStoredShapeCell (B : ℕ) (hB : 0<B) (rows : Array (Array ℕ))
    (idx rel : Fin B) : Comp (Fin B) :=
  let count := Comp.emit .arrayRead rows.size
  let inside := Comp.emit .wordCmp (decide (idx.val<count.val))
  let result := if hidx : idx.val<count.val then
    let row := Comp.emit .arrayRead rows[idx.val]
    let width := Comp.emit .arrayRead row.val.size
    let valid := Comp.emit .wordCmp (decide (rel.val<width.val))
    let answer := if hrel : rel.val<width.val then
      let value := Comp.emit .arrayRead row.val[rel.val]
      let bounded := Comp.emit .wordCmp (decide (value.val<B))
      let output := Comp.emit .wordAdd (if hv : value.val<B then (⟨value.val,hv⟩ : Fin B) else ⟨0,hB⟩)
      {val := output.val,trace := value.trace++bounded.trace++output.trace}
      else Comp.emit .wordAdd (⟨0,hB⟩ : Fin B)
    {val := answer.val,trace := row.trace++width.trace++valid.trace++answer.trace}
    else Comp.emit .wordAdd (⟨0,hB⟩ : Fin B)
  {val := result.val,trace := count.trace++inside.trace++result.trace}

theorem readStoredShapeCell_correct (B : ℕ) (hB : 0<B) (rows : Array (Array ℕ))
    (code : Fin (2^(2*B)))
    (hrows : rows.toList.map Array.toList=(parseShapeAux (natToBits code.val) [] 0 []).2.2)
    (idx rel : Fin B) :
    (readStoredShapeCell B hB rows idx rel).val=shapeTableLookup B hB code idx rel := by
  unfold shapeTableLookup
  rw [← hrows]
  simp only [List.length_map,Array.length_toList,List.getElem_map,Array.getElem_toList]
  simp only [readStoredShapeCell,Comp.emit_val]
  split_ifs <;> rfl

theorem readStoredShapeCell_cost (B : ℕ) (hB : 0<B) (rows : Array (Array ℕ))
    (idx rel : Fin B) : (readStoredShapeCell B hB rows idx rel).cost≤8 := by
  unfold readStoredShapeCell
  simp only [Comp.cost,List.length_append,Comp.emit,List.length_cons,List.length_nil]
  split_ifs <;> simp_all only [Comp.emit,List.length_cons,List.length_nil,List.length_append] <;> omega

def fillStoredShapeCells (B : ℕ) (hB : 0<B) (rows : Array (Array ℕ)) :
    List (Fin B × Fin B) → ((Fin B × Fin B) → Fin B) → Comp ((Fin B × Fin B) → Fin B)
  | [],table => Comp.pure table
  | cell::rest,table =>
    Comp.bind (readStoredShapeCell B hB rows cell.1 cell.2) fun answer =>
    Comp.bind (Comp.emit .arrayWrite (Function.update table cell answer)) fun updated =>
      fillStoredShapeCells B hB rows rest updated

theorem fillStoredShapeCells_correct (B : ℕ) (hB : 0<B) (rows : Array (Array ℕ))
    (code : Fin (2^(2*B)))
    (hrows : rows.toList.map Array.toList=(parseShapeAux (natToBits code.val) [] 0 []).2.2)
    (cells : List (Fin B × Fin B)) (table : (Fin B × Fin B) → Fin B) (cell : Fin B × Fin B) :
    (fillStoredShapeCells B hB rows cells table).val cell=
      if cell∈cells then shapeTableLookup B hB code cell.1 cell.2 else table cell := by
  induction cells generalizing table with
  | nil => simp [fillStoredShapeCells]
  | cons head rest ih =>
    simp only [fillStoredShapeCells,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : cell∈rest
    · simp [hm]
    · by_cases he : cell=head
      · subst head
        simp [hm,readStoredShapeCell_correct B hB rows code hrows cell.1 cell.2]
      · simp [hm,he]

theorem fillStoredShapeCells_cost (B : ℕ) (hB : 0<B) (rows : Array (Array ℕ))
    (cells : List (Fin B × Fin B)) (table : (Fin B × Fin B) → Fin B) :
    (fillStoredShapeCells B hB rows cells table).cost≤9*cells.length := by
  induction cells generalizing table with
  | nil => rfl
  | cons cell rest ih =>
    have hc := readStoredShapeCell_cost B hB rows cell.1 cell.2
    have hi := ih (Function.update table cell (readStoredShapeCell B hB rows cell.1 cell.2).val)
    simp only [fillStoredShapeCells,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    omega

noncomputable def buildStoredShapeMask (B : ℕ) (hB : 0<B) (code : Fin (2^(2*B))) :
    Comp {table : (Fin B × Fin B) → Fin B //
      ∀ cell,table cell=shapeTableLookup B hB code cell.1 cell.2} := by
  let bits := decodeStoredShapeBits (2*B) code.val
  let parsed := parseStoredShapeBits bits.val ([],0,#[])
  let rows := parsed.val.2.2
  let cells := (List.finRange B).product (List.finRange B)
  let filled := fillStoredShapeCells B hB rows cells (fun _ => ⟨0,hB⟩)
  have hp : rows.toList.map Array.toList=(parseShapeAux (natToBits code.val) [] 0 []).2.2 := by
    have hh := congrArg (fun r : List ℕ × ℕ × List (List ℕ) => r.2.2)
      (parseStoredShapeBits_correct bits.val ([],0,#[]))
    change rows.toList.map Array.toList=(parseShapeAux bits.val [] 0 []).2.2 at hh
    have hb : bits.val=natToBits code.val := decodeStoredShapeBits_correct (2*B) code.val code.isLt
    rw [hb] at hh
    exact hh
  have hc : ∀ cell,filled.val cell=shapeTableLookup B hB code cell.1 cell.2 := by
    intro cell
    rw [fillStoredShapeCells_correct B hB rows code hp]
    have hm : cell∈cells := List.mem_product.mpr ⟨List.mem_finRange cell.1,List.mem_finRange cell.2⟩
    simp [hm]
  exact {val := ⟨filled.val,hc⟩,trace := bits.trace++parsed.trace++filled.trace}

theorem buildStoredShapeMask_cost (B : ℕ) (hB : 0<B) (code : Fin (2^(2*B))) :
    (buildStoredShapeMask B hB code).cost≤1+24*B+25*(B*B) := by
  let bits := decodeStoredShapeBits (2*B) code.val
  let parsed := parseStoredShapeBits bits.val ([],0,#[])
  let rows := parsed.val.2.2
  have hd := decodeStoredShapeBits_cost (2*B) code.val
  have hl := decodeStoredShapeBits_length (2*B) code.val
  have hp := parseStoredShapeBits_cost bits.val ([],0,#[])
  simp only [List.length_nil,Nat.zero_add] at hp
  change parsed.cost≤(8+4*bits.val.length)*bits.val.length at hp
  have hp' : parsed.cost≤(8+8*B)*(2*B) := by
    apply le_trans hp
    apply Nat.mul_le_mul
    · change 8+4*bits.val.length≤8+8*B
      change bits.val.length≤2*B at hl
      omega
    · exact hl
  have hc := fillStoredShapeCells_cost B hB rows
    ((List.finRange B).product (List.finRange B)) (fun _ => ⟨0,hB⟩)
  have hlen : ((List.finRange B).product (List.finRange B)).length=B*B :=
    (List.length_product _ _).trans (by simp)
  rw [hlen] at hc
  unfold buildStoredShapeMask
  simp only [Comp.cost,List.length_append]
  change bits.cost+parsed.cost+(fillStoredShapeCells B hB rows
    ((List.finRange B).product (List.finRange B)) (fun _ => ⟨0,hB⟩)).cost≤_
  change bits.cost≤1+4*(2*B) at hd
  nlinarith only [hd,hp',hc]

noncomputable def fillStoredShapeMasks (B : ℕ) (hB : 0<B) :
    List (Fin (2^(2*B))) → (Fin (2^(2*B)) → (Fin B × Fin B) → Fin B) →
    Comp (Fin (2^(2*B)) → (Fin B × Fin B) → Fin B)
  | [],table => Comp.pure table
  | code::rest,table =>
    Comp.bind (buildStoredShapeMask B hB code) fun row =>
    Comp.bind (Comp.emit .arrayWrite (Function.update table code row.val)) fun updated =>
      fillStoredShapeMasks B hB rest updated

theorem fillStoredShapeMasks_correct (B : ℕ) (hB : 0<B)
    (indices : List (Fin (2^(2*B))))
    (table : Fin (2^(2*B)) → (Fin B × Fin B) → Fin B)
    (code : Fin (2^(2*B))) (cell : Fin B × Fin B) :
    (fillStoredShapeMasks B hB indices table).val code cell=
      if code∈indices then shapeTableLookup B hB code cell.1 cell.2 else table code cell := by
  induction indices generalizing table with
  | nil => simp [fillStoredShapeMasks]
  | cons head rest ih =>
    simp only [fillStoredShapeMasks,Comp.bind_val',Comp.emit_val,ih]
    by_cases hm : code∈rest
    · simp [hm]
    · by_cases he : code=head
      · subst head
        simp [hm,(buildStoredShapeMask B hB code).val.property cell]
      · simp [hm,he]

theorem fillStoredShapeMasks_cost (B : ℕ) (hB : 0<B)
    (indices : List (Fin (2^(2*B))))
    (table : Fin (2^(2*B)) → (Fin B × Fin B) → Fin B) :
    (fillStoredShapeMasks B hB indices table).cost≤(2+24*B+25*(B*B))*indices.length := by
  induction indices generalizing table with
  | nil => rfl
  | cons code rest ih =>
    have hc := buildStoredShapeMask_cost B hB code
    have hi := ih (Function.update table code (buildStoredShapeMask B hB code).val.val)
    simp only [fillStoredShapeMasks,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
    nlinarith only [hc,hi]

private def copyShapeIndices (B count : ℕ) (hc : count=2^(2*B)) :
    List (Fin count)→Comp (List (Fin (2^(2*B))))
  | []=>Comp.pure []
  | code::rest=>Comp.bind (Comp.emit .arrayWrite (Fin.cast hc code)) fun copied=>
      Comp.bind (copyShapeIndices B count hc rest) fun tail=>Comp.pure (copied::tail)
private theorem copyShapeIndices_val (B count : ℕ) (hc : count=2^(2*B)) (todo : List (Fin count)) :
    (copyShapeIndices B count hc todo).val=todo.map (Fin.cast hc) := by
  induction todo with
  | nil=>rfl
  | cons code rest ih=>simp [copyShapeIndices,Comp.bind_val',Comp.emit_val,ih]
private theorem copyShapeIndices_cost (B count : ℕ) (hc : count=2^(2*B)) (todo : List (Fin count)) :
    (copyShapeIndices B count hc todo).cost=todo.length := by
  induction todo with
  | nil=>rfl
  | cons code rest ih=>simp [copyShapeIndices,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,ih];omega

noncomputable def buildStoredShapeTable (B : ℕ) (hB : 0<B) :
    Comp {table : Fin (2^(2*B)) → Fin B → Fin B → Fin B //
      ∀ code idx rel,table code idx rel=shapeTableLookup B hB code idx rel} := by
  let count := Comp.bind (Comp.emit .wordAdd (B+B)) fun exponent=>
    Comp.emit .wordShift (2^exponent)
  have hcount : count.val=2^(2*B) := by
    simp only [count,Comp.bind_val',Comp.emit_val]
    rw [two_mul]
  let indices := copyShapeIndices B count.val hcount (List.finRange count.val)
  let rows := fillStoredShapeMasks B hB indices.val (fun _ _=>⟨0,hB⟩)
  have hi (code : Fin (2^(2*B))) : code∈indices.val := by
    rw [copyShapeIndices_val]
    exact List.mem_map.mpr ⟨Fin.cast hcount.symm code,List.mem_finRange _,by ext;rfl⟩
  have hr : ∀code idx rel,rows.val code (idx,rel)=shapeTableLookup B hB code idx rel := by
    intro code idx rel
    simp only [rows,fillStoredShapeMasks_correct,hi code,ite_true]
  exact ⟨⟨fun code idx rel=>rows.val code (idx,rel),hr⟩,
    count.trace++indices.trace++rows.trace⟩

theorem buildStoredShapeTable_cost (B : ℕ) (hB : 0<B) :
    (buildStoredShapeTable B hB).cost≤(4+24*B+25*(B*B))*2^(2*B) := by
  let count := Comp.bind (Comp.emit .wordAdd (B+B)) fun exponent=>
    Comp.emit .wordShift (2^exponent)
  have hcount : count.val=2^(2*B) := by
    simp only [count,Comp.bind_val',Comp.emit_val]
    rw [two_mul]
  have hc : count.cost=2 := rfl
  let indices := copyShapeIndices B count.val hcount (List.finRange count.val)
  let rows := fillStoredShapeMasks B hB indices.val (fun _ _=>⟨0,hB⟩)
  have hi : indices.cost=count.val := by
    simpa only [indices,copyShapeIndices_cost,List.length_finRange]
  have hil : indices.val.length=count.val := by
    simp only [indices,copyShapeIndices_val,List.length_map,List.length_finRange]
  have hr := fillStoredShapeMasks_cost B hB indices.val (fun _ _=>⟨0,hB⟩)
  change rows.cost≤_ at hr
  rw [hil,hcount] at hr
  rw [hcount] at hi
  have hp : 2≤2^(2*B) := by
    have hh := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤2*B by omega)
    simpa using hh
  unfold buildStoredShapeTable
  simp only [Comp.cost,List.length_append]
  change count.cost+indices.cost+rows.cost≤_
  nlinarith only [hr,hc,hi,hp]

end SSSP.Primitives
