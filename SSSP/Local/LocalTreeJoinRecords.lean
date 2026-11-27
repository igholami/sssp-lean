import SSSP.Local.LocalJoinEvents
import SSSP.Primitives.MSTSelection

/-! Retain selected block-MST edges as actual state endpoint/weight records. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives RadialParams
open scoped Classical
variable {G : PosGraph} (P : RadialParams G)

abbrev StateTreeRecord := StateVertex P × StateVertex P × ℝ

noncomputable def readBlockTreeRecords (B : Fin P.numBlocks)
    (embed : Fin (blockMultigraph P B).n → StateVertex P) :
    List (Fin (blockMultigraph P B).m) → Comp (List (StateTreeRecord P))
  | [] => Comp.pure []
  | e::es =>
      Comp.bind (Comp.emit .arrayRead ((blockMultigraph P B).u e)) fun u =>
      Comp.bind (Comp.emit .arrayRead ((blockMultigraph P B).v e)) fun v =>
      Comp.bind (Comp.emit .arrayRead (embed u)) fun x =>
      Comp.bind (Comp.emit .arrayRead (embed v)) fun y =>
      Comp.bind (Comp.emit .arrayRead ((blockMultigraph P B).w e)) fun weight =>
      Comp.bind (readBlockTreeRecords B embed es) fun tail =>
        Comp.emit .arrayWrite ((x,y,weight)::tail)

@[simp] theorem readBlockTreeRecords_val (B : Fin P.numBlocks)
    (embed : Fin (blockMultigraph P B).n → StateVertex P) (es : List (Fin (blockMultigraph P B).m)) :
    (readBlockTreeRecords P B embed es).val = es.map (fun e =>
      (embed ((blockMultigraph P B).u e),embed ((blockMultigraph P B).v e),(blockMultigraph P B).w e)) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [readBlockTreeRecords,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem readBlockTreeRecords_cost (B : Fin P.numBlocks)
    (embed : Fin (blockMultigraph P B).n → StateVertex P) (es : List (Fin (blockMultigraph P B).m)) :
    (readBlockTreeRecords P B embed es).cost = 6*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [readBlockTreeRecords,Comp.bind_cost',Comp.emit_cost,ih]; omega

/-- Select real tree edges and read their records from the returned edge IDs. -/
noncomputable def buildBlockTreeRecords (B : Fin P.numBlocks)
    (embed : Fin (blockMultigraph P B).n → StateVertex P) : Comp (List (StateTreeRecord P)) :=
  Comp.bind (buildMSTSelection (blockMultigraph P B) (blockMultigraph_connected P B) (blockSize_pos P B))
    fun selection => readBlockTreeRecords P B embed selection.selected

theorem buildBlockTreeRecords_mem (B : Fin P.numBlocks)
    (embed : Fin (blockMultigraph P B).n → StateVertex P)
    (x y : StateVertex P) (w : ℝ) :
    (x,y,w) ∈ (buildBlockTreeRecords P B embed).val ↔
    ∃ e ∈ (blockMST P B).edges, embed ((blockMultigraph P B).u e) = x ∧
      embed ((blockMultigraph P B).v e) = y ∧ (blockMultigraph P B).w e = w := by
  let selection := buildMSTSelection (blockMultigraph P B) (blockMultigraph_connected P B) (blockSize_pos P B)
  have hs : ∀ e, e ∈ selection.val.selected ↔ e ∈ (blockMST P B).edges := by
    intro e
    have he := selection.val.selected_spec
    rw [selection.val.tree_eq] at he
    change selection.val.selected.toFinset = (blockMST P B).edges at he
    rw [← he,List.mem_toFinset]
  change (x,y,w) ∈ (readBlockTreeRecords P B embed selection.val.selected).val ↔ _
  simp only [readBlockTreeRecords_val,List.mem_map,Prod.mk.injEq,hs]

theorem blockSelection_length_le (B : Fin P.numBlocks) :
    (buildMSTSelection (blockMultigraph P B) (blockMultigraph_connected P B)
      (blockSize_pos P B)).val.selected.length ≤ (blockMultigraph P B).m := by
  let run := buildMSTSelection (blockMultigraph P B) (blockMultigraph_connected P B) (blockSize_pos P B)
  have hc := Finset.card_le_univ run.val.selected.toFinset
  rw [List.toFinset_card_of_nodup run.val.selected_nodup,Fintype.card_fin] at hc
  exact hc

 theorem buildBlockTreeRecords_length (B : Fin P.numBlocks)
    (embed : Fin (blockMultigraph P B).n → StateVertex P) :
    (buildBlockTreeRecords P B embed).val.length ≤ (blockMultigraph P B).m := by
  simp only [buildBlockTreeRecords,Comp.bind_val',readBlockTreeRecords_val,List.length_map]
  exact blockSelection_length_le P B

 theorem buildBlockTreeRecords_cost (B : Fin P.numBlocks)
    (embed : Fin (blockMultigraph P B).n → StateVertex P) :
    (buildBlockTreeRecords P B embed).cost ≤
      (buildMSTSelection (blockMultigraph P B) (blockMultigraph_connected P B)
        (blockSize_pos P B)).cost + 6*(blockMultigraph P B).m := by
  simp only [buildBlockTreeRecords,Comp.bind_cost',readBlockTreeRecords_cost]
  have h := blockSelection_length_le P B
  omega

def appendStateTreeRecords : List (StateTreeRecord P) → List (StateTreeRecord P) → Comp (List (StateTreeRecord P))
  | [],tail => Comp.pure tail
  | r::rs,tail => Comp.bind (appendStateTreeRecords rs tail) fun rest => Comp.emit .arrayWrite (r::rest)

@[simp] theorem appendStateTreeRecords_val (xs ys : List (StateTreeRecord P)) :
    (appendStateTreeRecords P xs ys).val = xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendStateTreeRecords,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem appendStateTreeRecords_cost (xs ys : List (StateTreeRecord P)) :
    (appendStateTreeRecords P xs ys).cost = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendStateTreeRecords,Comp.bind_cost',Comp.emit_cost,ih]

noncomputable def buildAllBlockTreeRecords
    (embed : ∀ B, Fin (blockMultigraph P B).n → StateVertex P) :
    List (Fin P.numBlocks) → Comp (List (StateTreeRecord P))
  | [] => Comp.pure []
  | B::Bs => Comp.bind (buildBlockTreeRecords P B (embed B)) fun front =>
      Comp.bind (buildAllBlockTreeRecords embed Bs) fun tail => appendStateTreeRecords P front tail

theorem buildAllBlockTreeRecords_cost
    (embed : ∀ B, Fin (blockMultigraph P B).n → StateVertex P)
    (blocks : List (Fin P.numBlocks)) :
    (buildAllBlockTreeRecords P embed blocks).cost ≤
      (blocks.map (fun B => (buildMSTSelection (blockMultigraph P B)
        (blockMultigraph_connected P B) (blockSize_pos P B)).cost +
          7*(blockMultigraph P B).m)).sum := by
  induction blocks with
  | nil => rfl
  | cons B Bs ih =>
    have hc := buildBlockTreeRecords_cost P B (embed B)
    have hl := buildBlockTreeRecords_length P B (embed B)
    simp only [buildAllBlockTreeRecords,Comp.bind_cost',appendStateTreeRecords_cost,
      List.map_cons,List.sum_cons]
    omega

theorem buildAllBlockTreeRecords_mem
    (embed : ∀ B, Fin (blockMultigraph P B).n → StateVertex P)
    (blocks : List (Fin P.numBlocks)) (x y : StateVertex P) (w : ℝ) :
    (x,y,w) ∈ (buildAllBlockTreeRecords P embed blocks).val ↔
    ∃ B ∈ blocks, ∃ e ∈ (blockMST P B).edges,
      embed B ((blockMultigraph P B).u e) = x ∧
      embed B ((blockMultigraph P B).v e) = y ∧ (blockMultigraph P B).w e = w := by
  induction blocks with
  | nil => simp [buildAllBlockTreeRecords,Comp.pure_val]
  | cons B Bs ih =>
    simp only [buildAllBlockTreeRecords,Comp.bind_val',appendStateTreeRecords_val,List.mem_append,
      buildBlockTreeRecords_mem,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨C,hC,h⟩)
      · exact ⟨B,Or.inl rfl,h⟩
      · exact ⟨C,Or.inr hC,h⟩
    · rintro ⟨C,(rfl | hC),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨C,hC,h⟩

theorem buildAllBlockTreeRecords_exact
    (embed : ∀ B, Fin (blockMultigraph P B).n → StateVertex P)
    (he : ∀ B i, embed B i = (blockStateEquiv P B i).val)
    (blocks : List (Fin P.numBlocks)) (hb : ∀ B, B ∈ blocks)
    (x y : StateVertex P) (w : ℝ) :
    IsBlockMSTEdge P x y w ↔
      (x,y,w) ∈ (buildAllBlockTreeRecords P embed blocks).val ∨
      (y,x,w) ∈ (buildAllBlockTreeRecords P embed blocks).val := by
  simp only [buildAllBlockTreeRecords_mem,he,IsBlockMSTEdge]
  constructor
  · rintro ⟨B,e,hm,hw,(⟨hx,hy⟩ | ⟨hy,hx⟩)⟩
    · exact Or.inl ⟨B,hb B,e,hm,hx,hy,hw⟩
    · exact Or.inr ⟨B,hb B,e,hm,hy,hx,hw⟩
  · rintro (⟨B,_,e,hm,hx,hy,hw⟩ | ⟨B,_,e,hm,hy,hx,hw⟩)
    · exact ⟨B,e,hm,hw,Or.inl ⟨hx,hy⟩⟩
    · exact ⟨B,e,hm,hw,Or.inr ⟨hy,hx⟩⟩

end SSSP.Local
