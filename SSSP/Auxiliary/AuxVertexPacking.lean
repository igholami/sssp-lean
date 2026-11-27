import SSSP.Auxiliary.OwnerCoordinate
import SSSP.Primitives.PackedVertices
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ} (D : OwnerDecomp G T b)

def collectNonPivotVertices (flags : Fin G.n → Bool) : List (Fin G.n) → Comp (List (Fin G.n))
 | [] => Comp.pure []
 | v::vs => Comp.bind (Comp.emit .arrayRead (flags v)) fun pivot =>
   Comp.bind (Comp.emit .wordBit (!pivot)) fun keep =>
   Comp.bind (Comp.emit .branch keep) fun keep =>
   Comp.bind (collectNonPivotVertices flags vs) fun tail =>
     if keep then Comp.emit .arrayWrite (v::tail) else Comp.pure tail

@[simp] theorem collectNonPivotVertices_val (flags : Fin G.n → Bool) (vs : List (Fin G.n)) :
 (collectNonPivotVertices flags vs).val=vs.filter (fun v=>!flags v) := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
   simp only [collectNonPivotVertices,Comp.bind_val',Comp.emit_val,ih,List.filter_cons]
   cases flags v <;> rfl

theorem collectNonPivotVertices_cost (flags : Fin G.n → Bool) (vs : List (Fin G.n)) :
 (collectNonPivotVertices flags vs).cost≤4*vs.length := by
 induction vs with
 | nil => simp [collectNonPivotVertices]
 | cons v vs ih =>
   simp only [collectNonPivotVertices,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
   cases flags v <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,Comp.emit_cost,Comp.pure_cost] <;> omega

def appendAuxInverse : List (Fin G.n) → Array (Fin G.n) → Comp (Array (Fin G.n))
 | [],out => Comp.pure out
 | v::vs,out => Comp.bind (Comp.emit .arrayRead v) fun v =>
   Comp.bind (Comp.emit .arrayWrite (out.push v)) (appendAuxInverse vs)

@[simp] theorem appendAuxInverse_val (vs : List (Fin G.n)) (out : Array (Fin G.n)) :
 (appendAuxInverse vs out).val.toList=out.toList++vs := by
 induction vs generalizing out with
 | nil => simp [appendAuxInverse]
 | cons v vs ih => simp [appendAuxInverse,Comp.bind_val',Comp.emit_val,ih,List.append_assoc]

@[simp] theorem appendAuxInverse_cost (vs : List (Fin G.n)) (out : Array (Fin G.n)) :
 (appendAuxInverse vs out).cost=2*vs.length := by
 induction vs generalizing out with
 | nil => rfl
 | cons v vs ih => simp [appendAuxInverse,Comp.bind_cost',Comp.emit_cost,ih]; omega

structure AuxVertexPacking where
 nonpivots : List (Fin G.n)
 nonpivots_eq : nonpivots=nonPivotList D
 packed : PackedVertexData nonpivots
 inverse : Array (Fin G.n)
 inverse_eq : inverse.toList=G.defaultRoot::nonPivotList D

noncomputable def buildAuxVertexPacking (flags : Fin G.n → Bool)
 (hflags : ∀v,flags v=true ↔ v∈D.A) : Comp (AuxVertexPacking D) :=
 let run := collectNonPivotVertices flags (List.finRange G.n)
 have he : run.val=nonPivotList D := by
   rw [collectNonPivotVertices_val]
   unfold nonPivotList
   apply List.filter_congr
   intro v hv
   cases hb : flags v
   · have hn : v∉D.A := fun h=>by have := (hflags v).mpr h; simp [hb] at this
     simp [hn]
   · simp [(hflags v).mp hb]
 Comp.bind (⟨⟨run.val,he⟩,run.trace⟩ : Comp {vs : List (Fin G.n) // vs=nonPivotList D}) fun vertices =>
 Comp.bind (packVertices vertices.val (by rw [vertices.property]; exact nonPivotList_nodup D)) fun packed =>
 let inverse := appendAuxInverse vertices.val #[G.defaultRoot]
 {val := ⟨vertices.val,vertices.property,packed,inverse.val,by
   have h := appendAuxInverse_val vertices.val #[G.defaultRoot]
   change inverse.val.toList=G.defaultRoot::vertices.val at h
   exact h.trans (congrArg (fun vs=>G.defaultRoot::vs) vertices.property)⟩,
  trace := [Op.arrayWrite]++inverse.trace}

theorem buildAuxVertexPacking_cost (flags : Fin G.n → Bool)
 (hflags : ∀v,flags v=true ↔ v∈D.A) :
 (buildAuxVertexPacking D flags hflags).cost≤12*G.n+1 := by
 let run := collectNonPivotVertices flags (List.finRange G.n)
 have hf := collectNonPivotVertices_cost flags (List.finRange G.n)
 simp only [List.length_finRange] at hf
 change run.cost≤4*G.n at hf
 have hl : run.val.length≤G.n := by
   rw [collectNonPivotVertices_val]
   exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := G.n))
 unfold buildAuxVertexPacking
 rw [Comp.bind_cost',Comp.bind_cost']
 change run.cost+((packVertices run.val _).cost+([Op.arrayWrite]++(appendAuxInverse run.val #[G.defaultRoot]).trace).length)≤_
 rw [List.length_append,List.length_singleton]
 change run.cost+((packVertices run.val _).cost+(1+(appendAuxInverse run.val #[G.defaultRoot]).cost))≤_
 rw [packVertices_cost,appendAuxInverse_cost]
 omega

namespace AuxVertexPacking
variable {D} (data : AuxVertexPacking D)

theorem inverse_size : data.inverse.size=auxN D := by
 have h := congrArg List.length data.inverse_eq
 simpa only [Array.length_toList,List.length_cons,auxN] using h

noncomputable def original (v : Fin (auxN D)) : Fin G.n :=
 data.inverse[v.val]'(by rw [data.inverse_size]; exact v.isLt)

theorem original_eq_auxLift (v : Fin (auxN D)) (hv : v≠rootA D) :
 data.original v=auxLift D v := by
 have hn : v.val≠0 := fun h=>hv (Fin.ext h)
 have h := congrArg (fun vs : List (Fin G.n)=>vs[v.val]?) data.inverse_eq
 have hi : v.val<data.inverse.size := by rw [data.inverse_size]; exact v.isLt
 rw [Array.getElem?_toList,Array.getElem?_eq_getElem hi] at h
 have hvpos : 0<v.val := by omega
 obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
 have hbound : k<(nonPivotList D).length := by have := v.isLt; dsimp only [auxN] at this; omega
 have hlist : (G.defaultRoot::nonPivotList D)[v.val]?=some ((nonPivotList D)[k]'hbound) := by
   rw [hk,List.getElem?_cons_succ,List.getElem?_eq_getElem hbound]
 rw [hlist] at h
 have he := Option.some.inj h
 unfold original
 rw [he]
 simp only [auxLift,hn,↓reduceDIte]
 congr 1
 omega

theorem original_spec (v : Fin (auxN D)) (hv : v≠rootA D) : auxProj D (data.original v)=v := by
 rw [data.original_eq_auxLift v hv]
 exact auxProj_auxLift D hv

noncomputable def readOriginal (v : Fin (auxN D)) : Comp (Option (Fin G.n)) :=
 Comp.bind (Comp.emit .wordCmp (decide (v.val=0))) fun isRoot =>
 Comp.bind (Comp.emit .branch isRoot) fun isRoot =>
 if isRoot then Comp.pure none else
   Comp.bind (Comp.emit .arrayRead (data.original v)) fun original => Comp.pure (some original)

theorem readOriginal_root : (data.readOriginal (rootA D)).val=none := by
 simp [readOriginal,rootA,Comp.bind_val',Comp.emit_val]

theorem readOriginal_nonroot (v : Fin (auxN D)) (hv : v≠rootA D) :
 (data.readOriginal v).val=some (data.original v) := by
 have hn : v.val≠0 := fun h=>hv (Fin.ext h)
 simp [readOriginal,hn,Comp.bind_val',Comp.emit_val,Comp.pure_val]

theorem readOriginal_spec (v : Fin (auxN D)) (original : Fin G.n)
 (hv : (data.readOriginal v).val=some original) : auxProj D original=v := by
 by_cases hr : v=rootA D
 · subst v; rw [data.readOriginal_root] at hv; cases hv
 · rw [data.readOriginal_nonroot v hr] at hv
   have he : data.original v=original := Option.some.inj hv
   exact he ▸ data.original_spec v hr

theorem readOriginal_cost (v : Fin (auxN D)) : (data.readOriginal v).cost≤3 := by
 by_cases h : v.val=0 <;>
   simp [readOriginal,h,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,Comp.pure_cost]

private theorem position_eq_idxOf {n : ℕ} (vs : List (Fin n)) (v : Fin n)
 (hv : v∈vs) (i : ℕ) : vertexPosition i vs v=some (i+vs.idxOf v) := by
 induction vs generalizing i with
 | nil => simp at hv
 | cons x xs ih =>
   by_cases he : v=x
   · subst v; simp [vertexPosition]
   · have hm : v∈xs := List.mem_of_ne_of_mem he hv
     simp only [vertexPosition,if_neg he]
     rw [ih hm]
     simp [List.idxOf_cons_ne xs (Ne.symm he),Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

noncomputable def projectionFromStored (v : Fin G.n)
 (stored : {out : Option ℕ // out=data.packed.index v}) : Comp {a : Fin (auxN D) // a=auxProj D v} :=
 match h : stored.val with
 | none =>
   have hp : data.packed.index v=none := stored.property.symm.trans h
   have hn : v∉data.nonpivots := by
     rw [data.packed.index_eq] at hp
     exact (vertexPosition_eq_none_iff _ _ _).mp hp
   have hv : v∈D.A := by
     by_contra hnot
     have hm : v∈nonPivotList D := (mem_nonPivotList_iff D v).mpr hnot
     exact hn ((congrArg (fun vs : List (Fin G.n)=>v∈vs) data.nonpivots_eq).mpr hm)
   Comp.pure ⟨rootA D,by simp only [auxProj,dif_pos hv]⟩
 | some k =>
   have hp : data.packed.index v=some k := stored.property.symm.trans h
   have hm : v∈data.nonpivots := by
     by_contra hn
     have hz := (vertexPosition_eq_none_iff data.nonpivots 0 v).mpr hn
     rw [data.packed.index_eq,hz] at hp
     cases hp
   have hmc : v∈nonPivotList D := (congrArg (fun vs : List (Fin G.n)=>v∈vs) data.nonpivots_eq).mp hm
   have hv : v∉D.A := (mem_nonPivotList_iff D v).mp hmc
   have hk : k=(nonPivotList D).idxOf v := by
     have hs : some k=some (data.nonpivots.idxOf v) := by
       exact hp.symm.trans ((data.packed.index_eq v).trans (by simpa only [Nat.zero_add] using position_eq_idxOf data.nonpivots v hm 0))
     exact (Option.some.inj hs).trans (congrArg (fun vs : List (Fin G.n)=>vs.idxOf v) data.nonpivots_eq)
   Comp.bind (Comp.emit .wordAdd (⟨k+1,rfl⟩ : {out : ℕ // out=k+1})) fun index =>
   Comp.pure ⟨⟨index.val,by
     rw [index.property,hk]
     exact Nat.succ_lt_succ (List.idxOf_lt_length_iff.mpr hmc)⟩,by
     apply Fin.ext
     change index.val=(auxProj D v).val
     have hproj : (auxProj D v).val=(nonPivotList D).idxOf v+1 := by simp only [auxProj,dif_neg hv]
     exact index.property.trans ((congrArg (fun x : ℕ=>x+1) hk).trans hproj.symm)⟩

noncomputable def readProjection (v : Fin G.n) : Comp {a : Fin (auxN D) // a=auxProj D v} :=
 Comp.bind (Comp.emit .arrayRead
   (⟨data.packed.index v,rfl⟩ : {out : Option ℕ // out=data.packed.index v})) fun stored =>
 Comp.bind (Comp.emit .branch stored) (data.projectionFromStored v)

theorem projectionFromStored_cost (v : Fin G.n)
 (stored : {out : Option ℕ // out=data.packed.index v}) :
 (data.projectionFromStored v stored).cost≤1 := by
 unfold projectionFromStored
 split <;> simp only [Comp.pure_cost,Comp.bind_cost',Comp.emit_cost] <;> norm_num

theorem readProjection_cost (v : Fin G.n) : (data.readProjection v).cost≤3 := by
 have hc := data.projectionFromStored_cost v ⟨data.packed.index v,rfl⟩
 unfold readProjection
 rw [Comp.bind_cost',Comp.bind_cost']
 change 1+(1+(data.projectionFromStored v ⟨data.packed.index v,rfl⟩).cost)≤3
 omega

end AuxVertexPacking
end SSSP.Auxiliary
