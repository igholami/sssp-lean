import SSSP.Auxiliary.AtomVertexPacking
import SSSP.Auxiliary.Chronology
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}

noncomputable def filterRootCatalog {n : ℕ} (root : Fin n) : List (Fin n) → Comp (List (Fin n))
 | [] => Comp.pure []
 | v::vs => Comp.bind (Comp.emit .wordCmp (decide (v≠root))) fun keep =>
   Comp.bind (Comp.emit .branch keep) fun keep =>
   Comp.bind (filterRootCatalog root vs) fun tail =>
     if keep then Comp.emit .arrayWrite (v::tail) else Comp.pure tail

theorem filterRootCatalog_val {n : ℕ} (root : Fin n) (vs : List (Fin n)) :
 (filterRootCatalog root vs).val=vs.filter (fun v=>decide (v≠root)) := by
 induction vs with
 | nil => rfl
 | cons v vs ih =>
   simp only [filterRootCatalog,Comp.bind_val',Comp.emit_val,ih,List.filter_cons]
   split <;> rfl

theorem filterRootCatalog_cost {n : ℕ} (root : Fin n) (vs : List (Fin n)) :
 (filterRootCatalog root vs).cost ≤ 3*vs.length := by
 induction vs with
 | nil => simp [filterRootCatalog]
 | cons v vs ih =>
   simp only [filterRootCatalog,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
   by_cases h : v=root <;> simp only [h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,Comp.pure_cost,Comp.emit_cost] <;> simp [h] <;> omega

variable (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))

structure AtomCatalog where
 vertices : List (Fin (auxGraph D cert).n)
 nodup : vertices.Nodup
 member : ∀v,v∈vertices ↔ v∈atomReps D cert
 packed : PackedVertexData vertices

noncomputable def buildAtomCatalog (hmst : T.IsMST) : Comp (AtomCatalog (D := D) (cert := cert)) :=
 let run := filterRootCatalog (auxRoot D cert) C.components.representatives
 have hnd : run.val.Nodup := by rw [filterRootCatalog_val]; exact C.components.representatives_nodup.filter _
 have hm : ∀v,v∈run.val ↔ v∈atomReps D cert := by
   intro v
   rw [filterRootCatalog_val,List.mem_filter,decide_eq_true_eq,C.components.representatives_mem]
   constructor
   · rintro ⟨hf,hn⟩
     have hfix : atomRep D cert v=v := (congrFun C.representative_spec v).symm.trans hf
     exact hfix ▸ atomRep_mem_atomReps D cert hn
   · intro h
     have hf : atomRep D cert v=v := by
       obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
       exact atomRep_idemp D cert x
     exact ⟨(congrFun C.representative_spec v).trans hf,atomRep_ne_root D cert hmst h⟩
 Comp.bind (⟨⟨run.val,hnd,hm⟩,run.trace⟩ :
  Comp {vs : List (Fin (auxGraph D cert).n) // vs.Nodup ∧ ∀v,v∈vs ↔ v∈atomReps D cert}) fun actual =>
 Comp.bind (packVertices actual.val actual.property.1) fun packed =>
 Comp.pure ⟨actual.val,actual.property.1,actual.property.2,packed⟩

theorem buildAtomCatalog_cost (hmst : T.IsMST) :
 (buildAtomCatalog C hmst).cost ≤ 9*(auxGraph D cert).n := by
 have hf := filterRootCatalog_cost (auxRoot D cert) C.components.representatives
 have hl : (filterRootCatalog (auxRoot D cert) C.components.representatives).val.length ≤
   C.components.representatives.length := by rw [filterRootCatalog_val]; exact List.length_filter_le _ _
 have hn : C.components.representatives.length ≤ (auxGraph D cert).n := by
   simpa only [Fintype.card_fin] using C.components.representatives_nodup.length_le_card
 unfold buildAtomCatalog
 rw [Comp.bind_cost',Comp.bind_cost']
 change (filterRootCatalog (auxRoot D cert) C.components.representatives).cost +
   ((packVertices _ _).cost + 0) ≤ _
 rw [packVertices_cost]
 change (filterRootCatalog (auxRoot D cert) C.components.representatives).cost +
   ((2*(auxGraph D cert).n+4*(filterRootCatalog (auxRoot D cert) C.components.representatives).val.length)+0) ≤ _
 omega

variable (catalog : AtomCatalog (D := D) (cert := cert))

noncomputable def AtomCatalog.rep (i : Fin catalog.packed.inverse.size) : Fin (auxGraph D cert).n :=
 catalog.packed.inverse[i]

theorem AtomCatalog.rep_mem (i : Fin catalog.packed.inverse.size) :
 catalog.rep i∈atomReps D cert := by
 apply (catalog.member _).mp
 rw [← catalog.packed.inverse_eq]
 exact List.getElem_mem (by simpa only [Array.length_toList] using i.isLt)

noncomputable def AtomCatalog.atomOfVertex (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
 Fin catalog.packed.inverse.size :=
 catalog.packed.identifier (C.components.representative v) ((catalog.member _).mpr (by
   rw [C.representative_spec]
   exact atomRep_mem_atomReps D cert hv))

theorem AtomCatalog.rep_atomOfVertex (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
 catalog.rep (catalog.atomOfVertex C v hv)=atomRep D cert v :=
 (catalog.packed.inverse_lookup _ _).trans (congrFun C.representative_spec v)

theorem AtomCatalog.rep_injective : Function.Injective catalog.rep := by
 intro i j hij
 have hn : catalog.packed.inverse.toList.Nodup := by
   rw [catalog.packed.inverse_eq]
   exact catalog.nodup
 apply Fin.ext
 apply hn.getElem_inj_iff.mp
 unfold AtomCatalog.rep at hij
 change catalog.packed.inverse[i.val] = catalog.packed.inverse[j.val] at hij
 simpa only [Array.getElem_toList] using hij

theorem AtomCatalog.size_le : catalog.packed.inverse.size ≤ (auxGraph D cert).n := by
 have he := congrArg List.length catalog.packed.inverse_eq
 simp only [Array.length_toList] at he
 calc
  _ = catalog.vertices.length := he
  _ ≤ (auxGraph D cert).n := by simpa only [Fintype.card_fin] using catalog.nodup.length_le_card

noncomputable def readAtomIdentifier (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
 Comp {a : Fin catalog.packed.inverse.size // a=catalog.atomOfVertex C v hv} :=
 Comp.bind (Comp.emit .arrayRead
   (⟨C.components.representative v,rfl⟩ : {r : Fin (auxGraph D cert).n // r=C.components.representative v})) fun rep =>
 have hr : rep.val∈catalog.vertices := (catalog.member _).mpr (by
   rw [rep.property,congrFun C.representative_spec v]
   exact atomRep_mem_atomReps D cert hv)
 Comp.bind (Comp.emit .arrayRead
   (⟨catalog.packed.index rep.val,catalog.packed.identifier_eq rep.val hr⟩ :
   {stored : Option ℕ // stored=some (catalog.packed.identifier rep.val hr).val})) fun stored =>
 let k := stored.val.get (by rw [stored.property]; rfl)
 have hk : k=(catalog.packed.identifier rep.val hr).val := by simp only [k,stored.property,Option.get_some]
 Comp.pure ⟨⟨k,by rw [hk]; exact (catalog.packed.identifier rep.val hr).isLt⟩,by
   apply Fin.ext
   change k=(catalog.atomOfVertex C v hv).val
   have he : catalog.packed.identifier rep.val hr=catalog.atomOfVertex C v hv := by
     rcases rep with ⟨rep,he⟩
     cases he
     rfl
   exact hk.trans (congrArg Fin.val he)⟩

theorem readAtomIdentifier_cost (v : Fin (auxGraph D cert).n) (hv : v≠auxRoot D cert) :
 (readAtomIdentifier C catalog v hv).cost=2 := by
 unfold readAtomIdentifier
 rw [Comp.bind_cost',Comp.bind_cost']
 rfl

end SSSP.Auxiliary
