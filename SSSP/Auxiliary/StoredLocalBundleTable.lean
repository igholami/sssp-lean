import SSSP.Auxiliary.StoredPreparedLocalBundle
import SSSP.Auxiliary.AtomCatalog
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
open scoped Classical
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
 {D : OwnerDecomp G T b} {cert : RouteCertificate (projectedPivotGraph D)}
 (C : AuxiliaryComponentData D cert (atomEdgeSet D cert) (atomRep D cert))
 (packed : AtomVertexPacking C) (buckets : AtomEdgeBuckets C)
 (source target : Fin (auxGraph D cert).m → Fin (auxGraph D cert).n)
 (weight : Fin (auxGraph D cert).m → ℝ)
 (source_eq : ∀e,source e=(auxGraph D cert).u e)
 (target_eq : ∀e,target e=(auxGraph D cert).v e)
 (weight_eq : ∀e,weight e=(auxGraph D cert).w e)
 (hmst : T.IsMST)
 (values : ∀c,PhysicalRadiusGridValues (D := D) (cert := cert) c)

abbrev LocalBundleKey := {c : Fin (auxGraph D cert).n // c≠auxRoot D cert}
abbrev LocalBundleCache := (c : LocalBundleKey (D := D) (cert := cert)) →
 Option (PreparedLocalBundle (D := D) (cert := cert) hmst c.val c.property)

noncomputable def populateLocalBundles :
 List {row : Fin (auxGraph D cert).n × Array (Fin (auxGraph D cert).n) // row∈packed.packed.inverses} →
 LocalBundleCache (D := D) (cert := cert) hmst → Comp (LocalBundleCache (D := D) (cert := cert) hmst)
 | [],cache=>Comp.pure cache
 | row::rows,cache=>
   Comp.bind (Comp.emit .wordCmp (⟨decide (row.val.1≠auxRoot D cert),rfl⟩ : {flag : Bool // flag=decide (row.val.1≠auxRoot D cert)})) fun keep=>
   Comp.bind (Comp.emit .branch keep) fun keep=>
   if hk:keep.val=true then
     have hn : row.val.1≠auxRoot D cert := of_decide_eq_true (keep.property.symm.trans hk)
     have hm : row.val.1∈C.components.representatives := by
       rw [←packed.catalog]
       exact List.mem_map.mpr ⟨row.val,row.property,rfl⟩
     have hc : C.components.representative row.val.1=row.val.1 :=
       (C.components.representatives_mem row.val.1).mp hm
     Comp.bind (buildStoredPreparedLocalBundle C packed buckets source target weight source_eq target_eq weight_eq
       hmst row.val.1 hc hn row.val.2 (packed.inverse_spec _ _ row.property) (values row.val.1)) fun bundle=>
     Comp.bind (Comp.emit .arrayWrite (Function.update cache ⟨row.val.1,hn⟩ (some bundle))) fun next=>
       populateLocalBundles rows next
   else populateLocalBundles rows cache

theorem populateLocalBundles_present
 (rows : List {row : Fin (auxGraph D cert).n × Array (Fin (auxGraph D cert).n) // row∈packed.packed.inverses})
 (cache : LocalBundleCache (D := D) (cert := cert) hmst)
 (c : LocalBundleKey (D := D) (cert := cert))
 (hc : (∃row∈rows,row.val.1=c.val) ∨ (cache c).isSome=true) :
 ((populateLocalBundles C packed buckets source target weight source_eq target_eq weight_eq hmst values rows cache).val c).isSome=true := by
 induction rows generalizing cache with
 | nil =>
   rcases hc with ⟨row,hrow,_⟩|hc
   · simp at hrow
   · exact hc
 | cons row rows ih =>
   dsimp only [populateLocalBundles,Comp.bind,Comp.emit]
   by_cases hk : decide (row.val.1≠auxRoot D cert)=true
   · simp only [dif_pos hk,Comp.bind_val',Comp.emit_val]
     apply ih
     by_cases he : c.val=row.val.1
     · right
       have heq : c=⟨row.val.1,by simpa only [←he] using c.property⟩ := Subtype.ext he
       rw [heq]
       simp only [Function.update_self,Option.isSome_some]
     · rcases hc with ⟨r,hr,hrc⟩|hc
       · left
         rcases List.mem_cons.mp hr with hr|hr
         · subst r; exact False.elim (he hrc.symm)
         · exact ⟨r,hr,hrc⟩
       · right
         rw [Function.update_of_ne (fun h=>he (congrArg Subtype.val h))]
         exact hc
   · rw [dif_neg hk]
     apply ih
     rcases hc with ⟨r,hr,hrc⟩|hc
     · left
       rcases List.mem_cons.mp hr with hr|hr
       · subst r
         have hn : row.val.1≠auxRoot D cert := by rw [hrc]; exact c.property
         exact False.elim (hk (by simp [hn]))
       · exact ⟨r,hr,hrc⟩
     · exact Or.inr hc

structure StoredLocalBundleTable where
 cache : LocalBundleCache (D := D) (cert := cert) hmst
 present : ∀c : LocalBundleKey (D := D) (cert := cert),
   C.components.representative c.val=c.val → (cache c).isSome=true

noncomputable def buildStoredLocalBundleTable :
 Comp (StoredLocalBundleTable C hmst) :=
 Comp.bind (Comp.emitN .arrayWrite (auxGraph D cert).n
   (fun _ : LocalBundleKey (D := D) (cert := cert)=>none : LocalBundleCache (D := D) (cert := cert) hmst)) fun initial=>
 let run:=populateLocalBundles C packed buckets source target weight source_eq target_eq weight_eq hmst values
   packed.packed.inverses.attach initial
 have hcomplete : ∀c : LocalBundleKey (D := D) (cert := cert), C.components.representative c.val=c.val → (run.val c).isSome=true := by
   intro c hc
   apply populateLocalBundles_present
   left
   have hm : c.val∈C.components.representatives := (C.components.representatives_mem _).mpr hc
   rw [←packed.catalog] at hm
   obtain ⟨row,hrow,he⟩:=List.mem_map.mp hm
   exact ⟨⟨row,hrow⟩,List.mem_attach _ _,he⟩
 {val:=⟨run.val,hcomplete⟩,trace:=run.trace}

noncomputable def StoredLocalBundleTable.get
 (table : StoredLocalBundleTable C hmst) (c : LocalBundleKey (D := D) (cert := cert))
 (hc : C.components.representative c.val=c.val) :
 PreparedLocalBundle (D := D) (cert := cert) hmst c.val c.property :=
 (table.cache c).get (table.present c hc)
end SSSP.Auxiliary
