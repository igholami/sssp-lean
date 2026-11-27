import SSSP.Local.HierarchyLinkPruningData
import SSSP.Local.HierarchyLinkStreamSemantics
import SSSP.Local.SpokeForestConnectivity
import SSSP.Primitives.GroupedEquivalenceTransport

/-! Actual selected link IDs preserve every sibling component. MST paths stay
inside one parent group; each selected row carries the original physical link. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Evaluation
open scoped Classical
variable {phys : Multigraph} {D : StateGraph phys} {H : OrderedHierarchy D}

def hierarchyChildLinkStep (H : OrderedHierarchy D) (links : List (PhysLink D))
 (C a b : Fin H.K) : Prop :=
 H.parent a=some C ∧H.parent b=some C ∧∃lk∈links,lk.weight≤H.c0*H.height C ∧
  ((H.isAnc a (H.leaf lk.x) ∧H.isAnc b (H.leaf lk.y)) ∨
   (H.isAnc b (H.leaf lk.x) ∧H.isAnc a (H.leaf lk.y)))

theorem hierarchyChildLinkStep_symm (links : List (PhysLink D)) (C a b : Fin H.K)
 (h : hierarchyChildLinkStep H links C a b) : hierarchyChildLinkStep H links C b a := by
 obtain ⟨ha,hb,lk,hl,hw,hor⟩ := h
 exact ⟨hb,ha,lk,hl,hw,hor.symm⟩

private theorem rtc_symm {α : Type} {R : α→α→Prop}
 (hsymm : ∀{a b},R a b →R b a) {a b : α} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
 induction h with
 | refl =>exact .refl
 | tail _ hstep ih =>exact .head (hsymm hstep) ih

private theorem rtc_of_eqvGen_symmetric {α : Type} {R : α→α→Prop}
 (hsymm : ∀{a b},R a b →R b a) {a b : α} (h : Relation.EqvGen R a b) : Relation.ReflTransGen R a b := by
 induction h with
 | rel a b h =>exact .single h
 | refl a =>exact .refl
 | symm a b h ih =>exact rtc_symm hsymm ih
 | trans a b c _ _ ih₁ ih₂ =>exact ih₁.trans ih₂

namespace StoredHierarchyLinkPruning
variable (out : StoredHierarchyLinkPruning H)

theorem selected_stable (a b : Fin H.K) (he : out.selected.Edge a b) : H.parent a=H.parent b := by
 obtain ⟨r,hr,ha,hb⟩ := he
 obtain ⟨C,_,hs,ht,_⟩ := out.projection.record_sound r
 exact ((congrArg H.parent ha).symm.trans hs).trans (ht.symm.trans (congrArg H.parent hb))

theorem selected_step (hc0 : H.c0=2) (C a b : Fin H.K)
 (he : out.selected.Edge a b) (ha : H.parent a=some C) : hierarchyChildLinkStep H out.links C a b := by
 obtain ⟨r,hr,hsrc,hdst⟩ := he
 obtain ⟨group,hgroup,hs,ht,hsa,hta,hne,hw⟩ := out.projection.record_sound r
 have hg : group=C := Option.some.inj (hs.symm.trans ((congrArg H.parent hsrc).trans ha))
 subst group
 have hb : H.parent b=some C := (congrArg H.parent hdst).symm.trans ht
 let link := out.projection.links[(out.projection.records[r.val]).origin.val]
 have hl : link∈out.links := by
   rw [out.links_eq]
   exact List.mem_map.mpr ⟨r,hr,rfl⟩
 have hweight : link.weight≤H.c0*H.height C := by
   rw [hc0]
   change link.weight≤2*H.height C
   have heq : H.height C+H.height C=2*H.height C := by ring
   exact hw.trans_eq heq
 have has : H.isAnc a (H.leaf link.x) := by
   rw [←hsrc]
   exact H.isAnc_of_forest hsa
 have hbt : H.isAnc b (H.leaf link.y) := by
   rw [←hdst]
   exact H.isAnc_of_forest hta
 exact ⟨ha,hb,link,hl,hweight,Or.inl ⟨has,hbt⟩⟩

theorem selected_path (hc0 : H.c0=2) (C a b : Fin H.K)
 (hp : Relation.EqvGen out.selected.Edge a b) (ha : H.parent a=some C) :
 Relation.ReflTransGen (hierarchyChildLinkStep H out.links C) a b := by
 have path := eqvGen_transport_group H.parent (some C) out.selected_stable
   (fun x y h hx =>out.selected_step hc0 C x y h hx) hp ha
 exact rtc_of_eqvGen_symmetric (fun {_ _} h =>hierarchyChildLinkStep_symm out.links C _ _ h) path

theorem original_link_path (hc0 : H.c0=2) (hex : H.IsExactAnc)
 (e : Fin out.projection.links.size) (C a b : Fin H.K)
 (ha : H.parent a=some C) (hb : H.parent b=some C) (hne : a≠b)
 (hs : H.isAnc a (H.leaf out.projection.links[e.val].x))
 (ht : H.isAnc b (H.leaf out.projection.links[e.val].y))
 (hw : out.projection.links[e.val].weight≤H.c0*H.height C) :
 Relation.ReflTransGen (hierarchyChildLinkStep H out.links C) a b := by
 have hw' : out.projection.links[e.val].weight≤H.height C+H.height C := by
   rw [hc0] at hw
   linarith only [hw]
 obtain ⟨r,hr⟩ := out.projection.record_complete e C a b ha hb hne
   ((H.isAnc_iff_forest hex _ _).mp hs) ((H.isAnc_iff_forest hex _ _).mp ht) hw'
 have path := out.selected.connects_input r
 have hsrc : (out.projection.records[r.val]).source=a := congrArg HierarchyRankRecord.source hr
 have hdst : (out.projection.records[r.val]).target=b := congrArg HierarchyRankRecord.target hr
 change Relation.EqvGen out.selected.Edge (out.projection.records[r.val]).source (out.projection.records[r.val]).target at path
 rw [hsrc,hdst] at path
 exact out.selected_path hc0 C a b path ha

theorem original_step_path (hc0 : H.c0=2) (hex : H.IsExactAnc) (C a b : Fin H.K)
 (hstep : hierarchyChildLinkStep H H.links C a b) :
 Relation.ReflTransGen (hierarchyChildLinkStep H out.links C) a b := by
 by_cases he : a=b
 · subst b;exact .refl
 obtain ⟨ha,hb,link,hlink,hw,hor⟩ := hstep
 have hm : link∈out.projection.links.toList := by rw [out.projection.links_eq];exact hlink
 obtain ⟨i,hi,heq⟩ := List.getElem_of_mem hm
 let e : Fin out.projection.links.size := ⟨i,by simpa only [Array.length_toList] using hi⟩
 have hget : out.projection.links[e.val]=link := by simpa only [e,Array.getElem_toList] using heq
 have hw' : out.projection.links[e.val].weight≤H.c0*H.height C := hget ▸ hw
 rcases hor with ⟨hs,ht⟩|⟨hs,ht⟩
 · exact out.original_link_path hc0 hex e C a b ha hb he (hget ▸ hs) (hget ▸ ht) hw'
 · have hp := out.original_link_path hc0 hex e C b a hb ha (Ne.symm he) (hget ▸ hs) (hget ▸ ht) hw'
   exact rtc_symm (fun {_ _} h =>hierarchyChildLinkStep_symm out.links C _ _ h) hp

theorem children_connected (hc0 : H.c0=2) (hex : H.IsExactAnc)
 (C : Fin H.K) (hC : H.isInternal C=true) (a b : Fin H.K)
 (ha : H.parent a=some C) (hb : H.parent b=some C) :
 Relation.ReflTransGen (hierarchyChildLinkStep H out.links C) a b := by
 have path := H.children_connected C hC a b ha hb
 change Relation.ReflTransGen (hierarchyChildLinkStep H H.links C) a b at path
 clear ha hb hC
 induction path with
 | refl =>exact .refl
 | tail hprev hstep ih =>exact ih.trans (out.original_step_path hc0 hex C _ _ hstep)
end StoredHierarchyLinkPruning
end SSSP.Local
