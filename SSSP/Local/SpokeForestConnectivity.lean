import SSSP.Local.SpokeSelectedForest

/-! Original input edges have paths consisting solely of selected original
edge IDs. Weight-two spokes cannot occur in weight-one MST replacement paths. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical
variable {n m : ℕ} {src dst : Fin m→Fin n}
namespace SpokeSelectedForest
variable (data : SpokeSelectedForest src dst)

def Edge (u v : Fin n) : Prop := ∃e∈data.ids,src e=u ∧dst e=v

theorem isMST : data.selection.tree.IsMST := by
 rw [data.selection.tree_eq]
 exact buildMST_isMST _ (buildSpokeCompletionGraph_connected src dst) (Nat.succ_pos n)

theorem connects_input (e : Fin m) : Relation.EqvGen data.Edge (src e) (dst e) := by
 let G := (buildSpokeCompletionGraph src dst).val
 let T := data.selection.tree
 let a := src e
 let project : Fin (n+1)→Fin n := fun z =>if hz : z.val<n then ⟨z.val,hz⟩ else a
 have hproject : ∀z : Fin n,project z.castSucc=z := by
   intro z
   apply Fin.ext
   simp [project,z.isLt]
 have lift : ∀x y,selectedTreeThresholdStep T 1 x y →Relation.EqvGen data.Edge (project x) (project y) := by
   intro x y hstep
   obtain ⟨j,hj,hxy,hw⟩ := hstep
   have hlt : j.val<m := by
     change spokeWeight (n:=n) (m:=m) j≤1 at hw
     by_contra hn
     simp only [spokeWeight,hn,ite_false] at hw
     norm_num at hw
   let original : Fin m := ⟨j.val,hlt⟩
   have heq : Fin.castAdd n original=j := Fin.ext rfl
   have hmem : original∈data.ids := (data.member original).mpr (heq.symm ▸ hj)
   have hu : G.u j=(src original).castSucc := by
     change spokeSource src j=(src original).castSucc
     simp only [spokeSource,hlt,dif_pos]
     rfl
   have hv : G.v j=(dst original).castSucc := by
     change spokeTarget dst j=(dst original).castSucc
     simp only [spokeTarget,hlt,dif_pos]
     rfl
   have hrel : Relation.EqvGen data.Edge (src original) (dst original) := .rel _ _ ⟨original,hmem,rfl,rfl⟩
   rcases hxy with ⟨hs,ht⟩|⟨hs,ht⟩
   · have hs' : project x=src original := (congrArg project (hu.symm.trans hs).symm).trans (hproject _)
     have ht' : project y=dst original := (congrArg project (hv.symm.trans ht).symm).trans (hproject _)
     exact hs'.symm ▸ ht'.symm ▸ hrel
   · have hs' : project y=src original := (congrArg project (hu.symm.trans hs).symm).trans (hproject _)
     have ht' : project x=dst original := (congrArg project (hv.symm.trans ht).symm).trans (hproject _)
     exact ht'.symm ▸ hs'.symm ▸ hrel.symm
 have hedge : G.EdgeStep (src e).castSucc (dst e).castSucc (Fin.castAdd n e) := by
   apply Or.inl
   constructor
   · change spokeSource src (Fin.castAdd n e)=(src e).castSucc
     simp [spokeSource,e.isLt]
   · change spokeTarget dst (Fin.castAdd n e)=(dst e).castSucc
     simp [spokeTarget,e.isLt]
 have hw : G.w (Fin.castAdd n e)≤1 := by
   change spokeWeight (n:=n) (m:=m) (Fin.castAdd n e)≤1
   simp [spokeWeight,e.isLt]
 have path := mst_thresholdConnected_of_edge T data.isMST 1 (Fin.castAdd n e) hedge hw
 have image : ∀{x y},Relation.ReflTransGen (selectedTreeThresholdStep T 1) x y →
   Relation.EqvGen data.Edge (project x) (project y) := by
   intro x y hp
   induction hp with
   | refl =>exact .refl _
   | tail hprev hstep ih =>exact .trans _ _ _ ih (lift _ _ hstep)
 simpa only [hproject] using image path
end SpokeSelectedForest
end SSSP.Local
