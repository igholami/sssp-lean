import SSSP.Local.BlockAlignmentGroups
import SSSP.Local.GroupedAlignmentCost
import SSSP.Model.Asymptotics

/-! Full retained-name grouping and median-pruned alignment. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
open scoped Classical

structure ComputedBlockAlignment {states edges keys blocks : ℕ} (N : ℕ)
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys))
    (keyValues : Fin keys →ℝ) (scales : Fin blocks →ℝ) where
  groups : BlockAlignmentGroups names scales
  flags : Fin keys →List (Fin blocks×Bool)
  named : ∀key B flag,(B,flag)∈flags key →
    (names B).map (fun attachment =>attachment.2.1)=some key
  selected : ∀key B,(B,true)∈flags key →keyValues key≤(N : ℝ)^10*scales B
  complete : ∀key B,(names B).map (fun attachment =>attachment.2.1)=some key →
    keyValues key≤(N : ℝ)^10*scales B →(B,true)∈flags key
  size : ((List.finRange keys).map (fun key =>(flags key).length)).sum≤blocks

noncomputable def computeBlockAlignment {states edges keys blocks : ℕ} (N : ℕ)
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys))
    (keyValues : Fin keys →ℝ) (scales : Fin blocks →ℝ) :
    Comp (ComputedBlockAlignment N names keyValues scales) := by
  let groups:=buildBlockAlignmentGroups names scales
  let flags:=buildGroupedAlignment N keyValues groups.val.groups
  have hlen : ∀key,((flags.val key).val).length=(groups.val.groups key).length :=by
    intro key
    have hp:=(flags.val key).property.1.length_eq
    simpa only [List.length_map] using hp
  exact {
    val := {
      groups:=groups.val
      flags:=fun key =>(flags.val key).val
      named:=by
        intro key B flag hm
        obtain ⟨record,hr,hid,_⟩:=(flags.val key).property.2.2 B flag hm
        have hs:=(groups.val.mem key record.1 record.2).mp hr
        rw [hid] at hs
        exact hs.1
      selected:=by
        intro key B hm
        obtain ⟨record,hr,hid,hflag⟩:=(flags.val key).property.2.2 B true hm
        have hs:=(groups.val.mem key record.1 record.2).mp hr
        have hb : keyValues key≤(N : ℝ)^10*record.1 :=by
          by_contra hn
          simp [hn] at hflag
        rwa [hs.2,hid] at hb
      complete:=by
        intro key B hname hvalue
        have hr : (scales B,B)∈groups.val.groups key :=(groups.val.mem _ _ _).mpr ⟨hname,rfl⟩
        have hm:=(flags.val key).property.2.1 (scales B,B) hr
        simpa only [decide_eq_true hvalue] using hm
      size:=by
        have hs:=groups.val.size
        simpa only [hlen] using hs }
    trace:=groups.trace++flags.trace }

 theorem computeBlockAlignment_cost {states edges keys blocks : ℕ} (N : ℕ)
    (names : Fin blocks →Option (NamedAttachmentRecord states edges keys))
    (keyValues : Fin keys →ℝ) (scales : Fin blocks →ℝ) :
    (computeBlockAlignment N names keyValues scales).cost≤1122*blocks+
      ((Nat.log 2 blocks+1)*(100*(Nat.log 2 N+1)+73)+11)*keys := by
  let groups:=buildBlockAlignmentGroups names scales
  let flags:=buildGroupedAlignment N keyValues groups.val.groups
  have hg:=buildBlockAlignmentGroups_cost names scales
  have hf:=buildGroupedAlignment_cost N keyValues groups.val.groups blocks groups.val.max_size groups.val.size
  change groups.cost≤_ at hg
  change flags.cost≤_ at hf
  unfold computeBlockAlignment
  simp only [Comp.cost,List.length_append]
  change groups.cost+flags.cost≤_
  nlinarith

 theorem blockAlignmentWork_local_linear (N blocks keys : ℕ)
    (hlarge : 2*(L N)^4<N) (hb : blocks≤4*N) (hk : keys≤4*(1+N/(L N)^4)) :
    1122*blocks+((Nat.log 2 blocks+1)*(100*(Nat.log 2 N+1)+73)+11)*keys≤14000*N := by
  have hL:=L_ge_one N
  have hLsq : 1≤(L N)^2 :=one_le_pow₀ hL
  have hLfour : (L N)^2≤(L N)^4 :=by nlinarith
  have hLN : (L N)^2≤N :=by omega
  have hnPow : N≤2^(L N) :=le_trans (by omega : N≤N+2) (Nat.le_pow_clog (by decide) (N+2))
  have hbPow : blocks≤2^(L N+2) :=by
    calc blocks≤4*N :=hb
         _ ≤4*2^(L N) :=Nat.mul_le_mul_left 4 hnPow
         _ =2^(L N+2) :=by rw [pow_add];norm_num;ring
  have hlogB : Nat.log 2 blocks+1≤4*L N :=by
    have h1:=Nat.log_le_clog 2 blocks
    have h2 : Nat.clog 2 blocks≤L N+2 :=Nat.clog_le_of_le_pow hbPow
    omega
  have hlogN : Nat.log 2 N≤L N :=(Nat.log_le_clog 2 N).trans (Nat.clog_mono_right 2 (by omega))
  have hcharge : 100*(Nat.log 2 N+1)+73≤273*L N :=by omega
  have hproduct:=Nat.mul_le_mul hlogB hcharge
  have hcoeff : (Nat.log 2 blocks+1)*(100*(Nat.log 2 N+1)+73)+11≤1110*(L N)^2 :=by nlinarith
  have hquot : N/(L N)^4*(L N)^2≤N :=
    (Nat.mul_le_mul_left (N/(L N)^4) hLfour).trans (Nat.div_mul_le_self N ((L N)^4))
  have hkeyprod : keys*(L N)^2≤8*N :=by
    have hm:=Nat.mul_le_mul_right ((L N)^2) hk
    nlinarith
  have hwork:=Nat.mul_le_mul_right keys hcoeff
  nlinarith

end SSSP.Local
