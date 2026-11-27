import SSSP.Auxiliary.OwnerFamilyUpper
import SSSP.Auxiliary.OwnerRegistrationSemantics
set_option autoImplicit false
namespace SSSP.Auxiliary
open SSSP.Model SSSP.Primitives SSSP.Local SSSP.Routing SSSP.Evaluation
variable {G : PosGraph} {T : SpanningTree G.toMultigraph} {b : ℕ}
  (D : OwnerDecomp G T b) (cert : RouteCertificate (projectedPivotGraph D)) (hmst : T.IsMST)

/-- The two genuine neighbor posts install finite bounds at the new runs'
boundary positions. Subsequent posts only decrease those stored keys. -/
theorem ownerRegisterAtom_boundary_keys (I : OwnerSchedulerIndex D cert hmst)
    (f : Fin I.F) (right z : ℝ) (lo hi : ℕ) (pos : Fin (I.familySize f))
    (st : OwnerSchedulerState D cert hmst I) (hready : OwnerStorageReady D cert hmst I st)
    (hstruct : OwnerLocalStructural D cert hmst I st)
    (hu : OwnerUnregisteredUnopened D cert hmst I st) :
    let out := (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2
    (∀ hl : lo < pos.val,
      st.registered (I.familyOrder f ⟨pos.val - 1,by omega⟩) = false →
      out.familyKeys f ⟨pos.val - 1,by omega⟩ ≤
        (max right (z + I.diameter (I.familyOrder f pos) + I.gap f (pos.val - 1)) : WithTop ℝ)) ∧
    (∀ hr : pos.val < hi ∧ pos.val + 1 < I.familySize f,
      st.registered (I.familyOrder f ⟨pos.val + 1,hr.2⟩) = false →
      out.familyKeys f ⟨pos.val + 1,hr.2⟩ ≤
        (max right (z + I.diameter (I.familyOrder f pos) + I.gap f pos.val) : WithTop ℝ)) := by
  classical
  let a := I.familyOrder f pos
  let st1 : OwnerSchedulerState D cert hmst I :=
    {st with registered := Function.update st.registered a true
             deadline := Function.update st.deadline a ((z + I.diameter a : ℝ) : WithTop ℝ)}
  have hready1 : OwnerStorageReady D cert hmst I st1 := ⟨hready.local_present,hready.family_present⟩
  have hstruct1 : OwnerLocalStructural D cert hmst I st1 := hstruct
  have hu1 : OwnerUnregisteredUnopened D cert hmst I st1 := by
    intro b hb s hs X
    have hba : b ≠ a := by intro he; subst b; simp [st1] at hb
    exact hu b (by simpa only [st1,Function.update_of_ne hba] using hb) s hs X
  obtain ⟨sfm,hsfm⟩ := hready.family_present f
  let sfm1 := (if lo < pos.val then splitFindminSFM.split sfm pos else Comp.pure sfm).val
  let sfm2 := (if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
    splitFindminSFM.split sfm1 ⟨pos.val + 1,h.2⟩ else Comp.pure sfm1).val
  let st2 : OwnerSchedulerState D cert hmst I :=
    {st1 with familySFM := Function.update st1.familySFM f (some sfm2)}
  have hready2 := ownerStorageReady_family_update D cert hmst I st1 hready1 f sfm2
  have hstruct2 : OwnerLocalStructural D cert hmst I st2 := hstruct1
  have hu2 : OwnerUnregisteredUnopened D cert hmst I st2 := hu1
  let leftStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if h : lo < pos.val then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val - 1,by omega⟩))
        (max right (z + I.diameter a + I.gap f (pos.val - 1))) s
    else Comp.pure s
  let rightStep : OwnerSchedulerState D cert hmst I → Comp (OwnerSchedulerState D cert hmst I) := fun s =>
    if h : pos.val < hi ∧ pos.val + 1 < I.familySize f then
      ownerPostPending D cert hmst I (I.rep (I.familyOrder f ⟨pos.val + 1,h.2⟩))
        (max right (z + I.diameter a + I.gap f pos.val)) s
    else Comp.pure s
  have hleftStorage : OwnerStorageReady D cert hmst I (leftStep st2).val := by
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_storageReady D cert hmst I _ _ st2 hready2
    · exact hready2
  have hleftStruct : OwnerLocalStructural D cert hmst I (leftStep st2).val := by
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_localStructural D cert hmst I _ _ st2 hstruct2
    · exact hstruct2
  have hleftUnopened : OwnerUnregisteredUnopened D cert hmst I (leftStep st2).val := by
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_unregisteredUnopened D cert hmst I _ _ st2 hu2
    · exact hu2
  have hleftReg : (leftStep st2).val.registered = st2.registered := by
    dsimp only [leftStep]
    split_ifs
    · exact ownerPostPending_registered D cert hmst I _ _ st2
    · rfl
  have hrightMono : (rightStep (leftStep st2).val).val.familyKeys ≤ (leftStep st2).val.familyKeys := by
    dsimp only [rightStep]
    split_ifs
    · exact ownerPostPending_familyKeys_mono D cert hmst I _ _ _
    · exact le_refl _
  have heq : (ownerRegisterAtom D cert hmst I f right z lo hi pos st).val.2 =
      (rightStep (leftStep st2).val).val := by
    simp only [ownerRegisterAtom,Comp.bind_val',Comp.emitN_val,Comp.emit_val,Comp.realAdd_val,
      Comp.realMax_val,Comp.pure_val,st1,st2,sfm1,sfm2,a,leftStep,rightStep,hsfm]
    split_ifs <;> simp_all only [Comp.bind_val',Comp.realAdd_val,Comp.realMax_val,Comp.pure_val]
  dsimp only
  rw [heq]
  constructor
  · intro hl hreg
    let p : Fin (I.familySize f) := ⟨pos.val - 1,by omega⟩
    have hne : I.familyOrder f p ≠ a := by
      intro he
      have hpos := congrArg Fin.val (I.familyOrder_inj f he)
      dsimp only [p] at hpos
      omega
    have hreg2 : st2.registered (I.familyOrder f p) = false := by
      change Function.update st.registered a true (I.familyOrder f p) = false
      rw [Function.update_of_ne hne]
      exact hreg
    have hb := ownerPostPending_repKey_le_offer D cert hmst I (I.familyOrder f p)
      (max right (z + I.diameter a + I.gap f (pos.val - 1))) st2 hready2 hstruct2 hu2 hreg2
    rw [ownerFamily_key_order] at hb
    have hleft : (leftStep st2).val.familyKeys f p ≤
        (max right (z + I.diameter a + I.gap f (pos.val - 1)) : WithTop ℝ) := by
      simpa only [leftStep,dif_pos hl,p,a,WithTop.coe_max,WithTop.coe_add] using hb
    exact (hrightMono f p).trans hleft
  · intro hr hreg
    let p : Fin (I.familySize f) := ⟨pos.val + 1,hr.2⟩
    have hne : I.familyOrder f p ≠ a := by
      intro he
      have hpos := congrArg Fin.val (I.familyOrder_inj f he)
      dsimp only [p] at hpos
      omega
    have hreg2 : st2.registered (I.familyOrder f p) = false := by
      change Function.update st.registered a true (I.familyOrder f p) = false
      rw [Function.update_of_ne hne]
      exact hreg
    have hreg3 : (leftStep st2).val.registered (I.familyOrder f p) = false := by
      rw [hleftReg]
      exact hreg2
    have hb := ownerPostPending_repKey_le_offer D cert hmst I (I.familyOrder f p)
      (max right (z + I.diameter a + I.gap f pos.val)) (leftStep st2).val
      hleftStorage hleftStruct hleftUnopened hreg3
    rw [ownerFamily_key_order] at hb
    simpa only [rightStep,dif_pos hr,p,a,WithTop.coe_max,WithTop.coe_add] using hb
end SSSP.Auxiliary
