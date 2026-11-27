import SSSP.Local.BlockAlignmentConstruction

/-! Scatter the returned grouped alignment flags into a dense per-block bit
array. Only positive flags write; the algorithm visits each returned row once. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives

 def markAlignmentFlags {blocks : ℕ} :
    List (Fin blocks×Bool) →(Fin blocks→Bool) →Comp (Fin blocks→Bool)
  | [],out =>Comp.pure out
  | (B,active)::rest,out =>
    Comp.bind (Comp.emit .arrayRead active) fun active =>
    Comp.bind (Comp.emit .branch active) fun take =>
      if take then
        Comp.bind (Comp.emit .arrayRead B) fun block =>
        Comp.bind (Comp.emit .arrayWrite (Function.update out block true))
          (markAlignmentFlags rest)
      else markAlignmentFlags rest out

 theorem markAlignmentFlags_val {blocks : ℕ} (flags : List (Fin blocks×Bool))
    (out : Fin blocks→Bool) (B : Fin blocks) :
    (markAlignmentFlags flags out).val B=true ↔out B=true ∨(B,true)∈flags := by
  induction flags generalizing out with
  | nil =>simp [markAlignmentFlags]
  | cons entry rest ih =>
    rcases entry with ⟨C,active⟩
    cases active <;>
      simp only [markAlignmentFlags,Comp.bind_val',Comp.emit_val,Bool.false_eq_true,
        ite_false,ite_true,ih,List.mem_cons,Prod.mk.injEq,Bool.true_eq_false,and_false]
    · tauto
    · by_cases he : B=C
      · subst C;simp
      · simp [he]

 theorem markAlignmentFlags_cost {blocks : ℕ} (flags : List (Fin blocks×Bool))
    (out : Fin blocks→Bool) : (markAlignmentFlags flags out).cost≤4*flags.length := by
  induction flags generalizing out with
  | nil =>rfl
  | cons entry rest ih =>
    rcases entry with ⟨B,active⟩
    cases active <;>
      simp only [markAlignmentFlags,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons]
    · have h:=ih out;omega
    · have h:=ih (Function.update out B true);omega

 def scatterAlignmentKeys {keys blocks : ℕ} (flags : Fin keys→List (Fin blocks×Bool)) :
    List (Fin keys) →(Fin blocks→Bool) →Comp (Fin blocks→Bool)
  | [],out =>Comp.pure out
  | key::rest,out =>Comp.bind (Comp.emit .arrayRead (flags key)) fun rows =>
      Comp.bind (markAlignmentFlags rows out) (scatterAlignmentKeys flags rest)

 theorem scatterAlignmentKeys_val {keys blocks : ℕ} (flags : Fin keys→List (Fin blocks×Bool))
    (todo : List (Fin keys)) (out : Fin blocks→Bool) (B : Fin blocks) :
    (scatterAlignmentKeys flags todo out).val B=true ↔
      out B=true ∨∃key∈todo,(B,true)∈flags key := by
  induction todo generalizing out with
  | nil =>simp [scatterAlignmentKeys]
  | cons key rest ih =>
    simp only [scatterAlignmentKeys,Comp.bind_val',Comp.emit_val,ih,markAlignmentFlags_val,List.mem_cons]
    constructor
    · rintro (h|h)
      · rcases h with h|h
        · exact Or.inl h
        · exact Or.inr ⟨key,Or.inl rfl,h⟩
      · obtain ⟨other,ho,hf⟩:=h
        exact Or.inr ⟨other,Or.inr ho,hf⟩
    · rintro (h|⟨other,ho,hf⟩)
      · exact Or.inl (Or.inl h)
      · rcases ho with rfl|ho
        · exact Or.inl (Or.inr hf)
        · exact Or.inr ⟨other,ho,hf⟩

 theorem scatterAlignmentKeys_cost {keys blocks : ℕ} (flags : Fin keys→List (Fin blocks×Bool))
    (todo : List (Fin keys)) (out : Fin blocks→Bool) :
    (scatterAlignmentKeys flags todo out).cost≤todo.length+4*(todo.map (fun key =>(flags key).length)).sum := by
  induction todo generalizing out with
  | nil =>rfl
  | cons key rest ih =>
    have hh:=markAlignmentFlags_cost (flags key) out
    have ht:=ih (markAlignmentFlags (flags key) out).val
    simp only [scatterAlignmentKeys,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,
      List.length_cons,List.map_cons,List.sum_cons]
    omega

 def buildStoredAlignmentMask {states edges keys blocks : ℕ} {N : ℕ}
    {names : Fin blocks→Option (NamedAttachmentRecord states edges keys)}
    {values : Fin keys→ℝ} {scales : Fin blocks→ℝ}
    (alignment : ComputedBlockAlignment N names values scales) :
    Comp {mask : Fin blocks→Bool //∀B,mask B=true ↔∃key,(B,true)∈alignment.flags key} :=
  let initial:=Comp.emitN .arrayWrite blocks (fun _ : Fin blocks=>false)
  let run:=scatterAlignmentKeys alignment.flags (List.finRange keys) initial.val
  { val:=⟨run.val,by
      intro B
      rw [scatterAlignmentKeys_val]
      simp only [initial,Comp.emitN_val,Bool.false_eq_true,false_or,List.mem_finRange,true_and]⟩
    trace:=initial.trace++run.trace }

 theorem buildStoredAlignmentMask_cost {states edges keys blocks : ℕ} {N : ℕ}
    {names : Fin blocks→Option (NamedAttachmentRecord states edges keys)}
    {values : Fin keys→ℝ} {scales : Fin blocks→ℝ}
    (alignment : ComputedBlockAlignment N names values scales) :
    (buildStoredAlignmentMask alignment).cost≤5*blocks+keys := by
  have hs:=scatterAlignmentKeys_cost alignment.flags (List.finRange keys) (fun _=>false)
  rw [List.length_finRange] at hs
  have hb:=alignment.size
  unfold buildStoredAlignmentMask
  simp only [Comp.cost,List.length_append,Comp.emitN,List.length_replicate]
  change blocks+(scatterAlignmentKeys alignment.flags (List.finRange keys) (fun _=>false)).cost≤_
  change (scatterAlignmentKeys alignment.flags (List.finRange keys) (fun _=>false)).cost≤_ at hs
  omega

end SSSP.Local
