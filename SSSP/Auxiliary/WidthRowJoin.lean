import SSSP.Primitives.PairKeyGrouping

/-! Linear scans inside bounded-key join groups. Returned values are row
pointers: neither cell arrays nor their numeric registers are copied. -/
set_option autoImplicit false
namespace SSSP.Auxiliary.WidthRowJoin
open SSSP.Model SSSP.Primitives
open scoped Classical

abbrev Entry (requests rows : ℕ) := Sum (Fin requests) (Fin rows)

/-- Find one retained row pointer by scanning a complete joint-key group. -/
def scanRow {R W : ℕ} : List (Entry R W) → Option (Fin W) → Comp (Option (Fin W))
  | [], found => Comp.pure found
  | entry::rest, found =>
      Comp.bind (Comp.emit .arrayRead entry) fun actual =>
        match actual with
        | .inl _ => Comp.bind (Comp.emit .branch false) fun _=>scanRow rest found
        | .inr row => Comp.bind (Comp.emit .branch true) fun _=>
            Comp.bind (Comp.emit .arrayWrite (some row)) fun next=>scanRow rest next

theorem scanRow_cost {R W : ℕ} (entries : List (Entry R W)) (found : Option (Fin W)) :
    (scanRow entries found).cost≤3*entries.length := by
  induction entries generalizing found with
  | nil=>simp [scanRow]
  | cons entry rest ih=>
      cases entry with
      | inl request=>
          simp only [scanRow,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
          have h:=ih found
          omega
      | inr row=>
          simp only [scanRow,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
          have h:=ih (some row)
          omega

theorem scanRow_member {R W : ℕ} (entries : List (Entry R W)) (found : Option (Fin W))
    (row : Fin W) (h : (scanRow entries found).val=some row) :
    found=some row ∨ .inr row∈entries := by
  induction entries generalizing found with
  | nil=>exact Or.inl h
  | cons entry rest ih=>
      cases entry with
      | inl request=>
          simp only [scanRow,Comp.bind_val',Comp.emit_val] at h
          exact (ih found h).imp_right (List.mem_cons_of_mem _)
      | inr w=>
          simp only [scanRow,Comp.bind_val',Comp.emit_val] at h
          rcases ih (some w) h with he|he
          · right;exact List.mem_cons.mpr (Or.inl (congrArg Sum.inr (Option.some.inj he).symm))
          · exact Or.inr (List.mem_cons_of_mem _ he)

theorem scanRow_present {R W : ℕ} (entries : List (Entry R W)) (found : Option (Fin W))
    (h : found.isSome=true ∨ ∃row,.inr row∈entries) :
    (scanRow entries found).val.isSome=true := by
  induction entries generalizing found with
  | nil=>simpa [scanRow] using h
  | cons entry rest ih=>
      cases entry with
      | inl request=>
          simp only [scanRow,Comp.bind_val',Comp.emit_val]
          apply ih
          rcases h with h|⟨row,hr⟩
          · exact Or.inl h
          · right;exact ⟨row,(List.mem_cons.mp hr).resolve_left (by simp)⟩
      | inr row=>
          simp only [scanRow,Comp.bind_val',Comp.emit_val]
          exact ih _ (Or.inl rfl)

/-- Scatter the same row pointer to every request in its group. -/
def scatterRow {R W : ℕ} (row : Option (Fin W)) :
    List (Entry R W) → (Fin R→Option (Fin W)) → Comp (Fin R→Option (Fin W))
  | [], out=>Comp.pure out
  | entry::rest,out=>Comp.bind (Comp.emit .arrayRead entry) fun actual=>
      match actual with
      | .inl request=>Comp.bind (Comp.emit .branch true) fun _=>
          Comp.bind (Comp.emit .arrayWrite (Function.update out request row)) fun next=>scatterRow row rest next
      | .inr _=>Comp.bind (Comp.emit .branch false) fun _=>scatterRow row rest out

theorem scatterRow_val {R W : ℕ} (row : Option (Fin W)) (entries : List (Entry R W))
    (out : Fin R→Option (Fin W)) (request : Fin R) :
    (scatterRow row entries out).val request = if .inl request∈entries then row else out request := by
  classical
  induction entries generalizing out with
  | nil=>simp [scatterRow]
  | cons entry rest ih=>
      cases entry with
      | inl r=>
          simp only [scatterRow,Comp.bind_val',Comp.emit_val,ih]
          by_cases he : request=r <;> by_cases hm : .inl request∈rest <;>
            simp [he,hm,Function.update_apply]
      | inr r=>simp [scatterRow,Comp.bind_val',Comp.emit_val,ih]

theorem scatterRow_cost {R W : ℕ} (row : Option (Fin W)) (entries : List (Entry R W))
    (out : Fin R→Option (Fin W)) : (scatterRow row entries out).cost≤3*entries.length := by
  induction entries generalizing out with
  | nil=>simp [scatterRow]
  | cons entry rest ih=>
      cases entry with
      | inl request=>
          simp only [scatterRow,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
          have h:=ih (Function.update out request row)
          omega
      | inr r=>
          simp only [scatterRow,Comp.bind_cost',Comp.emit_cost,Comp.emit_val,List.length_cons]
          have h:=ih out
          omega

def runGroups {R W : ℕ} :
    List (ℕ × List (Entry R W)) → (Fin R→Option (Fin W)) → Comp (Fin R→Option (Fin W))
  | [],out=>Comp.pure out
  | group::groups,out=>
      Comp.bind (scanRow group.2 none) fun row=>
      Comp.bind (scatterRow row group.2 out) fun next=>runGroups groups next

theorem runGroups_cost {R W : ℕ} (groups : List (ℕ × List (Entry R W)))
    (out : Fin R→Option (Fin W)) :
    (runGroups groups out).cost≤6*(groups.map fun group=>group.2.length).sum := by
  induction groups generalizing out with
  | nil=>simp [runGroups]
  | cons group groups ih=>
      have hr:=scanRow_cost group.2 none
      have hs:=scatterRow_cost (scanRow group.2 none).val group.2 out
      have ht:=ih (scatterRow (scanRow group.2 none).val group.2 out).val
      simp only [runGroups,Comp.bind_cost',Comp.bind_val',List.map_cons,List.sum_cons]
      omega

variable {R W k l : ℕ} (requestFirst : Fin R→Fin k) (requestSecond : Fin R→Fin l)
    (rowFirst : Fin W→Fin k) (rowSecond : Fin W→Fin l)

def firstKey : Entry R W→Fin k := Sum.elim requestFirst rowFirst
def secondKey : Entry R W→Fin l := Sum.elim requestSecond rowSecond

def Matches (request : Fin R) (row : Fin W) : Prop :=
  requestFirst request=rowFirst row ∧ requestSecond request=rowSecond row

/-- A group's row scan and scatter preserve matching of all assigned pointers. -/
theorem scatterGroup_valid (entries : List (Entry R W))
    (compatible : ∀request,.inl request∈entries→∀row,.inr row∈entries→
      Matches requestFirst requestSecond rowFirst rowSecond request row)
    (out : Fin R→Option (Fin W))
    (hout : ∀request row,out request=some row→Matches requestFirst requestSecond rowFirst rowSecond request row) :
    ∀request row,(scatterRow (scanRow entries none).val entries out).val request=some row→
      Matches requestFirst requestSecond rowFirst rowSecond request row := by
  intro request row h
  rw [scatterRow_val] at h
  by_cases hm : .inl request∈entries
  · rw [if_pos hm] at h
    have hr := (scanRow_member entries none row h).resolve_left (by simp)
    exact compatible request hm row hr
  · rw [if_neg hm] at h
    exact hout request row h

theorem runGroups_valid (groups : List (ℕ × List (Entry R W)))
    (compatible : ∀group∈groups,∀request,.inl request∈group.2→∀row,.inr row∈group.2→
      Matches requestFirst requestSecond rowFirst rowSecond request row)
    (out : Fin R→Option (Fin W))
    (hout : ∀request row,out request=some row→Matches requestFirst requestSecond rowFirst rowSecond request row) :
    ∀request row,(runGroups groups out).val request=some row→
      Matches requestFirst requestSecond rowFirst rowSecond request row := by
  induction groups generalizing out with
  | nil=>exact hout
  | cons group groups ih=>
      simp only [runGroups,Comp.bind_val']
      apply ih
      · intro g hg;exact compatible g (List.mem_cons_of_mem _ hg)
      · exact scatterGroup_valid requestFirst requestSecond rowFirst rowSecond group.2
          (compatible group List.mem_cons_self) out hout

theorem runGroups_present (groups : List (ℕ × List (Entry R W)))
    (covered : ∀group∈groups,∀request,.inl request∈group.2→∃row,.inr row∈group.2)
    (out : Fin R→Option (Fin W)) (request : Fin R)
    (hp : (∃group∈groups,.inl request∈group.2) ∨ (out request).isSome=true) :
    ((runGroups groups out).val request).isSome=true := by
  induction groups generalizing out with
  | nil=>simpa [runGroups] using hp
  | cons group groups ih=>
      simp only [runGroups,Comp.bind_val']
      apply ih (fun g hg=>covered g (List.mem_cons_of_mem _ hg))
      by_cases hm : .inl request∈group.2
      · right
        rw [scatterRow_val,if_pos hm]
        exact scanRow_present group.2 none (Or.inr (covered group List.mem_cons_self request hm))
      · rcases hp with ⟨g,hg,hr⟩|hp
        · left
          refine ⟨g,?_,hr⟩
          exact (List.mem_cons.mp hg).resolve_left (fun he=>hm (he ▸ hr))
        · right
          rwa [scatterRow_val,if_neg hm]

def copyEntries {R W : ℕ} : List (Entry R W)→Comp (List (Entry R W))
  | []=>Comp.pure []
  | entry::rest=>Comp.bind (Comp.emit .wordAdd entry) fun actual=>
      Comp.bind (copyEntries rest) fun tail=>Comp.emit .arrayWrite (actual::tail)

@[simp] theorem copyEntries_val {R W : ℕ} (entries : List (Entry R W)) :
    (copyEntries entries).val=entries := by
  induction entries with
  | nil=>rfl
  | cons entry rest ih=>simp only [copyEntries,Comp.bind_val',Comp.emit_val,ih]

@[simp] theorem copyEntries_cost {R W : ℕ} (entries : List (Entry R W)) :
    (copyEntries entries).cost=2*entries.length := by
  induction entries with
  | nil=>rfl
  | cons entry rest ih=>
      simp only [copyEntries,Comp.bind_cost',Comp.emit_cost,ih,List.length_cons]
      omega

def allEntries (R W : ℕ) : List (Entry R W) :=
  (List.finRange W).map Sum.inr ++ (List.finRange R).map Sum.inl

theorem allEntries_request (request : Fin R) : .inl request∈allEntries R W := by
  simp [allEntries]

theorem allEntries_row (row : Fin W) : .inr row∈allEntries R W := by
  simp [allEntries]

theorem allEntries_length : (allEntries R W).length=R+W := by
  simp [allEntries,Nat.add_comm]

noncomputable def groupedEntries := groupPairKeys (firstKey requestFirst rowFirst)
  (secondKey requestSecond rowSecond) (allEntries R W)

theorem groupedEntries_compatible
    (group : ℕ × List (Entry R W))
    (hg : group∈(groupedEntries requestFirst requestSecond rowFirst rowSecond).val)
    (request : Fin R) (hr : .inl request∈group.2) (row : Fin W) (hw : .inr row∈group.2) :
    Matches requestFirst requestSecond rowFirst rowSecond request row := by
  have h1:=groupPairKeys_code_of_mem (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
    (allEntries R W) group hg (.inl request) hr
  have h2:=groupPairKeys_code_of_mem (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
    (allEntries R W) group hg (.inr row) hw
  exact (pairKeyCode_eq_iff (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
    (Nat.clog 2 l) (Nat.le_pow_clog (by decide) l) (.inl request) (.inr row)).mp (h1.symm.trans h2)

theorem groupedEntries_covered
    (coverage : ∀request,∃row,Matches requestFirst requestSecond rowFirst rowSecond request row)
    (group : ℕ × List (Entry R W))
    (hg : group∈(groupedEntries requestFirst requestSecond rowFirst rowSecond).val)
    (request : Fin R) (hr : .inl request∈group.2) : ∃row,.inr row∈group.2 := by
  obtain ⟨row,hm⟩:=coverage request
  have hc:=groupPairKeys_code_of_mem (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
    (allEntries R W) group hg (.inl request) hr
  have hmembers:=groupPairKeys_members (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
    (allEntries R W) group hg (.inl request) hc
  refine ⟨row,?_⟩
  rw [hmembers]
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨allEntries_row row,by exact decide_eq_true hm.1.symm⟩,
    by exact decide_eq_true hm.2.symm⟩

theorem groupedEntries_request (request : Fin R) :
    ∃group∈(groupedEntries requestFirst requestSecond rowFirst rowSecond).val,.inl request∈group.2 := by
  have hs : .inl request∈(pairCountingSort (firstKey requestFirst rowFirst)
      (secondKey requestSecond rowSecond) (allEntries R W)).val :=
    (pairCountingSort_perm _ _ _).mem_iff.mpr (allEntries_request request)
  have hf : .inl request∈(groupedEntries requestFirst requestSecond rowFirst rowSecond).val.flatMap Prod.snd := by
    rw [groupedEntries,groupPairKeys_flatten]
    exact hs
  exact List.mem_flatMap.mp hf

structure RowLookup where
  pointer : Fin R→Option (Fin W)
  present : ∀request,(pointer request).isSome=true
  matching : ∀request row,pointer request=some row→
    Matches requestFirst requestSecond rowFirst rowSecond request row

/-- Bounded-key grouping, one row scan and one request scatter per group.
Coverage is a property of the supplied static tables; no row is chosen by a
semantic search or by real-valued addressing. -/
noncomputable def build
    (coverage : ∀request,∃row,Matches requestFirst requestSecond rowFirst rowSecond request row) :
    Comp (RowLookup requestFirst requestSecond rowFirst rowSecond) :=
  let copied:=copyEntries (allEntries R W)
  let grouped:=groupPairKeys (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond) copied.val
  have heq : grouped.val=(groupedEntries requestFirst requestSecond rowFirst rowSecond).val := by
    dsimp only [grouped,copied]
    rw [copyEntries_val]
    rfl
  let initial:=Comp.emitN .arrayWrite R (fun _ : Fin R=>(none : Option (Fin W)))
  let run:=runGroups grouped.val initial.val
  have hvalid : ∀request row,run.val request=some row→
      Matches requestFirst requestSecond rowFirst rowSecond request row := by
    apply runGroups_valid requestFirst requestSecond rowFirst rowSecond
    · rw [heq]
      exact groupedEntries_compatible requestFirst requestSecond rowFirst rowSecond
    · intro request row h;cases h
  have hpresent : ∀request,(run.val request).isSome=true := by
    intro request
    apply runGroups_present
    · rw [heq]
      exact groupedEntries_covered requestFirst requestSecond rowFirst rowSecond coverage
    · left
      rw [heq]
      exact groupedEntries_request requestFirst requestSecond rowFirst rowSecond request
  {val:=⟨run.val,hpresent,hvalid⟩,trace:=copied.trace++grouped.trace++initial.trace++run.trace}

theorem build_cost
    (coverage : ∀request,∃row,Matches requestFirst requestSecond rowFirst rowSecond request row) :
    (build requestFirst requestSecond rowFirst rowSecond coverage).cost ≤
      40*(R+W)+7*(k+l)+8*Nat.clog 2 l+5 := by
  let grouped:=groupedEntries requestFirst requestSecond rowFirst rowSecond
  have hg:=groupPairKeys_cost (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
    (allEntries R W)
  rw [allEntries_length] at hg
  have hr:=runGroups_cost grouped.val (fun _=>(none : Option (Fin W)))
  have hlength:=congrArg List.length (groupPairKeys_flatten (firstKey requestFirst rowFirst)
    (secondKey requestSecond rowSecond) (allEntries R W))
  rw [(pairCountingSort_perm _ _ _).length_eq,allEntries_length] at hlength
  have hsum : (grouped.val.map fun group=>group.2.length).sum=R+W := by
    change ((groupPairKeys (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
      (allEntries R W)).val.map fun group=>group.2.length).sum=R+W
    simpa only [List.length_flatMap,List.map_map,Function.comp_def] using hlength
  rw [hsum] at hr
  unfold build
  simp only [Comp.cost,List.length_append]
  change (copyEntries (allEntries R W)).cost+
    (groupPairKeys (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
      (copyEntries (allEntries R W)).val).cost+
    (Comp.emitN .arrayWrite R (fun _ : Fin R=>(none : Option (Fin W)))).cost+
    (runGroups (groupPairKeys (firstKey requestFirst rowFirst) (secondKey requestSecond rowSecond)
      (copyEntries (allEntries R W)).val).val (fun _=>(none : Option (Fin W)))).cost≤_
  rw [copyEntries_val,copyEntries_cost,allEntries_length,Comp.emitN_cost]
  change 2*(R+W)+grouped.cost+R+(runGroups grouped.val (fun _=>(none : Option (Fin W)))).cost≤_
  change grouped.cost≤27*(R+W)+7*(k+l)+8*Nat.clog 2 l+5 at hg
  omega

def RowLookup.get (lookup : RowLookup requestFirst requestSecond rowFirst rowSecond) (request : Fin R) : Fin W :=
  (lookup.pointer request).get (lookup.present request)

theorem RowLookup.get_matches (lookup : RowLookup requestFirst requestSecond rowFirst rowSecond) (request : Fin R) :
    Matches requestFirst requestSecond rowFirst rowSecond request (lookup.get requestFirst requestSecond rowFirst rowSecond request) := by
  apply lookup.matching request
  exact (Option.some_get (lookup.present request)).symm

end SSSP.Auxiliary.WidthRowJoin
