import SSSP.Local.LocalJoinEvents

/-! Exact threshold relation of the emitted local join-event array. -/
set_option autoImplicit false
namespace SSSP.Local
open SSSP.Model SSSP.Primitives SSSP.Outer RadialParams
open scoped Classical
variable (G : PosGraph) (T : SpanningTree G.toMultigraph)
  (D : OwnerDecomp (reducedGraph G T) (reducedSpanningTree G T) (localB G.n))

def StoredJoinEdge {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (records : List (LocalJoinRecord k)) (leW : ℝ → Prop)
    (a b : JoinVertex G T D) : Prop :=
  ∃ w, ((index a,index b,w) ∈ records ∨ (index b,index a,w) ∈ records) ∧ leW w

def ThetaJoinEdge (leW : ℝ → Prop) : JoinVertex G T D → JoinVertex G T D → Prop
  | .inl z,.inr p | .inr p,.inl z =>
      D.owner ((localRadialParams G T D).statePhys z) = p.val ∧
        ∃ th : ℝ, theta (localRadialParams G T D) z = (th : WithTop ℝ) ∧ leW th
  | _,_ => False

def CorridorJoinEdge (leW : ℝ → Prop) : JoinVertex G T D → JoinVertex G T D → Prop
  | .inr p,.inr q => CorridorStep D leW p.val q.val
  | _,_ => False

def TreeJoinEdge (leW : ℝ → Prop) : JoinVertex G T D → JoinVertex G T D → Prop
  | .inl x,.inl y => ∃ w, IsBlockMSTEdge (localRadialParams G T D) x y w ∧ leW w
  | _,_ => False

theorem thetaStoredJoinEdge_iff {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (ht : ∀ z, threshold z = theta (localRadialParams G T D) z)
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀ z, z ∈ states)
    (leW : ℝ → Prop) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D index (buildThetaJoinRecords G T D index threshold states).val leW a b ↔
      ThetaJoinEdge G T D leW a b := by
  constructor
  · rintro ⟨w,(hm | hm),hle⟩
    · obtain ⟨z,_,hv,ha,hb⟩ := (thetaJoinRecord_mem G T D index threshold states _ _ _).mp hm
      have ha := index.injective ha
      have hb := index.injective hb
      subst a; subst b
      exact ⟨rfl,w,(ht z).symm ▸ hv,hle⟩
    · obtain ⟨z,_,hv,hb,ha⟩ := (thetaJoinRecord_mem G T D index threshold states _ _ _).mp hm
      have ha := index.injective ha
      have hb := index.injective hb
      subst a; subst b
      exact ⟨rfl,w,(ht z).symm ▸ hv,hle⟩
  · intro h
    cases a with
    | inl x =>
      cases b with
      | inl y => exact False.elim h
      | inr p =>
        obtain ⟨ho,w,hw,hle⟩ := h
        have hp : p = localOwnerPivot G T D x := Subtype.ext ho.symm
        subst p
        exact ⟨w,Or.inl ((thetaJoinRecord_mem G T D index threshold states _ _ _).mpr
          ⟨x,hs x,(ht x) ▸ hw,rfl,rfl⟩),hle⟩
    | inr p =>
      cases b with
      | inr q => exact False.elim h
      | inl x =>
        obtain ⟨ho,w,hw,hle⟩ := h
        have hp : p = localOwnerPivot G T D x := Subtype.ext ho.symm
        subst p
        exact ⟨w,Or.inr ((thetaJoinRecord_mem G T D index threshold states _ _ _).mpr
          ⟨x,hs x,(ht x) ▸ hw,rfl,rfl⟩),hle⟩

theorem corridorStoredJoinEdge_iff {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀ e, e ∈ cuts ↔ e ∈ D.cutEdges)
    (leW : ℝ → Prop) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D index (buildCorridorJoinRecords G T D index cuts).val leW a b ↔
      CorridorJoinEdge G T D leW a b := by
  unfold StoredJoinEdge
  simp only [buildCorridorJoinRecords_val,List.mem_map,corridorJoinRecord,
    Prod.mk.injEq,index.injective.eq_iff]
  cases a <;> cases b <;>
    simp only [Sum.inr.injEq,Sum.inr_ne_inl,Sum.inl_ne_inr,CorridorJoinEdge,
      Subtype.ext_iff,CorridorStep] <;>
    try simp only [false_and,and_false,exists_false,or_false,false_or] 
  simp only [hc]
  constructor
  · rintro ⟨w,(⟨e,he,hu,hv,hw⟩ | ⟨e,he,hu,hv,hw⟩),hle⟩
    · exact ⟨e,he,hw ▸ hle,Or.inl ⟨hu,hv⟩⟩
    · exact ⟨e,he,hw ▸ hle,Or.inr ⟨hu,hv⟩⟩
  · rintro ⟨e,he,hle,(⟨hu,hv⟩ | ⟨hu,hv⟩)⟩
    · exact ⟨_,Or.inl ⟨e,he,hu,hv,rfl⟩,hle⟩
    · exact ⟨_,Or.inr ⟨e,he,hu,hv,rfl⟩,hle⟩

theorem treeJoinRecord_mem {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (a b : Fin k) (w : ℝ) :
    (a,b,w) ∈ (buildTreeJoinRecords G T D index trees).val ↔
      ∃ x y, (x,y,w) ∈ trees ∧ a = index (.inl x) ∧ b = index (.inl y) := by
  rw [buildTreeJoinRecords_val,List.mem_map]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x,y,t⟩,he,ha,hb,hw⟩
    exact ⟨x,y,hw ▸ he,ha.symm,hb.symm⟩
  · rintro ⟨x,y,he,ha,hb⟩
    exact ⟨(x,y,w),he,by simp [ha,hb]⟩

theorem treeStoredJoinEdge_iff {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (htree : ∀ x y w, IsBlockMSTEdge (localRadialParams G T D) x y w ↔
      (x,y,w) ∈ trees ∨ (y,x,w) ∈ trees)
    (leW : ℝ → Prop) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D index (buildTreeJoinRecords G T D index trees).val leW a b ↔
      TreeJoinEdge G T D leW a b := by
  constructor
  · rintro ⟨w,(hm | hm),hle⟩
    · obtain ⟨x,y,he,ha,hb⟩ := (treeJoinRecord_mem G T D index trees _ _ _).mp hm
      have ha := index.injective ha
      have hb := index.injective hb
      subst a; subst b
      exact ⟨w,(htree x y w).mpr (Or.inl he),hle⟩
    · obtain ⟨x,y,he,hb,ha⟩ := (treeJoinRecord_mem G T D index trees _ _ _).mp hm
      have ha := index.injective ha
      have hb := index.injective hb
      subst a; subst b
      exact ⟨w,(htree y x w).mpr (Or.inr he),hle⟩
  · intro h
    cases a with
    | inl x =>
      cases b with
      | inr p => exact False.elim h
      | inl y =>
        obtain ⟨w,he,hle⟩ := h
        rcases (htree x y w).mp he with he | he
        · exact ⟨w,Or.inl ((treeJoinRecord_mem G T D index trees _ _ _).mpr ⟨x,y,he,rfl,rfl⟩),hle⟩
        · exact ⟨w,Or.inr ((treeJoinRecord_mem G T D index trees _ _ _).mpr ⟨y,x,he,rfl,rfl⟩),hle⟩
    | inr p => cases b <;> exact False.elim h

 theorem storedJoinEdge_append {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (xs ys : List (LocalJoinRecord k)) (leW : ℝ → Prop) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D index (xs ++ ys) leW a b ↔
      StoredJoinEdge G T D index xs leW a b ∨ StoredJoinEdge G T D index ys leW a b := by
  simp only [StoredJoinEdge,List.mem_append]
  constructor
  · rintro ⟨w,((h|h)|(h|h)),hle⟩
    · exact Or.inl ⟨w,Or.inl h,hle⟩
    · exact Or.inr ⟨w,Or.inl h,hle⟩
    · exact Or.inl ⟨w,Or.inr h,hle⟩
    · exact Or.inr ⟨w,Or.inr h,hle⟩
  · rintro (⟨w,(h|h),hle⟩|⟨w,(h|h),hle⟩)
    · exact ⟨w,Or.inl (Or.inl h),hle⟩
    · exact ⟨w,Or.inr (Or.inl h),hle⟩
    · exact ⟨w,Or.inl (Or.inr h),hle⟩
    · exact ⟨w,Or.inr (Or.inr h),hle⟩

theorem localJoinRecords_exact {k : ℕ} (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (ht : ∀ z, threshold z = theta (localRadialParams G T D) z)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (htree : ∀ x y w, IsBlockMSTEdge (localRadialParams G T D) x y w ↔
      (x,y,w) ∈ trees ∨ (y,x,w) ∈ trees)
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀ z, z ∈ states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀ e, e ∈ cuts ↔ e ∈ D.cutEdges)
    (leW : ℝ → Prop) (a b : JoinVertex G T D) :
    StoredJoinEdge G T D index (buildLocalJoinRecords G T D index threshold trees states cuts).val leW a b ↔
      JoinEdge G T D leW a b := by
  rw [buildLocalJoinRecords_val,storedJoinEdge_append,storedJoinEdge_append,
    treeStoredJoinEdge_iff G T D index trees htree,
    thetaStoredJoinEdge_iff G T D index threshold ht states hs,
    corridorStoredJoinEdge_iff G T D index cuts hc]
  cases a <;> cases b <;> simp [TreeJoinEdge,ThetaJoinEdge,CorridorJoinEdge,JoinEdge]

/-- Connectivity of the returned event records is exactly the directed
threshold SCC relation used by the paper. -/
theorem localJoinRecords_scc {k : ℕ} (hmst : T.IsMST) (index : JoinVertex G T D ≃ Fin k)
    (threshold : StateVertex (localRadialParams G T D) → WithTop ℝ)
    (ht : ∀ z, threshold z = theta (localRadialParams G T D) z)
    (trees : List (StateVertex (localRadialParams G T D) × StateVertex (localRadialParams G T D) × ℝ))
    (htree : ∀ x y w, IsBlockMSTEdge (localRadialParams G T D) x y w ↔
      (x,y,w) ∈ trees ∨ (y,x,w) ∈ trees)
    (states : List (StateVertex (localRadialParams G T D))) (hs : ∀ z, z ∈ states)
    (cuts : List (Fin (reducedGraph G T).m)) (hc : ∀ e, e ∈ cuts ↔ e ∈ D.cutEdges)
    (leW : ℝ → Prop) (hzero : leW 0)
    (hdown : ∀ {a c : ℝ}, a ≤ c → leW c → leW a)
    (x y : StateVertex (localRadialParams G T D)) :
    Relation.ReflTransGen
      (StoredJoinEdge G T D index (buildLocalJoinRecords G T D index threshold trees states cuts).val leW)
      (.inl x) (.inl y) ↔ DirThresholdSCC G T D leW x y := by
  have he := localJoinRecords_exact G T D index threshold ht trees htree states hs cuts hc leW
  have hr : StoredJoinEdge G T D index
      (buildLocalJoinRecords G T D index threshold trees states cuts).val leW = JoinEdge G T D leW := by
    funext a b
    exact propext (he a b)
  rw [hr]
  exact threshold_join_iff_scc G T hmst D hzero hdown x y

end SSSP.Local
