import SSSP.Local.OwnerCorridorConstruction

/-! Mathematical anchor of a pivot-deleted rooted-tree component. This is
only the erased specification of the retained forward label scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace SSSP.Local
open SSSP.Model SSSP.Primitives
variable {n : ℕ}

noncomputable def deletedComponentStart (F : RootedTree n) (pivot : Fin n→Bool) (v : Fin n) : Bool :=
  if pivot v then true else match F.parent v with | none=>true | some p=>pivot p

noncomputable def deletedComponentAnchor (F : RootedTree n) (pivot : Fin n→Bool) (v : Fin n) : Fin n :=
  nearestMarkedAncestor F (deletedComponentStart F pivot) v

 theorem deletedComponentAnchor_recurrence (F : RootedTree n) (pivot : Fin n→Bool) (v : Fin n) :
    deletedComponentAnchor F pivot v=if pivot v then v else
      match F.parent v with | none=>v | some p=>if pivot p then v else deletedComponentAnchor F pivot p :=by
  by_cases marked : pivot v=true
  · unfold deletedComponentAnchor
    rw [nearestMarkedAncestor]
    simp [deletedComponentStart,marked]
  · cases parent : F.parent v with
    | none=>
        unfold deletedComponentAnchor
        rw [nearestMarkedAncestor]
        simp [deletedComponentStart,marked,parent]
    | some p=>
        by_cases parentMarked : pivot p=true
        · unfold deletedComponentAnchor
          rw [nearestMarkedAncestor]
          simp [deletedComponentStart,marked,parent,parentMarked]
        · change nearestMarkedAncestor F (deletedComponentStart F pivot) v=_
          rw [nearestMarkedAncestor]
          simp only [deletedComponentStart,marked,Bool.false_eq_true,↓reduceIte,parent,parentMarked]
          rw [parent]
          rfl

 theorem deletedComponentAnchor_parent (F : RootedTree n) (pivot : Fin n→Bool)
    (v p : Fin n) (parent : F.parent v=some p) (notMarked : pivot v=false) (parentNotMarked : pivot p=false) :
    deletedComponentAnchor F pivot v=deletedComponentAnchor F pivot p :=by
  rw [deletedComponentAnchor_recurrence]
  simp only [notMarked,Bool.false_eq_true,↓reduceIte,parent,parentNotMarked]

 theorem deletedComponentAnchor_ancestor (F : RootedTree n) (pivot : Fin n→Bool) (v : Fin n) :
    F.IsAncestor (deletedComponentAnchor F pivot v) v :=by
  apply (nearestMarkedAncestor_spec F (deletedComponentStart F pivot) ?_ v).2.1
  intro u parent
  unfold deletedComponentStart
  cases marked : pivot u <;> simp [parent]

end SSSP.Local
