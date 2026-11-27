import SSSP.Model.CertifiedBind
import SSSP.Model.While

/-! Writer composition laws used to compare explicit loop implementations. -/
set_option autoImplicit false
namespace SSSP.Model.Comp
variable {α β γ : Type}

theorem bind_assoc_loop (run : Comp α) (f : α→Comp β) (g : β→Comp γ) :
    Comp.bind (Comp.bind run f) g=Comp.bind run (fun x =>Comp.bind (f x) g) := by
  simp only [Comp.bind,List.append_assoc]

theorem map_bind_loop (run : Comp α) (next : α→Comp β) (f : β→γ) :
    Comp.map f (Comp.bind run next)=Comp.bind run (fun x =>Comp.map f (next x)) := rfl

theorem bind_map_loop (run : Comp α) (f : α→β) (next : β→Comp γ) :
    Comp.bind (Comp.map f run) next=Comp.bind run (fun x =>next (f x)) := rfl

theorem bind_pure_left_loop (value : α) (next : α→Comp β) :
    Comp.bind (Comp.pure value) next=next value := rfl

theorem bind_pure_right_loop (run : Comp α) : Comp.bind run Comp.pure=run := by
  cases run
  simp only [Comp.bind,Comp.pure,List.append_nil]

theorem bindCertified_assoc_loop (run : Comp α) (f : (a : α)→a=run.val→Comp β) (g : β→Comp γ) :
    Comp.bind (bindCertified run f) g=bindCertified run (fun a ha =>Comp.bind (f a ha) g) := by
  simp only [bindCertified,Comp.bind,List.append_assoc]

theorem map_bindCertified_loop (run : Comp α) (f : (a : α)→a=run.val→Comp β) (g : β→γ) :
    Comp.map g (bindCertified run f)=bindCertified run (fun a ha =>Comp.map g (f a ha)) := rfl

theorem whileFuel_succ_bind (step : α→Comp (β⊕α)) (zero : α→Comp β)
    (fuel : ℕ) (state : α) :
    whileFuel step zero (fuel+1) state=
      Comp.bind (Comp.emit .call ()) fun _=>
      Comp.bind (step state) fun result=>
      Comp.bind (Comp.emit .branch result) fun dispatched=>
        match dispatched with
        | .inl result=>Comp.pure result
        | .inr next=>Comp.bind (Comp.emit .call ()) fun _=>whileFuel step zero fuel next :=by
  rw [whileFuel]
  cases hs : (step state).val <;>
    simp only [Comp.bind,Comp.emit,hs,Comp.pure,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]

theorem bindCertified_congr_bind (run : Comp α) (f : (a : α)→a=run.val→Comp β) (g : α→Comp β)
    (h : ∀a ha,f a ha=g a) : bindCertified run f=Comp.bind run g := by
  simp only [bindCertified,Comp.bind,h]
end SSSP.Model.Comp
