import SSSP.Primitives.SFMNodePrefixOperations
import SSSP.Primitives.RegisterDyadicOperations

/-! Actual dyadic interval descriptor construction. It reads the stored tree
routing and appends node handles into reserved, initially unread scalar cells.
The failure result is explicit; correctness proves capacity/fuel sufficiency
for the constructed SFM states, rather than assuming operation counts.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SSSP.Primitives
open SSSP.Model

namespace SFMNodePrefixColumn

noncomputable def appendChecked {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live) (node : Fin nodes) :
    Comp (Option (SFMNodePrefixColumn capacity reserved nodes live)) :=
  (Comp.wordLt column.table.written reserved).bindCertified fun room hroom =>
  (Comp.branchValue room).bindCertified fun chosen hchosen =>
    if yes : chosen = true then by
      have bounded : column.table.written < reserved :=
        of_decide_eq_true ((hroom.symm.trans hchosen.symm).trans yes)
      exact Comp.bind (Comp.invoke fun _ => column.append node bounded) fun stored =>
        Comp.pure (some stored)
    else Comp.pure none

theorem appendChecked_cost {capacity reserved nodes : ℕ} {live : List (ScalarSpan capacity)}
    (column : SFMNodePrefixColumn capacity reserved nodes live) (node : Fin nodes) :
    (column.appendChecked node).cost ≤ 8 := by
  simp only [appendChecked,Comp.bindCertified_cost,Comp.wordLt_cost,Comp.branchValue_cost,
    Comp.branchValue_val]
  split_ifs <;> simp only [Comp.bind_cost',Comp.invoke_cost,append_cost,Comp.pure_cost] <;> omega

end SFMNodePrefixColumn

/-- The fuel is a previously computed and retained height bound. It is
consumed by an actual subtraction, and its returned Boolean zero test drives
control. No dyadic division, power, or node-choice operation occurs here. -/
noncomputable def buildRegisterDescriptor {capacity reserved nodes padded : ℕ}
    {live : List (ScalarSpan capacity)} (routing : DyadicRoutingColumns capacity nodes padded live)
    (lower upper : ℕ) (fuel : ℕ) (node : Fin nodes)
    (column : SFMNodePrefixColumn capacity reserved nodes live) :
    Comp (Option (SFMNodePrefixColumn capacity reserved nodes live)) :=
  (Comp.wordZeroGuard fuel).bindCertified fun guard hguard =>
    if exhausted : guard.val = true then Comp.pure none else
      Comp.bind (Comp.invoke fun _ => routing.lower.read node) fun lo =>
      Comp.bind (Comp.invoke fun _ => routing.upper.read node) fun hi =>
      Comp.bind (Comp.wordLe hi.val lower) fun before =>
      Comp.bind (Comp.branchValue before) fun before =>
        if before then Comp.pure (some column) else
          Comp.bind (Comp.wordLe upper lo.val) fun after =>
          Comp.bind (Comp.branchValue after) fun after =>
            if after then Comp.pure (some column) else
              let descend : Unit → Comp (Option (SFMNodePrefixColumn capacity reserved nodes live)) := fun _ =>
                Comp.bind (Comp.invoke fun _ => routing.left.read node) fun left =>
                Comp.bind (Comp.invoke fun _ => routing.right.read node) fun right =>
                (Comp.wordSub fuel 1).bindCertified fun remaining hremaining =>
                  have decreases : remaining < fuel := by
                    have hn : fuel ≠ 0 := by
                      intro hz
                      have hb : guard.val = true := by
                        rw [hguard]
                        simp only [Comp.wordZeroGuard_val,hz,decide_true]
                      exact exhausted hb
                    rw [hremaining,Comp.wordSub_val]
                    omega
                  Comp.bind (Comp.invoke fun _ => buildRegisterDescriptor routing lower upper remaining left column) fun first =>
                  Comp.bind (Comp.branchValue first) fun first =>
                    match first with
                    | none => Comp.pure none
                    | some updated =>
                      Comp.invoke fun _ => buildRegisterDescriptor routing lower upper remaining right updated
              Comp.bind (Comp.wordLe lower lo.val) fun starts =>
              Comp.bind (Comp.branchValue starts) fun starts =>
                if starts then
                  Comp.bind (Comp.wordLe hi.val upper) fun finishes =>
                  Comp.bind (Comp.branchValue finishes) fun finishes =>
                    if finishes then Comp.invoke fun _ => column.appendChecked node
                    else Comp.invoke descend
                else Comp.invoke descend
termination_by fuel

end SSSP.Primitives
