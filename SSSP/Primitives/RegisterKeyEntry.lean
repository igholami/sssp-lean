import SSSP.Primitives.SplitFindmin

/-! Concrete register payloads for evaluator keys.

The mathematical real denotation is a specification view. Runtime clients
must pass the retained signed components to the register primitives; `denote`
is never a conversion operation producing an opaque real register.
-/
set_option autoImplicit false
namespace SSSP.Primitives
open SSSP.Model

/-- Infinity is `none`; finite values retain both signed real registers.
The original position is a separate bounded-word payload. -/
structure RegisterKeyEntry (k : ℕ) where
  value : Option Comp.SignedReal
  idx : Fin k

namespace RegisterKeyEntry

/-- Proof/specification view, not a runtime decoding instruction. -/
def denote {k : ℕ} (entry : RegisterKeyEntry k) : KeyEntry k :=
  ⟨entry.value.map Comp.SignedReal.val, entry.idx⟩

@[simp] theorem denote_idx {k : ℕ} (entry : RegisterKeyEntry k) :
    entry.denote.idx = entry.idx := rfl

@[simp] theorem denote_infinity {k : ℕ} (i : Fin k) :
    (RegisterKeyEntry.mk none i).denote.key = ⊤ := rfl

@[simp] theorem denote_finite {k : ℕ} (value : Comp.SignedReal) (i : Fin k) :
    (RegisterKeyEntry.mk (some value) i).denote.key = (value.val : WithTop ℝ) := rfl

/-- Multiple register representations can denote the same key. Correctness
therefore uses this relation, rather than assuming signed pairs have an
antisymmetric order under their mathematical denotation. -/
def Equivalent {k : ℕ} (a b : RegisterKeyEntry k) : Prop :=
  a.denote = b.denote

theorem equivalent_refl {k : ℕ} (a : RegisterKeyEntry k) : Equivalent a a := rfl

theorem equivalent_symm {k : ℕ} {a b : RegisterKeyEntry k}
    (h : Equivalent a b) : Equivalent b a := h.symm

theorem equivalent_trans {k : ℕ} {a b c : RegisterKeyEntry k}
    (hab : Equivalent a b) (hbc : Equivalent b c) : Equivalent a c := hab.trans hbc

end RegisterKeyEntry
end SSSP.Primitives
