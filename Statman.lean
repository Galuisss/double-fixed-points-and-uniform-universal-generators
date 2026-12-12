import Statman.Consequences

/-!
# Statman's double fixed-point combinator conjecture

`T` is the syntax of finite untyped λ-terms, with de Bruijn indices starting
at zero. `Conv` is the equivalence closure of ordinary β-reduction at any
position. `OrdWeak` means that a closed term exposes arbitrarily long finite
prefixes of λf.f(f(...)) by such reductions.
-/

namespace Statman

/-- The observation version of the separation theorem, with a fresh variable. -/
theorem separation {w : T} {r s : Nat} (hw : OrdWeak w) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬ Conv (rights w r ⬝ x) (pref x s (w ⬝ x)) :=
  weak_crossing_conv (ordWeak_iff.mp hw) hr hs

/-- Positive right and left powers of δ differ at every closed weak fpc. -/
theorem distinctPowers {w : T} {r s : Nat} (hw : OrdWeak w) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬ Conv (rights w r) (pref δ s w) :=
  ordWeak_powers_ne hw hr hs

/-- The right iterates of every fpc, including an open fpc, are pairwise distinct. -/
theorem distinctIterates {y : T} {i j : Nat} (f : Conv (δ ⬝ y) y) (h : i ≠ j) :
    ¬ Conv (rights y i) (rights y j) :=
  fpc_rights_ne_open_conv f h

/-- The observation formulation for a closed fpc and a fresh variable. -/
theorem distinctIteratesOfFixed {y : T} {i j : Nat} (cl : y.Closed)
    (f : Conv (y ⬝ x) (x ⬝ (y ⬝ x))) (h : i ≠ j) :
    ¬ Conv (rights y i) (rights y j) :=
  fpc_rights_ne_conv cl f h

/-- Statman's conjecture. No finite untyped λ-term is a double fpc. -/
theorem statman :
    ¬ ∃ y : T, Conv (δ ⬝ y) y ∧ Conv (y ⬝ δ) y :=
  no_double_conv

end Statman
