import EHKP.Scott
import EHKP.FibresSeparate
import EHKP.Preserve

/-!
# Endrullis–Hendriks–Klop–Polonsky, Conjecture 66

The operations are right application of δ and right application of S S
followed by k copies of S and one I. All finite operation lists, including
the empty one, have distinct β-classes at every fixed-point combinator.
For words of arbitrary arity see `free_words`.
-/

namespace EHKP
open Statman

variable {y : T} {u v : List Op}

/-- The operation list can be recovered from the β-class of the result. -/
theorem run_eq_iff (cl : y.Closed) (h : y ⬝ x ≋ x ⬝ (y ⬝ x)) :
    run y u ≋ run y v ↔ u = v := by
  rw [run_spines_iff,word_eq_iff cl h (encode_word u) (encode_word v)]
  exact ⟨encode_injective,congrArg encode⟩

/-- Conjecture 66 with a fresh variable observing a closed fpc. -/
theorem conjecture66_fixed (cl : y.Closed) (h : Conv (y ⬝ x) (x ⬝ (y ⬝ x)))
    (hne : u ≠ v) : ¬ Conv (run y u) (run y v) :=
  fun e => hne ((run_eq_iff cl h.eqv).mp e.eqv)

/-- Conjecture 66 for any fpc, with free variables allowed. -/
theorem conjecture66 (h : Conv (δ ⬝ y) y) (hne : u ≠ v) :
    ¬ Conv (run y u) (run y v) := by
  intro e
  have g := run_spines_iff.mp e.eqv
  exact hne (encode_injective ((word_eq_iff_open h.eqv (encode_word u) (encode_word v)).mp g))

/-- Pull an event back through a directed reduction in the same layer. -/
theorem pull_record {p q t u : T} {n : Nat} (d : Red p q) (tr : Trace q n t) (event : H t u) :
    ∃ a b, Trace p n a ∧ H a b ∧ HeadRed a t := by
  obtain ⟨_, h, r⟩ := tr.pull d
  obtain ⟨_, s, f⟩ := r.factor
  obtain ⟨_, k, _⟩ := f.pull event
  exact ⟨_, _, h.hs s,k,f⟩

end EHKP
