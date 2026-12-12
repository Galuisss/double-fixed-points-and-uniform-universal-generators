import EHKP
import Orbit.Trace

/-! # Common predecessors and prescribed orbit intersections -/
namespace Orbit
open Statman EHKP

theorem free_B (us vs : List Op) (h : run B us ≋ run B vs) : us = vs :=
  (run_eq_iff B_closed B_fixed).mp h

/-- The seeds remember the input up to β exactly until the first operation. -/
theorem common_predecessors (p q : T) (us vs : List Op) :
    run (Z p) us ≋ run (Z q) vs ↔ us = vs ∧ (us ≠ [] ∨ p ≋ q) :=
  Z_run_eq_iff free_B p q us vs

/-- A single recurrent term emits just fixed-point combinators and realizes
exactly the prescribed language on the orbit of B. -/
theorem trace_language {w : Nat → List Op} (h : Programmed w) : ∃ m, Trace m w :=
  assemble free_B h

/-- The same term is a uniform generator via a fixed one-hole context. -/
theorem trace_generator {w : Nat → List Op} (h : Programmed w) :
    ∃ m, Trace m w ∧ outputCtx m ≠ .hole ∧
      ∀ p : T, p.Closed → Steps Beta m ((outputCtx m).plug p) ∧ Beta ((outputCtx m).plug p) m := by
  obtain ⟨m, hm⟩ := trace_language h
  exact ⟨m, hm, hm.generator⟩

end Orbit
