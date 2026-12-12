import Uniform.Representation
import Uniform.Interleave

/-!
# Uniform universal generators for λβ and λβη

The same closed M works for both calculi, with the fixed context (λz.M) □.
The generator has one initial β-redex. Every β-reduct returns to M.
-/

namespace Uniform

open Statman T

/-- One β or η contraction at an arbitrary position. The shift in the
    η rule expresses freshness of the variable bound by the outer λ. -/
inductive BetaEta : T → T → Prop where
  | beta {p q} : Beta p q → BetaEta p q
  | eta {p : T} : BetaEta (.lam (p.ren Nat.succ ⬝ .var 0)) p
  | lam {p q} : BetaEta p q → BetaEta (.lam p) (.lam q)
  | left {p q r} : BetaEta p q → BetaEta (p ⬝ r) (q ⬝ r)
  | right {p q r} : BetaEta p q → BetaEta (r ⬝ p) (r ⬝ q)

def generator : T := one Enumeration.program

theorem generator_closed : generator.Closed := Cycle.one_closed _

theorem generator_count : redexes generator = 1 := Cycle.one_count _

theorem generator_recurrent {u : T} (h : Steps Beta generator u) :
    Steps Beta u generator :=
  red_iff_betaSteps.mp (Cycle.recurrent_one _ (red_iff_betaSteps.mpr h))

theorem generator_output {n : T} (hn : n.Closed) :
    Steps Beta generator (.lam generator ⬝ n) := by
  obtain ⟨i, d⟩ := Enumeration.enumerate hn
  exact red_iff_betaSteps.mp ((Cycle.generate_one Enumeration.program i).trans (d.right _))

theorem generator_return (n : T) : Beta (.lam generator ⬝ n) generator :=
  outputContext_return generator_closed n

/-- The recurrent one-redex form of the result, with a literal one-step return. -/
theorem oneRedexGenerator :
    ∃ m : T, m.Closed ∧ redexes m = 1 ∧
      (∀ u, Steps Beta m u → Steps Beta u m) ∧
      ∀ n : T, n.Closed → Steps Beta m (.lam m ⬝ n) ∧ Beta (.lam m ⬝ n) m :=
  ⟨generator, generator_closed, generator_count, fun _ => generator_recurrent,
    fun n hn => ⟨generator_output hn, generator_return n⟩⟩

/-- Every β-reduct can use the same output context. -/
theorem generate_from_reduct {u n : T} (h : Steps Beta generator u) (hn : n.Closed) :
    Steps Beta u (.lam generator ⬝ n) :=
  (generator_recurrent h).trans (generator_output hn)

/-- TLCA 10, ordinary β. -/
theorem tlca10_beta :
    ∃ (m : T) (c : Ctx), m.Closed ∧ c ≠ .hole ∧
      ∀ n : T, n.Closed → Steps Beta m (c.plug n) ∧ Beta (c.plug n) m :=
  ⟨generator, outputContext generator, generator_closed, outputContext_proper _,
    fun n hn => ⟨generator_output hn, generator_return n⟩⟩

/-- TLCA 10, βη. -/
theorem tlca10_betaEta :
    ∃ (m : T) (c : Ctx), m.Closed ∧ c ≠ .hole ∧
      ∀ n : T, n.Closed → Steps BetaEta m (c.plug n) ∧ BetaEta (c.plug n) m :=
  ⟨generator, outputContext generator, generator_closed, outputContext_proper _,
    fun n hn => ⟨(generator_output hn).map id (fun h => .beta h), .beta (generator_return n)⟩⟩

end Uniform
