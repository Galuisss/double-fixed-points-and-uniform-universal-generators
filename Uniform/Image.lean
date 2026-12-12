import Uniform.Enumeration
import Uniform.Exact
import Uniform.Context

/-!
The image of closed terms under a fixed closed operator. Every image
appears literally and every output is β-convertible to an image.
-/

namespace Uniform

open Statman T

/-- Apply f to the generated term before exposing the erasing redex. -/
def imageBody (f : T) : T := lam (f ⬝ (Enumeration.program.term ⬝ var 0))
def imageProgram (f : T) : SK := compile (imageBody f)
def imageGenerator (f : T) : T := one (imageProgram f)

variable {f p q a : T}

theorem imageBody_closed (hf : f.Closed) : (imageBody f).Closed :=
  ⟨hf.scoped 1, Enumeration.program.term_closed.scoped 1, Nat.zero_lt_succ _⟩

theorem imageProgram_red (hf : f.Closed) (i : Nat) :
    Red ((imageProgram f).term ⬝ num i) (f ⬝ (Enumeration.program.term ⬝ num i)) := by
  apply ((compile_red (imageBody_closed hf)).left _).trans
  apply (Red.beta _ _).trans
  simp only [inst, sub_app, sub_var, ext_zero, hf.sub, Enumeration.program.term_closed.sub]
  exact .refl

theorem imageGenerator_closed (f : T) : (imageGenerator f).Closed :=
  Cycle.one_closed _

theorem imageGenerator_recurrent (h : Steps Beta (imageGenerator f) q) :
    Steps Beta q (imageGenerator f) :=
  red_iff_betaSteps.mp (Cycle.recurrent_one _ (red_iff_betaSteps.mpr h))

theorem imageGenerator_output (hf : f.Closed) (hp : p.Closed) :
    Steps Beta (imageGenerator f) (lam (imageGenerator f) ⬝ (f ⬝ p)) := by
  obtain ⟨i, d⟩ := Enumeration.enumerate hp
  exact (exactArguments (imageProgram f) _).mpr
    ⟨i, red_iff_betaSteps.mp ((imageProgram_red hf i).trans (d.right f))⟩

theorem imageGenerator_only (hf : f.Closed)
    (h : Steps Beta (imageGenerator f) (lam (imageGenerator f) ⬝ a)) :
    a.Closed ∧ ∃ p : T, p.Closed ∧ a ≋ f ⬝ p := by
  obtain ⟨i, d⟩ := (exactArguments (imageProgram f) _).mp h
  have r := red_iff_betaSteps.mpr d
  exact ⟨r.closed ((imageProgram f).term_closed.app (num_closed i)),
    Enumeration.program.term ⬝ num i, Enumeration.program.term_closed.app (num_closed i),
    r.eqv.symm.trans (imageProgram_red hf i).eqv⟩

/-- A recurrent one-redex generator for the image of any closed operator. -/
theorem uniformImage (hf : f.Closed) :
    ∃ m : T, m.Closed ∧ redexes m = 1 ∧
      (∀ q, Steps Beta m q → Steps Beta q m) ∧
      (∀ p : T, p.Closed → Steps Beta m (lam m ⬝ (f ⬝ p))) ∧
      (∀ a, Steps Beta m (lam m ⬝ a) → a.Closed ∧ ∃ p : T, p.Closed ∧ a ≋ f ⬝ p) :=
  ⟨imageGenerator f, imageGenerator_closed f, Cycle.one_count _, fun _ => imageGenerator_recurrent,
    fun _ => imageGenerator_output hf, fun _ => imageGenerator_only hf⟩

/-- The spectrum uses a fixed proper context and a single contraction returns
    to the generator for every argument, including those produced indirectly. -/
theorem uniformImageContext (hf : f.Closed) :
    ∃ (m : T) (c : Ctx), m.Closed ∧ c ≠ .hole ∧
      (∀ p : T, p.Closed → Steps Beta m (c.plug (f ⬝ p))) ∧
      (∀ a, Steps Beta m (c.plug a) → a.Closed ∧ ∃ p : T, p.Closed ∧ a ≋ f ⬝ p) ∧
      ∀ a, Beta (c.plug a) m :=
  ⟨imageGenerator f, outputContext _, imageGenerator_closed f, outputContext_proper _,
    fun _ => imageGenerator_output hf, fun _ => imageGenerator_only hf,
    outputContext_return (imageGenerator_closed f)⟩

end Uniform
