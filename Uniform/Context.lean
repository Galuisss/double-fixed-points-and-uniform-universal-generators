import Statman.Consequences

namespace Uniform

open Statman T

/-- A single syntactic hole. The terms to be plugged are closed. -/
inductive Ctx where
  | hole
  | lam (inner : Ctx)
  | left (inner : Ctx) (arg : T)
  | right (fn : T) (inner : Ctx)

def Ctx.plug : Ctx → T → T
  | .hole, t => t
  | .lam c, t => T.lam (c.plug t)
  | .left c q, t => c.plug t ⬝ q
  | .right p c, t => p ⬝ c.plug t

/-- The erasing context (λz.m) □. -/
def outputContext (m : T) : Ctx := .right (.lam m) .hole

theorem outputContext_proper (m : T) : outputContext m ≠ .hole :=
  fun h => nomatch h

theorem outputContext_plug (m a : T) :
    (outputContext m).plug a = .lam m ⬝ a := rfl

theorem outputContext_injective {m a b : T}
    (h : (outputContext m).plug a = (outputContext m).plug b) : a = b :=
  (T.app.inj h).2

theorem outputContext_return {m : T} (hm : m.Closed) (a : T) :
    Beta ((outputContext m).plug a) m := by
  have h : Beta (.lam m ⬝ a) (m.inst a) := .root
  rw [hm.inst] at h
  exact h

end Uniform
