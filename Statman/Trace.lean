import Statman.Basic

namespace Statman

inductive Trace (t : T) : Nat → T → Prop
  | init : Trace t 0 t
  | head {n a b} : Trace t n a → H a b → Trace t n b
  | emit {n a} : Trace t n (x ⬝ a) → Trace t (n+1) a

inductive Agr : T → T → Prop
  | lam {b c} : (.lam b ≋ .lam c) → Agr (.lam b) (.lam c)
  | app {f g a b} : Agr f g → a ≋ b → Agr (f ⬝ a) (g ⬝ b)

end Statman
