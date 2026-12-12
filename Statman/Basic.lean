import Std

namespace Statman

/-- Finite untyped λ-terms. A binder captures index 0 in its body. -/
inductive T where
  | var (i : Nat)
  | lam (b : T)
  | app (p q : T)
deriving DecidableEq, Repr

infixl:70 " ⬝ " => T.app

def upRen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

def T.ren (f : Nat → Nat) : T → T
  | .var i => .var (f i)
  | .lam b => .lam (b.ren (upRen f))
  | .app p q => p.ren f ⬝ q.ren f

def ext (u : T) (s : Nat → T) : Nat → T
  | 0 => u
  | n+1 => s n

/-- Extend a simultaneous substitution under one binder, shifting all free indices. -/
def up (s : Nat → T) : Nat → T := ext (.var 0) (fun i => (s i).ren Nat.succ)

def T.sub (s : Nat → T) : T → T
  | .var i => s i
  | .lam b => .lam (b.sub (up s))
  | .app p q => p.sub s ⬝ q.sub s

/-- Substitute the argument for index 0 and lower all remaining free indices by one. -/
def T.inst (b u : T) := b.sub (ext u T.var)

def T.Scoped (n : Nat) : T → Prop
  | .var i => i < n
  | .lam b => T.Scoped (n+1) b
  | .app p q => T.Scoped n p ∧ T.Scoped n q

def T.Closed (t : T) := t.Scoped 0

inductive Steps {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl {a} : Steps R a a
  | step {a b c} : R a b → Steps R b c → Steps R a c

/-- One deterministic weak head step. -/
inductive H : T → T → Prop
  | root {b u} : H (.lam b ⬝ u) (b.inst u)
  | left {p p' q} : H p p' → H (p ⬝ q) (p' ⬝ q)

/-- Parallel reduction, with contraction of the root redex optional. -/
inductive Par : T → T → Prop
  | var {i} : Par (.var i) (.var i)
  | lam {b b'} : Par b b' → Par (.lam b) (.lam b')
  | app {p p' q q'} : Par p p' → Par q q' → Par (p ⬝ q) (p' ⬝ q')
  | beta {b b' u u'} : Par b b' → Par u u' → Par (.lam b ⬝ u) (b'.inst u')

abbrev Red := Steps Par
abbrev Hs := Steps H

def BEqv (p q : T) := ∃ z, Red p z ∧ Red q z
infix:50 " ≋ " => BEqv

def x : T := .var 0
def δ : T := .lam (.lam (.var 0 ⬝ (.var 1 ⬝ .var 0)))

def spine (p : T) : List T → T
  | [] => p
  | q :: qs => spine (p ⬝ q) qs

def rights (p : T) (n : Nat) := spine p (List.replicate n δ)

def pref (f : T) : Nat → T → T
  | 0, t => t
  | n+1, t => f ⬝ pref f n t

/-- The observation can expose arbitrarily many successive unary variable heads. -/
def Obs (t : T) := ∀ n, ∃ u, Red t (pref x n u)
def Weak (w : T) := w.Closed ∧ Obs (w ⬝ x)

def Ds (args : List T) := ∀ a ∈ args, a.Closed ∧ a ≋ δ

/-- A state admits a cut at depth k when k arguments convertible to δ sit between a closed weak fpc and the literal observer. -/
def Cut (t : T) (k : Nat) := ∃ c args, Weak c ∧ Ds args ∧ args.length = k ∧ t = spine c args ⬝ x

end Statman
