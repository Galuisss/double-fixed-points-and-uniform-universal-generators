/-!
# Weak combinatory logic

Terms may be open. The parameter of `Step` enables the identity rule.
A step contracts at the root or on either side of an application.
-/

namespace WeakCL

inductive T where
  | K | S | I
  | var (i : Nat)
  | app (f a : T)

scoped infixl:70 " ⬝ " => T.app

open T

/-- Closed terms of the chosen basis. -/
def T.Closed (identity : Bool) : T → Prop
  | K | S => True
  | I => identity = true
  | var _ => False
  | a ⬝ b => Closed identity a ∧ Closed identity b

/-- One contraction at any position. -/
inductive Step (identity : Bool) : T → T → Prop
  | k {a b} : Step identity (K ⬝ a ⬝ b) a
  | s {a b c} : Step identity (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a} : identity = true → Step identity (I ⬝ a) a
  | left {a b c} : Step identity a b → Step identity (a ⬝ c) (b ⬝ c)
  | right {a b c} : Step identity a b → Step identity (c ⬝ a) (c ⬝ b)

/-- Finite paths, read from their initial point. -/
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop
  | refl {a} : Star R a a
  | cons {a b c} : R a b → Star R b c → Star R a c

namespace Star

variable {α β : Type} {R : α → α → Prop} {Q : β → β → Prop} {x y z : α}

theorem single (e : R x y) : Star R x y := .cons e .refl

theorem trans (h : Star R x y) (e : Star R y z) : Star R x z := by
  induction h with
  | refl => exact e
  | cons d _ ih => exact .cons d (ih e)

theorem map (h : Star R x y) (f : α → β) (k : ∀ {a b}, R a b → Q (f a) (f b)) :
    Star Q (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | cons d _ ih => exact .cons (k d) ih

theorem bind (h : Star R x y) {S : α → α → Prop} (f : ∀ {a b}, R a b → Star S a b) :
    Star S x y := by
  induction h with
  | refl => exact .refl
  | cons d _ ih => exact (f d).trans ih

end Star

abbrev Steps (identity : Bool) := Star (Step identity)
abbrev Red := Steps true

variable {a a' b b' c t u : T} {identity : Bool}

theorem Step.full (e : Step identity a b) : Step true a b := by
  induction e with
  | k => exact .k
  | s => exact .s
  | i => exact .i rfl
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Steps.full (e : Steps identity a b) : Red a b :=
  e.map id (fun h => h.full)

theorem Steps.left (h : Steps identity a a') (b : T) : Steps identity (a ⬝ b) (a' ⬝ b) :=
  h.map (· ⬝ b) (fun e => .left e)

theorem Steps.right (h : Steps identity b b') (a : T) : Steps identity (a ⬝ b) (a ⬝ b') :=
  h.map (a ⬝ ·) (fun e => .right e)

theorem Steps.app (h : Steps identity a a') (g : Steps identity b b') :
    Steps identity (a ⬝ b) (a' ⬝ b') := (h.left b).trans (g.right a')

inductive Ctx where
  | hole
  | left (inner : Ctx) (arg : T)
  | right (fn : T) (inner : Ctx)

def Ctx.plug : Ctx → T → T
  | .hole, t => t
  | .left p b, t => p.plug t ⬝ b
  | .right a p, t => a ⬝ p.plug t

def Ctx.depth : Ctx → Nat
  | .hole => 0
  | .left p _ | .right _ p => p.depth + 1

theorem Steps.plug (h : Steps identity a b) (p : Ctx) :
    Steps identity (p.plug a) (p.plug b) := by
  induction p with
  | hole => exact h
  | left _ _ ih => exact ih.left _
  | right _ _ ih => exact ih.right _

/-- Pairwise distinct normal payloads. -/
def payload : Nat → T
  | 0 => S
  | i + 1 => K ⬝ payload i

def marker (i : Nat) : T := K ⬝ K ⬝ payload i

theorem payload_closed (identity : Bool) (i : Nat) : T.Closed identity (payload i) := by
  induction i with
  | zero => trivial
  | succ i ih => exact ⟨trivial, ih⟩

theorem marker_closed (identity : Bool) (i : Nat) : T.Closed identity (marker i) :=
  ⟨⟨trivial, trivial⟩, payload_closed identity i⟩

theorem payload_inj {i j : Nat} (e : payload i = payload j) : i = j := by
  induction i generalizing j with
  | zero => cases j <;> cases e; rfl
  | succ i ih =>
    cases j with
    | zero => cases e
    | succ j => exact congrArg Nat.succ (ih (app.inj e).2)

def Normal (t : T) := ∀ ⦃u⦄, Step true t u → False

theorem Normal.red (h : Normal t) (e : Red t u) : t = u := by
  cases e with
  | refl => rfl
  | cons g => exact (h g).elim

theorem normal_K : Normal K := by intro _ e; cases e

theorem Normal.k (h : Normal t) : Normal (K ⬝ t) := by
  intro _ e
  cases e with
  | left g => cases g
  | right g => exact h g

theorem payload_normal (i : Nat) : Normal (payload i) := by
  induction i with
  | zero => intro _ e; cases e
  | succ i ih => exact ih.k

end WeakCL
