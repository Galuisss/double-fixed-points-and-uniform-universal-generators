import WeakCL.Bounds

/-!
# Head events and pending arguments

`Hit P k t` says that the deterministic head step at t leaves at most k
trailing arguments and consumes an argument satisfying P. `Pending P k t`
tests just the argument with exactly k arguments to its right.
-/

namespace WeakCL

open T

inductive Head : T → T → Prop
  | k {a b} : Head (K ⬝ a ⬝ b) a
  | s {a b c} : Head (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a} : Head (I ⬝ a) a
  | left {a b c} : Head a b → Head (a ⬝ c) (b ⬝ c)

abbrev Heads := Star Head

inductive Hit (P : T → Prop) : Nat → T → Prop
  | k {k a b} : P a ∨ P b → Hit P k (K ⬝ a ⬝ b)
  | s {k a b c} : P a ∨ P b ∨ P c → Hit P k (S ⬝ a ⬝ b ⬝ c)
  | i {k a} : P a → Hit P k (I ⬝ a)
  | left {k a b} : Hit P k a → Hit P (k + 1) (a ⬝ b)

inductive Pending (P : T → Prop) : Nat → T → Prop
  | here {a b} : P b → Pending P 0 (a ⬝ b)
  | left {k a b} : Pending P k a → Pending P (k + 1) (a ⬝ b)

def Focus (P : T → Prop) (k : Nat) (t : T) := Hit P k t ∨ Pending P k t

variable {B : List T} {P Q : T → Prop} {a b c t u v : T} {k d i : Nat}

theorem Head.det (h : Head t u) (g : Head t v) : u = v := by
  induction h generalizing v with
  | k =>
    cases g with
    | k => rfl
    | left e => cases e with | left e => cases e
  | s =>
    cases g with
    | s => rfl
    | left e => cases e with | left e => cases e with | left e => cases e
  | i =>
    cases g with
    | i => rfl
    | left e => cases e
  | left h ih =>
    cases g with
    | k => cases h with | left e => cases e
    | s => cases h with | left e => cases e with | left e => cases e
    | i => cases h
    | left e => rw [ih e]

theorem Hit.head (h : Hit P k t) : ∃ u, Head t u := by
  induction h with
  | k => exact ⟨_, .k⟩
  | s => exact ⟨_, .s⟩
  | i => exact ⟨_, .i⟩
  | left _ ih =>
    obtain ⟨_, e⟩ := ih
    exact ⟨_, .left e⟩

theorem Hit.mono (h : Hit P k t) (f : ∀ x, P x → Q x) : Hit Q k t := by
  induction h with
  | k e => exact .k (e.imp (f _) (f _))
  | s e => exact .s (e.imp (f _) (Or.imp (f _) (f _)))
  | i e => exact .i (f _ e)
  | left _ ih => exact .left ih

theorem Hit.forbidden (h : Hit P k t) (g : Good B t) (f : ∀ u, Good B u → ¬ P u) : False := by
  induction h with
  | k e => exact e.elim (f _ g.fn.arg) (f _ g.arg)
  | s e => exact e.elim (f _ g.fn.fn.arg) (Or.elim · (f _ g.fn.arg) (f _ g.arg))
  | i e => exact f _ g.arg e
  | left _ ih => exact ih g.fn

theorem Lower.hits (h : Lower d) (B : List T) (k : Nat) (t : T) :
    Bdd (fun i => Hit (Tag B d i) k t) := by
  obtain ⟨D, g⟩ := Good.cover t
  obtain ⟨N, r⟩ := h.rare (B ++ D)
  refine ⟨N, fun i e => Nat.not_le.mp fun le => ?_⟩
  exact (e.mono fun _ q => q.mono (List.subset_append_left B D)).forbidden
    (g.mono (List.subset_append_right ..)) (r i le)

private theorem Pending.atK (p : Pending P k (K ⬝ a ⬝ b)) : Hit P k (K ⬝ a ⬝ b) := by
  cases p with
  | here g => exact .k (.inr g)
  | left g =>
    cases g with
    | here f => exact .k (.inl f)
    | left f => cases f

private theorem Pending.atS (p : Pending P k (S ⬝ a ⬝ b ⬝ c)) : Hit P k (S ⬝ a ⬝ b ⬝ c) := by
  cases p with
  | here g => exact .s (.inr (.inr g))
  | left g =>
    cases g with
    | here f => exact .s (.inr (.inl f))
    | left f =>
      cases f with
      | here e => exact .s (.inl e)
      | left e => cases e

private theorem Pending.atI (p : Pending P k (I ⬝ a)) : Hit P k (I ⬝ a) := by
  cases p with
  | here g => exact .i g
  | left g => cases g

/-- The pending argument is consumed or remains literally unchanged. -/
theorem Pending.step (p : Pending P k t) (h : Head t u) (f : ¬ Hit P k t) :
    Pending P k u := by
  induction h generalizing k with
  | k => exact (f p.atK).elim
  | s => exact (f p.atS).elim
  | i => exact (f p.atI).elim
  | left _ ih =>
    cases p with
    | here g => exact .here g
    | left g => exact .left (ih g fun e => f (.left e))

/-- A selected event necessarily consumes this pending argument. -/
theorem Pending.hit (p : Pending P k t) (h : Hit Q k t) : Hit P k t := by
  induction h with
  | k => exact p.atK
  | s => exact p.atS
  | i => exact p.atI
  | left _ ih => cases p with | left g => exact .left (ih g)

/-- Two tests at the same pending position have a common witness. -/
theorem Pending.same (h : Pending P k t) (g : Pending Q k t) : ∃ a, P a ∧ Q a := by
  induction h with
  | here e => cases g with | here f => exact ⟨_, e, f⟩
  | left _ ih => cases g with | left f => exact ih f

theorem Ctx.focus {p : Ctx} (h : Ctx.Good B p) (le : p.depth ≤ d) (i : Nat) :
    Focus (Tag B d i) p.trailing (p.plug (marker i)) := by
  induction p with
  | hole => exact .inl (.k (.inr (.inl (.refl _))))
  | left p a ih =>
    change p.depth + 1 ≤ d at le
    rcases ih h.1 (by omega) with e | g
    · exact .inl (.left e)
    · exact .inr (.left g)
  | right a p =>
    exact .inr (.here (.inr ⟨p.depth, le, _, .refl, Ctx.spot h.1 _⟩))

/-- No event with a tag excluded from B-controlled terms is skipped here. -/
structure Quiet (B : List T) (t u : T) : Prop where
  head : Head t u
  silent : ∀ ⦃P : T → Prop⦄ ⦃k⦄, (∀ x, Good B x → ¬ P x) → ¬ Hit P k t

theorem Quiet.local (h : Head t u) (g : Good B t) : Quiet B t u :=
  ⟨h, fun _ _ f e => e.forbidden g f⟩

theorem Quiet.left (h : Quiet B t u) (a : T) : Quiet B (t ⬝ a) (u ⬝ a) := by
  refine ⟨.left h.head, ?_⟩
  intro P k f e
  have g := h.head
  cases e with
  | k => cases g with | left x => cases x
  | s => cases g with | left x => cases x with | left x => cases x
  | i => cases g
  | left x => exact h.silent f x

end WeakCL
