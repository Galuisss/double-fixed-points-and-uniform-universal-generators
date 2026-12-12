import WeakCL.Head

/-!
# Projection along a deterministic head path

Two aligned states have the same head and pairwise related arguments.
A disjoint development either aligns immediately or skips a quiet head
step. For the converse direction, structural induction on the development
produces a finite prefix of quiet steps ending in alignment.
-/

namespace WeakCL

open T

inductive Spine (R : T → T → Prop) : T → T → Prop
  | atomK : Spine R K K
  | atomS : Spine R S S
  | atomI : Spine R I I
  | var {i} : Spine R (T.var i) (T.var i)
  | app {a b x y} : Spine R a b → R x y → Spine R (a ⬝ x) (b ⬝ y)

abbrev Aligned (B : List T) := Spine (Dev (Local B))

variable {R : T → T → Prop} {B : List T} {P Q : T → Prop} {a b t u v : T} {k : Nat}

namespace Spine

theorem flip (e : Spine R t u) : Spine (fun x y => R y x) u t := by
  induction e with
  | atomK => exact .atomK
  | atomS => exact .atomS
  | atomI => exact .atomI
  | var => exact .var
  | app _ h ih => exact .app ih h

theorem head (e : Spine R t u) (h : Head t v)
    (ap : ∀ ⦃a b x y⦄, R a b → R x y → R (a ⬝ x) (b ⬝ y)) :
    ∃ w, Head u w ∧ R v w := by
  induction h generalizing u with
  | k =>
    cases e with | app f _ =>
      cases f with | app g a =>
        cases g
        exact ⟨_, .k, a⟩
  | s =>
    cases e with | app f c =>
      cases f with | app g b =>
        cases g with | app r a =>
          cases r
          exact ⟨_, .s, ap (ap a c) (ap b c)⟩
  | i =>
    cases e with | app f a =>
      cases f
      exact ⟨_, .i, a⟩
  | left _ ih =>
    cases e with | app f a =>
      obtain ⟨_, g, x⟩ := ih f
      exact ⟨_, .left g, ap x a⟩

theorem hit (e : Spine R t u) (h : Hit P k t)
    (f : ∀ ⦃x y⦄, R x y → P x → Q y) : Hit Q k u := by
  induction h generalizing u with
  | k p =>
    cases e with | app g b =>
      cases g with | app r a =>
        cases r
        exact .k (p.imp (f a) (f b))
  | s p =>
    cases e with | app g c =>
      cases g with | app r b =>
        cases r with | app x a =>
          cases x
          exact .s (p.imp (f a) (Or.imp (f b) (f c)))
  | i p =>
    cases e with | app g a =>
      cases g
      exact .i (f a p)
  | left _ ih => cases e with | app g _ => exact .left (ih g)

theorem pending (e : Spine R t u) (h : Pending P k t)
    (f : ∀ ⦃x y⦄, R x y → P x → Q y) : Pending Q k u := by
  induction h generalizing u with
  | here p => cases e with | app _ a => exact .here (f a p)
  | left _ ih => cases e with | app g _ => exact .left (ih g)

end Spine

namespace Aligned

theorem refl (B : List T) (t : T) : Aligned B t t := by
  induction t with
  | K => exact .atomK
  | S => exact .atomS
  | I => exact .atomI
  | var => exact .var
  | app _ _ ih _ => exact .app ih .refl

theorem pull (e : Aligned B t u) (f : Pull P) (h : Hit P k u) : Hit P k t :=
  e.flip.hit h fun _ _ g => f g.red

theorem keep (e : Aligned B t u) (f : Stable B P) (h : Hit P k t) : Hit P k u :=
  e.hit h f.keep

theorem focus (e : Aligned B t u) (f : Pull P) (h : Focus P k u) : Focus P k t :=
  h.imp (e.pull f) fun p => e.flip.pending p fun _ _ g => f g.red

theorem forward (e : Aligned B t u) (h : Head t v) : ∃ w, Head u w ∧ Dev (Local B) v w :=
  e.head h fun _ _ _ _ g f => .app g f

theorem back (e : Aligned B t u) (h : Head u v) : ∃ w, Head t w ∧ Dev (Local B) w v :=
  e.flip.head h fun _ _ _ _ g f => .app g f

end Aligned

namespace Dev

/-- Each skipped step contracts a literal copy of a controlled redex. -/
theorem split (d : Dev (Local B) t u) :
    Aligned B t u ∨ ∃ v, Quiet B t v ∧ Dev (Local B) v u := by
  induction d with
  | refl => exact .inl (.refl ..)
  | app _ a ih _ =>
    rcases ih with p | ⟨_, q, e⟩
    · exact .inl (.app p a)
    · exact .inr ⟨_, q.left _, .app e a⟩
  | k g => exact .inr ⟨_, .local .k g.1, .refl⟩
  | s g => exact .inr ⟨_, .local .s g.1, .refl⟩
  | i g => exact .inr ⟨_, .local .i g.1, .refl⟩

/-- Finite exposure uses disjointness. In the root case there is exactly
    one skipped head step and the resulting states are identical. -/
theorem expose (d : Dev (Local B) t u) :
    ∃ w, Star (Quiet B) t w ∧ Aligned B w u := by
  induction d with
  | refl => exact ⟨_, .refl, .refl ..⟩
  | app _ a ih _ =>
    obtain ⟨_, q, e⟩ := ih
    exact ⟨_, q.map (· ⬝ _) (fun g => g.left _), .app e a⟩
  | k g => exact ⟨_, .single (.local .k g.1), .refl ..⟩
  | s g => exact ⟨_, .single (.local .s g.1), .refl ..⟩
  | i g => exact ⟨_, .single (.local .i g.1), .refl ..⟩

end Dev

end WeakCL
