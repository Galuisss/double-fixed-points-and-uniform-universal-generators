import WeakCL.Control

/-!
# Projection of a marker

An exceptional index is one whose payload class or shallower marker is
already accessible in a controlled argument. For every other index a
residual can meet only a sibling of the path to the marker.
-/

namespace WeakCL

open T

/-- A marker at depth n with all off-path siblings controlled. -/
inductive Spot (B : List T) (i : Nat) : Nat → T → Prop
  | here : Spot B i 0 (marker i)
  | left {n t u} : Spot B i n t → Good B u → Spot B i (n + 1) (t ⬝ u)
  | right {n t u} : Good B t → Spot B i n u → Spot B i (n + 1) (t ⬝ u)

def Visible (B : List T) (d i : Nat) (t : T) := ∃ u, Red t u ∧ Spot B i d u

/-- The predicate carried by an argument at the current induction depth. -/
def Tag (B : List T) (d i : Nat) (t : T) :=
  Conv t (payload i) ∨ ∃ n, n < d ∧ Visible B n i t

def Rare (B : List T) (d i : Nat) := ∀ t, Good B t → ¬ Tag B d i t

def Pull (P : T → Prop) := ∀ ⦃t u⦄, Red t u → P u → P t

structure Stable (B : List T) (P : T → Prop) : Prop where
  clear : ∀ t, Good B t → ¬ P t
  keep : ∀ ⦃t u⦄, Dev (Local B) t u → P t → P u

variable {B D : List T} {d n i : Nat} {a b t u : T} {p : Ctx} {P : T → Prop}

theorem Stable.shrink (h : Stable D P) (le : B ⊆ D) : Stable B P :=
  ⟨fun _ g => h.clear _ (g.mono le), fun _ _ e => h.keep (e.mono (Local.mono le))⟩

theorem Ctx.spot (h : Ctx.Good B p) (i : Nat) : Spot B i p.depth (p.plug (marker i)) := by
  induction p with
  | hole => exact .here
  | left _ _ ih => exact .left (ih h.1) h.2
  | right _ _ ih => exact .right h.2 (ih h.1)

theorem Spot.ctx (h : Spot B i n t) :
    ∃ p : Ctx, p.depth = n ∧ Ctx.Good B p ∧ p.plug (marker i) = t := by
  induction h with
  | here => exact ⟨.hole, rfl, trivial, rfl⟩
  | left _ g ih =>
    obtain ⟨p, rfl, e, rfl⟩ := ih
    exact ⟨.left p _, rfl, ⟨e, g⟩, rfl⟩
  | right g _ ih =>
    obtain ⟨p, rfl, e, rfl⟩ := ih
    exact ⟨.right _ p, rfl, ⟨e, g⟩, rfl⟩

theorem Spot.mono (h : Spot B i n t) (le : B ⊆ D) : Spot D i n t := by
  induction h with
  | here => exact .here
  | left _ g ih => exact .left ih (g.mono le)
  | right g _ ih => exact .right (g.mono le) ih

theorem Visible.mono (h : Visible B n i t) (le : B ⊆ D) : Visible D n i t := by
  obtain ⟨_, e, g⟩ := h
  exact ⟨_, e, g.mono le⟩

theorem Visible.pull (e : Red t u) (h : Visible B n i u) : Visible B n i t := by
  obtain ⟨_, f, g⟩ := h
  exact ⟨_, e.trans f, g⟩

theorem Tag.mono (h : Tag B d i t) (le : B ⊆ D) : Tag D d i t := by
  rcases h with e | ⟨n, g, f⟩
  · exact .inl e
  · exact .inr ⟨n, g, f.mono le⟩

theorem Tag.pull (B : List T) (d i : Nat) : Pull (Tag B d i) := by
  intro _ _ r h
  rcases h with e | ⟨n, g, f⟩
  · exact .inl (r.conv.trans e)
  · exact .inr ⟨n, g, f.pull r⟩

private theorem Rare.avoids (h : Rare B d i) (g : Good B t) (e : Red t u)
    (s : Spot B i n u) (lt : n < d) : False :=
  h t g (.inr ⟨n, lt, _, e, s⟩)

/-- A disjoint set of residuals preserves the depth and the control. -/
theorem Spot.project (h : Rare B d i) (s : Spot B i n t) (le : n ≤ d)
    (f : Dev (Residual B) t u) : Spot B i n u := by
  induction f generalizing n with
  | refl => exact s
  | app e g ihe ihg =>
    cases s with
    | here =>
      cases normal_K.k.red e.red
      cases (payload_normal _).red g.red
      exact .here
    | left p q => exact .left (ihe p (by omega)) (g.good q)
    | right p q => exact .right (e.good p) (ihg q (by omega))
  | k e =>
    obtain ⟨_, l, r⟩ := e
    cases r with
    | k x y =>
      cases s with
      | here => exact (h _ l.1.arg (.inl y.conv)).elim
      | right _ q => exact (h.avoids l.1.arg y q (by omega)).elim
      | left p _ =>
        cases p with
        | left v => cases v
        | right _ q => exact (h.avoids l.1.fn.arg x q (by omega)).elim
  | i e =>
    obtain ⟨_, l, r⟩ := e
    cases r with
    | i x =>
      cases s with
      | left p => cases p
      | right _ q => exact (h.avoids l.1.arg x q (by omega)).elim
  | s e =>
    obtain ⟨_, l, r⟩ := e
    cases r with
    | s x y z =>
      cases s with
      | right _ q => exact (h.avoids l.1.arg z q (by omega)).elim
      | left p _ =>
        cases p with
        | right _ q => exact (h.avoids l.1.fn.arg y q (by omega)).elim
        | left v _ =>
          cases v with
          | left w => cases w
          | right _ q => exact (h.avoids l.1.fn.fn.arg x q (by omega)).elim

theorem Visible.project (h : Rare B d i) (f : Dev (Local B) t u) (e : Visible B n i t)
    (le : n ≤ d) : Visible B n i u := by
  obtain ⟨_, g, q⟩ := e
  obtain ⟨_, r, s⟩ := (f.mono (Local.residual B)).strip (Residual.hereditary B) g
  exact ⟨_, r, q.project h le s⟩

theorem Visible.bridge (h : Rare B d i) (f : Bridge B t u) :
    Visible B d i t ↔ Visible B d i u := by
  induction f with
  | refl => exact Iff.rfl
  | dev e => exact ⟨fun g => g.project h e (Nat.le_refl _), Visible.pull e.red⟩
  | symm _ ih => exact ih.symm
  | trans _ _ g r => exact g.trans r

theorem Rare.stable (h : Rare B d i) : Stable B (Tag B d i) := by
  refine ⟨h, ?_⟩
  intro t u e g
  rcases g with f | ⟨n, lt, r⟩
  · exact .inl (e.red.conv.symm.trans f)
  · exact .inr ⟨n, lt, r.project h e (Nat.le_of_lt lt)⟩

end WeakCL
