import WeakCL.Development

/-!
# Finite control

A list represents a finite set of weak conversion classes. Control of a
term includes every subtree, control of a context includes every sibling
off the path to the hole. A controlled development checks both sides of
each contraction locally.
-/

namespace WeakCL

open T

def Represented (B : List T) (t : T) := ∃ a ∈ B, Conv t a

def Good (B : List T) : T → Prop
  | a ⬝ b => Represented B (a ⬝ b) ∧ Good B a ∧ Good B b
  | a => Represented B a

def Ctx.Good (B : List T) : Ctx → Prop
  | .hole => True
  | .left p a | .right a p => Ctx.Good B p ∧ WeakCL.Good B a

def Local (B : List T) (r : Rule) := Good B r.lhs ∧ Good B r.rhs

/-- A controlled redex, possibly after reductions in its arguments. -/
def Residual (B : List T) (r : Rule) := ∃ s, Local B s ∧ Follows s r

abbrev Walk (B : List T) := Star (Dev (Local B))

inductive Bridge (B : List T) : T → T → Prop
  | refl {a} : Bridge B a a
  | dev {a b} : Dev (Local B) a b → Bridge B a b
  | symm {a b} : Bridge B a b → Bridge B b a
  | trans {a b c} : Bridge B a b → Bridge B b c → Bridge B a c

variable {B D E : List T} {a b c x y t u : T} {p : Ctx}

theorem Represented.mono (h : Represented B t) (le : B ⊆ D) : Represented D t := by
  obtain ⟨a, ha, g⟩ := h
  exact ⟨a, le ha, g⟩

theorem Represented.conv (h : Represented B t) (e : Conv u t) : Represented B u := by
  obtain ⟨a, ha, g⟩ := h
  exact ⟨a, ha, e.trans g⟩

theorem Represented.mem (h : t ∈ B) : Represented B t := ⟨_, h, .refl _⟩

namespace Good

theorem top (h : Good B t) : Represented B t := by
  cases t with
  | app => exact h.1
  | _ => exact h

theorem fn (h : Good B (a ⬝ b)) : Good B a := h.2.1
theorem arg (h : Good B (a ⬝ b)) : Good B b := h.2.2

theorem mono (h : Good B t) (le : B ⊆ D) : Good D t := by
  induction t with
  | app _ _ f a => exact ⟨h.top.mono le, f h.fn, a h.arg⟩
  | _ => exact h.top.mono le

theorem cover (t : T) : ∃ B, Good B t := by
  induction t with
  | app x y ihx ihy =>
    obtain ⟨B, h⟩ := ihx
    obtain ⟨D, g⟩ := ihy
    exact ⟨(x ⬝ y) :: (B ++ D), .mem (by simp),
      h.mono (fun _ e => List.mem_cons_of_mem _ (List.mem_append_left _ e)),
      g.mono (fun _ e => List.mem_cons_of_mem _ (List.mem_append_right _ e))⟩
  | _ => exact ⟨[_], Represented.mem (List.mem_singleton_self _)⟩

end Good

theorem Ctx.Good.mono (h : Ctx.Good B p) (le : B ⊆ D) : Ctx.Good D p := by
  induction p with
  | hole => trivial
  | left _ _ ih | right _ _ ih => exact ⟨ih h.1, h.2.mono le⟩

theorem Ctx.cover (p : Ctx) : ∃ B, Ctx.Good B p := by
  induction p with
  | hole => exact ⟨[], trivial⟩
  | left _ a ih | right a _ ih =>
    obtain ⟨B, h⟩ := ih
    obtain ⟨D, g⟩ := WeakCL.Good.cover a
    exact ⟨B ++ D, h.mono (List.subset_append_left ..), g.mono (List.subset_append_right ..)⟩

theorem Local.mono (le : B ⊆ D) (r : Rule) (h : Local B r) : Local D r :=
  ⟨h.1.mono le, h.2.mono le⟩

theorem Local.residual (B : List T) (r : Rule) (h : Local B r) : Residual B r :=
  ⟨_, h, .refl _⟩

theorem Residual.hereditary (B : List T) : Hereditary (Residual B) := by
  intro _ _ h e
  obtain ⟨_, g, f⟩ := h
  exact ⟨_, g, f.trans e⟩

/-- Each newly formed application at an S-contraction is represented
    because the original contractum was controlled. -/
theorem Dev.good (d : Dev (Residual B) t u) (h : Good B t) : Good B u := by
  have top := h.top.conv d.red.conv.symm
  induction d with
  | refl => exact h
  | app f a ihf iha =>
    exact ⟨top, ihf h.fn (h.fn.top.conv f.red.conv.symm),
      iha h.arg (h.arg.top.conv a.red.conv.symm)⟩
  | k => exact h.fn.arg
  | i => exact h.arg
  | s e =>
    obtain ⟨_, g, r⟩ := e
    cases r with
    | s f a b =>
      exact ⟨top,
        ⟨g.2.fn.top.conv (f.conv.app b.conv).symm, h.fn.fn.arg, h.arg⟩,
        ⟨g.2.arg.top.conv (a.conv.app b.conv).symm, h.fn.arg, h.arg⟩⟩

theorem Walk.mono (h : Walk B t u) (le : B ⊆ D) : Walk D t u :=
  h.map id (fun e => e.mono (Local.mono le))

theorem Walk.red (h : Walk B t u) : Red t u := h.bind (fun e => e.red)

theorem Walk.bridge (h : Walk B t u) : Bridge B t u := by
  induction h with
  | refl => exact .refl
  | cons e _ ih => exact .trans (.dev e) ih

theorem Step.cover (e : Step true t u) : ∃ B, Dev (Local B) t u := by
  obtain ⟨B, ht⟩ := Good.cover t
  obtain ⟨D, hu⟩ := Good.cover u
  refine ⟨B ++ D, ?_⟩
  have h := ht.mono (List.subset_append_left B D)
  have g := hu.mono (List.subset_append_right B D)
  clear ht hu
  induction e with
  | k => exact .k ⟨h, g⟩
  | s => exact .s ⟨h, g⟩
  | i => exact .i ⟨h, g⟩
  | left _ ih => exact .app (ih h.fn g.fn) .refl
  | right _ ih => exact .app .refl (ih h.arg g.arg)

theorem Red.cover (h : Red t u) : ∃ B, Walk B t u := by
  induction h with
  | refl => exact ⟨[], .refl⟩
  | cons e _ ih =>
    obtain ⟨B, d⟩ := e.cover
    obtain ⟨D, g⟩ := ih
    exact ⟨B ++ D, .cons (d.mono (Local.mono (List.subset_append_left ..)))
      (g.mono (List.subset_append_right ..))⟩

namespace Bridge

theorem conv (h : Bridge B t u) : Conv t u := by
  induction h with
  | refl => exact .refl _
  | dev e => exact e.red.conv
  | symm _ ih => exact ih.symm
  | trans _ _ f a => exact f.trans a

theorem mono (h : Bridge B t u) (le : B ⊆ D) : Bridge D t u := by
  induction h with
  | refl => exact .refl
  | dev e => exact .dev (e.mono (Local.mono le))
  | symm _ ih => exact .symm ih
  | trans _ _ f a => exact .trans f a

theorem left (h : Bridge B a b) (c : T) : Bridge B (a ⬝ c) (b ⬝ c) := by
  induction h with
  | refl => exact .refl
  | dev e => exact .dev (.app e .refl)
  | symm _ ih => exact .symm ih
  | trans _ _ f a => exact .trans f a

theorem right (h : Bridge B a b) (c : T) : Bridge B (c ⬝ a) (c ⬝ b) := by
  induction h with
  | refl => exact .refl
  | dev e => exact .dev (.app .refl e)
  | symm _ ih => exact .symm ih
  | trans _ _ f a => exact .trans f a

theorem app (h : Bridge B a x) (g : Bridge B b y) : Bridge B (a ⬝ b) (x ⬝ y) :=
  (h.left b).trans (g.right x)

end Bridge

theorem Conv.cover (h : Conv t u) : ∃ B, Bridge B t u := by
  obtain ⟨_, e, g⟩ := h
  obtain ⟨B, d⟩ := e.cover
  obtain ⟨D, f⟩ := g.cover
  exact ⟨B ++ D, (d.bridge.mono (List.subset_append_left ..)).trans
    (f.bridge.mono (List.subset_append_right ..)).symm⟩

end WeakCL
