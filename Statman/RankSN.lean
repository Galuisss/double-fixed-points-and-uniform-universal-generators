import Statman.RankSyntax

namespace Statman

/- The observations need head reduction interspersed with descent into subterms.
   Every contraction raises the root rank both on its argument and on its result. -/

namespace Safe

variable {N p r : Nat} {t u : L}

theorem intro (h : ∀ u, Drop N t u → Safe N u) : Safe N t := Acc.intro t h

theorem inv (h : Safe N t) (d : Drop N t u) : Safe N u := Acc.inv h d

theorem bump (h : Safe N t) (k : Nat) : Safe N (t.bump k) := by
  induction h with
  | intro t h ih =>
    apply intro
    intro u d
    cases t with
    | var =>
      cases d with
      | head e _ => cases e
    | lam =>
      cases d with
      | head e _ => cases e
      | body => exact h _ .body
    | app =>
      cases d with
      | head e b =>
        obtain ⟨w, g, rfl⟩ := e.bump_inv k
        exact ih _ (.head g b)
      | left => exact h _ .left
      | right => exact h _ .right

theorem ren (h : Safe N t) (f : Nat → Nat) : Safe N (t.ren f) := by
  induction h generalizing f with
  | intro t _ ih =>
    apply intro
    intro u d
    cases t with
    | var =>
      cases d with
      | head e _ => cases e
    | lam =>
      cases d with
      | head e _ => cases e
      | body => rw [← L.ren_bump]; exact ih _ .body _
    | app =>
      cases d with
      | head e b =>
        obtain ⟨w, g, rfl⟩ := e.ren_inv f
        exact ih _ (.head g b) _
      | left => rw [← L.ren_bump]; exact ih _ .left _
      | right => rw [← L.ren_bump]; exact ih _ .right _

theorem var (r i : Nat) : Safe N (.var r i) := by
  apply intro
  intro u d
  cases d with
  | head e _ => cases e

theorem lam (h : Safe N t) (p : Nat) : Safe N (.lam p t) := by
  apply intro
  intro u d
  cases d with
  | head e _ => cases e
  | body => exact h.bump _

theorem app (f : Safe N t) (a : Safe N u)
    (h : ∀ {v r}, LH r (.app p t u) v → r < N → Safe N v) :
    Safe N (.app p t u) := by
  apply intro
  intro v d
  cases d with
  | head e b => exact h e b
  | left => exact f.bump _
  | right => exact a.bump _

theorem left (h : Safe N (.app p t u)) : Safe N t := by
  simpa using h.inv (.left (k := 0))

theorem right (h : Safe N (.app p t u)) : Safe N u := by
  simpa using h.inv (.right (k := 0))

theorem body (h : Safe N (.lam p t)) : Safe N t := by
  simpa using h.inv (.body (k := 0))

end Safe

namespace RankSN

private abbrev Args := List (Nat × L)

private def stack (t : L) : Args → L
  | [] => t
  | (p,u) :: a => stack (.app p t u) a

private def Good (N : Nat) (a : Args) := ∀ z ∈ a, Safe N z.2

private def Ready (N : Nat) (t : L) :=
  ∀ f k a, Good N a → Safe N (stack ((t.ren f).bump k) a)

private def VHead : L → Prop
  | .var .. => True
  | .lam .. => False
  | .app _ t _ => VHead t

variable {N p r : Nat} {t u v : L} {a : Args}

private theorem app_stack_inv (h : LH r (stack (.app p t u) a) v) :
    ∃ w, LH r (.app p t u) w ∧ v = stack w a := by
  induction a generalizing p t u with
  | nil => exact ⟨_, h, rfl⟩
  | cons z a ih =>
    obtain ⟨w, e, rfl⟩ := ih (p := z.1) (t := .app p t u) (u := z.2) h
    cases e with
    | left g => exact ⟨_, g, rfl⟩

private theorem stack_lh (h : LH r t u) (a : Args) :
    LH r (stack t a) (stack u a) := by
  induction a generalizing t u with
  | nil => exact h
  | cons z a ih => exact ih (.left (p := z.1) (a := z.2) h)

private theorem of_stack (h : Safe N (stack t a)) : Safe N t := by
  induction a generalizing t with
  | nil => exact h
  | cons z a ih => exact (ih (t := .app z.1 t z.2) h).left

private theorem stack_safe (h : Safe N t) (g : Good N a)
    (e : ∀ {v r}, LH r (stack t a) v → r < N → Safe N v) :
    Safe N (stack t a) := by
  induction a generalizing t with
  | nil => exact h
  | cons z a ih =>
    have hz := g z (List.mem_cons_self ..)
    have ha : Good N a := fun y m => g y (List.mem_cons_of_mem z m)
    refine ih (t := .app z.1 t z.2) (h.app hz ?_) ha e
    intro v r d b
    exact of_stack (e (stack_lh d a) b)

private theorem Ready.safe (h : Ready N t) : Safe N t := by
  simpa [stack] using h id 0 [] (by simp [Good])

private theorem Ready.bump (h : Ready N t) (p : Nat) : Ready N (t.bump p) := by
  intro f k a g
  rw [L.ren_bump, L.bump_bump]
  exact h _ _ _ g

private theorem Ready.ren (h : Ready N t) (f : Nat → Nat) : Ready N (t.ren f) := by
  intro q k a g
  rw [L.ren_ren]
  exact h _ _ _ g

private theorem Ready.app (h : Ready N t) (hu : Safe N u) (p : Nat) :
    Ready N (.app p t u) := by
  intro f k a g
  have h' := h f 0 ((max k p, u.ren f) :: a)
  rw [L.bump_zero] at h'
  apply h'
  intro z m
  rcases List.mem_cons.mp m with rfl | m
  · exact hu.ren f
  · exact g z m

private theorem Ready.var (p i : Nat) : Ready N (.var p i) := by
  intro f k a g
  refine stack_safe (.var _ _) g ?_
  intro v r e _
  cases a with
  | nil => cases e
  | cons z a =>
    obtain ⟨w, e, _⟩ := app_stack_inv (a := a) (p := z.1)
      (t := .var (max k p) (f i)) (u := z.2) e
    cases e with
    | left e => cases e

private theorem Ready.up {s : Nat → L} (h : ∀ i, Ready N (s i)) (i : Nat) :
    Ready N (L.up s i) := by
  cases i with
  | zero => exact .var 0 0
  | succ i => exact (h i).ren _

private theorem lh_sub_inv {s : Nat → L} (h : LH r (t.sub s) v) (e : ¬VHead t) :
    ∃ w, LH r t w ∧ v = w.sub s := by
  induction t generalizing v with
  | var => exact False.elim (e trivial)
  | lam => cases h
  | app p t u ih _ =>
    cases t with
    | var => exact False.elim (e trivial)
    | lam =>
      cases h with
      | root => exact ⟨_, .root, (L.sub_fire ..).symm⟩
      | left h => cases h
    | app =>
      cases h with
      | left h =>
        obtain ⟨w, e, rfl⟩ := ih h e
        exact ⟨_, .left e, rfl⟩

/-- A substitution can create a new head step only at a variable head.
    There the substituted term is ready to receive the entire stack. -/
private theorem sub_safe (h : Safe N t) {s : Nat → L} (hs : ∀ i, Ready N (s i)) :
    Safe N (t.sub s) ∧ (VHead t → Ready N (t.sub s)) := by
  induction h generalizing s with
  | intro t _ ih =>
    cases t with
    | var r i =>
      have h := (hs i).bump r
      exact ⟨h.safe, fun _ => h⟩
    | lam p b =>
      have h := ih _ (.body (k := 0)) (Ready.up hs)
      rw [L.bump_zero] at h
      exact ⟨h.1.lam _, fun hv => False.elim hv⟩
    | app p f u =>
      have hf := ih _ (.left (k := 0)) hs
      have hu := ih _ (.right (k := 0)) hs
      rw [L.bump_zero] at hf hu
      have hv : VHead (.app p f u) → Ready N ((L.app p f u).sub s) :=
        fun e => (hf.2 e).app hu.1 p
      by_cases e : VHead (.app p f u)
      · exact ⟨(hv e).safe, hv⟩
      refine ⟨hf.1.app (p := p) hu.1 ?_, hv⟩
      intro v r d b
      obtain ⟨w, q, rfl⟩ := lh_sub_inv (s := s) (t := .app p f u) d e
      exact (ih _ (.head q b) hs).1

private theorem applied_safe
    (next : ∀ s, r < s → s ≤ N → ∀ w, Safe N w → Ready N (w.bump s))
    (h : Safe N t) {k : Nat} (rk : r ≤ k) (g : Good N a) :
    Safe N (stack (t.bump k) a) := by
  induction h with
  | intro t pre ih =>
    have self : Safe N t := .intro pre
    refine stack_safe (self.bump k) g ?_
    intro v m e bound
    cases t with
    | var p i =>
      cases a with
      | nil => cases e
      | cons z a =>
        obtain ⟨w, e, _⟩ := app_stack_inv (a := a) (p := z.1)
          (t := .var (max k p) i) (u := z.2) e
        cases e with
        | left e => cases e
    | app p f u =>
      obtain ⟨z, ee, rfl⟩ := app_stack_inv (a := a) (p := max k p) (t := f) (u := u) e
      obtain ⟨w, d, rfl⟩ := LH.bump_inv (u := .app p f u) k ee
      exact ih _ (.head d bound)
    | lam p b =>
      cases a with
      | nil => cases e
      | cons z a =>
        obtain ⟨w, d, rfl⟩ := app_stack_inv (a := a) (p := z.1)
          (t := .lam (max k p) b) (u := z.2) e
        cases d with
        | left d => cases d
        | root =>
          have hr := next (max k p + 1) (by omega) (by omega)
          have arg := hr _ (g z (List.mem_cons_self ..))
          have body : Safe N (b.inst (z.2.bump (max k p + 1))) := by
            apply (sub_safe self.body _).1
            intro i
            cases i with
            | zero => exact arg
            | succ i => exact .var 0 i
          have result : Ready N (L.fire z.1 (max k p) b z.2) := by
            rw [L.fire, Nat.max_comm, ← L.bump_bump]
            exact hr _ (body.bump _)
          have ha : Good N a := fun y hy => g y (List.mem_cons_of_mem z hy)
          simpa only [L.ren_id, L.bump_zero] using result id 0 a ha

/-- In a permitted head step the new rank exceeds the root lower bound
    both at the substituted argument and at the contractum. -/
private theorem ready_bump (N r : Nat) (t : L) (h : Safe N t) : Ready N (t.bump r) := by
  intro f k a g
  rw [L.ren_bump, L.bump_bump]
  refine applied_safe (r := r) ?_ (h.ren f) (Nat.le_max_right k r) g
  intro s rs sn w hw
  exact ready_bump N s w hw
termination_by N - r
decreasing_by omega

private theorem ready (h : Safe N t) : Ready N t := by simpa using ready_bump N 0 t h

theorem all (N : Nat) (t : L) : Safe N t := by
  induction t with
  | var p i => exact .var _ _
  | lam p b ih => exact ih.lam p
  | app p f u hf hu => exact ((ready hf).app hu p).safe

end RankSN

theorem safe_all (N : Nat) (t : L) : Safe N t := RankSN.all N t

theorem safe_induction {N : Nat} {P : L → Prop}
    (h : ∀ t, (∀ s, Drop N t s → P s) → P t) (t : L) : P t := by
  induction safe_all N t with
  | intro t _ ih => exact h t ih

end Statman
