import WeakCL.Projection

/-!
# Observations at a fixed position

A marker in a context yields a head event or a pending argument. Observations
pull back to the common source. All observations which remain pending forever
at the same position test one and the same argument.
-/

namespace WeakCL

def Occurs (F : T → Prop) (t : T) := ∃ u, Heads t u ∧ F u

variable {B : List T} {P Q F : T → Prop} {t u v : T} {k d : Nat}

namespace Occurs

theorem mono (h : Occurs P t) (f : ∀ x, P x → Q x) : Occurs Q t := by
  obtain ⟨_, e, g⟩ := h
  exact ⟨_, e, f _ g⟩

theorem prepend (h : Occurs F u) (e : Heads t u) : Occurs F t := by
  obtain ⟨_, f, g⟩ := h
  exact ⟨_, e.trans f, g⟩

theorem back (h : Occurs F u) (e : Dev (Local B) t u)
    (f : ∀ ⦃x y⦄, Aligned B x y → F y → F x) : Occurs F t := by
  obtain ⟨_, p, g⟩ := h
  induction p generalizing t with
  | refl =>
    obtain ⟨_, q, r⟩ := e.expose
    exact ⟨_, q.map id (fun h => h.head), f r g⟩
  | cons a _ ih =>
    obtain ⟨_, q, r⟩ := e.expose
    obtain ⟨_, x, s⟩ := r.back a
    exact (ih s g).prepend ((q.map id (fun h => h.head)).trans (.single x))

theorem focus (h : Occurs (Focus P k) u) (e : Red t u) (f : Pull P) :
    Occurs (Focus P k) t := by
  induction e with
  | refl => exact h
  | cons a _ ih =>
    obtain ⟨_, g⟩ := a.cover
    exact (ih h).back g fun _ _ p => p.focus f

end Occurs

theorem Heads.comparable (g : Heads t u) (h : Heads t v) : Heads u v ∨ Heads v u := by
  induction g with
  | refl => exact .inl h
  | cons a g ih =>
    cases h with
    | refl => exact .inr (.cons a g)
    | cons b h => cases a.det b; exact ih h

namespace Pending

theorem persist (p : Pending P k t) (e : Heads t u) (f : ¬ Occurs (Hit P k) t) :
    Pending P k u := by
  induction e with
  | refl => exact p
  | cons a _ ih =>
    exact ih (p.step a fun g => f ⟨_, .refl, g⟩) fun h => f (h.prepend (.single a))

theorem witness (p : Pending P k t) : ∃ x, P x ∧ Pending (fun y => y = x) k t := by
  induction p with
  | here e => exact ⟨_, e, .here rfl⟩
  | left _ ih =>
    obtain ⟨_, e, g⟩ := ih
    exact ⟨_, e, .left g⟩

/-- If P remains pending forever, every other permanently pending test
    at the same position holds of a fixed argument. -/
theorem fixed (h : Occurs (Focus P k) t) (f : ¬ Occurs (Hit P k) t) :
    ∃ a, ∀ Q, Occurs (Focus Q k) t → ¬ Occurs (Hit Q k) t → Q a := by
  obtain ⟨u, e, p | p⟩ := h
  · exact (f ⟨_, e, p⟩).elim
  obtain ⟨x, hx, g⟩ := p.witness
  have never : ¬ Occurs (Hit (fun y => y = x) k) u :=
    fun h => f ((h.mono fun _ r => r.mono fun _ he => he.symm ▸ hx).prepend e)
  refine ⟨x, ?_⟩
  rintro Q ⟨v, r, q | q⟩ d
  · exact (d ⟨_, r, q⟩).elim
  rcases e.comparable r with a | a
  · obtain ⟨_, rfl, b⟩ := (g.persist a never).same q
    exact b
  · obtain ⟨_, rfl, b⟩ := g.same (q.persist a fun h => d (h.prepend r))
    exact b

end Pending

/-- There are unboundedly many indices carried by actual events. -/
theorem Lower.events (h : Lower d)
    (many : Large (fun i => Occurs (Focus (Tag B d i) k) t)) :
    Large (fun i => Occurs (Hit (Tag B d i) k) t) := by
  by_cases ex : ∃ i, Occurs (Focus (Tag B d i) k) t ∧ ¬ Occurs (Hit (Tag B d i) k) t
  · obtain ⟨_, p, q⟩ := ex
    obtain ⟨a, f⟩ := Pending.fixed p q
    obtain ⟨N, g⟩ := h.tags B a
    exact many.tail N fun i le e => Classical.byContradiction fun r =>
      Nat.not_lt_of_ge le (g i (f _ e r))
  · exact many.mono fun i p => Classical.byContradiction fun q => ex ⟨i, p, q⟩

end WeakCL
