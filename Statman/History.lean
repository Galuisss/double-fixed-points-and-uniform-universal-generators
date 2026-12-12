import Statman.Cuts

namespace Statman

/-- All weak cuts at this event are within the given bound. -/
def Fits (d : Nat) (p : T) := ∀ i, Cut p i → i ≤ d

/-- A forward description of a finite observation with a guard on each head step. -/
inductive Route (guard : T → Prop) : T → Nat → T → Prop
  | init {a} : Route guard a 0 a
  | head {n a b c} : H a b → guard a → Route guard b n c → Route guard a n c
  | emit {n a b} : Route guard a n b → Route guard (x ⬝ a) (n+1) b

variable {n m k d N r : Nat} {a b c t u v : T} {g f : T → Prop}

theorem Route.append (h : Route g a n b) (e : Route g b m c) :
    Route g a (n+m) c := by
  induction h with
  | init => simpa using e
  | head h hg _ ih => exact .head h hg (ih e)
  | emit _ ih => rw [Nat.succ_add]; exact .emit (ih e)

theorem Route.mono (h : Route g a n b) (e : ∀ t, g t → f t) : Route f a n b := by
  induction h with
  | init => exact .init
  | head h hg _ ih => exact .head h (e _ hg) ih
  | emit _ ih => exact .emit ih

theorem Trace.route (h : Trace t n a) : Route (fun _ => True) t n a := by
  induction h with
  | init => exact .init
  | head _ e ih => exact ih.append (.head e trivial .init)
  | emit _ ih => exact ih.append (.emit .init)

/-- An event in any strictly earlier layer was visited by the route. -/
theorem Route.prior (h : Route g t n a) (e : Route f t m u)
    (step : H u v) (hm : m < n) : g u := by
  induction h generalizing m with
  | init => omega
  | head h hg _ ih =>
    cases e with
    | init => exact hg
    | head h' _ e => cases h.det h'; exact ih e hm
    | emit => exact h.not_x.elim
  | emit _ ih =>
    cases e with
    | init => exact step.not_x.elim
    | head h => exact h.not_x.elim
    | emit e => exact ih e (by omega)

structure Seen (l : L) (n d : Nat) (u : L) : Prop where
  trace : LTrace l n u
  route : Route (Fits d) l.erase n u.erase

variable {l y z : L}

theorem Seen.head (h : Seen l n d y) (e : LH r y z) (f : Fits d y.erase) :
    Seen l n d z := ⟨h.trace.head e, h.route.append (.head e.erase f .init)⟩

theorem Seen.mono (h : Seen l n d y) (hd : d ≤ k) : Seen l n k y :=
  ⟨h.trace, h.route.mono fun _ he i g => Nat.le_trans (he i g) hd⟩

theorem Seen.emit {p j : Nat} (h : Seen l n d (.app p (.var j 0) y)) :
    Seen l (n+1) d y := ⟨h.trace.emit, h.route.append (.emit .init)⟩

/-- A head event of rank at least N within one of its running maximum.
    The guard bounds every previous event and the current one. -/
def NearRecord (l : L) (N : Nat) : Prop :=
  ∃ n a r b k, Seen l n (k+1) a ∧ LH r a b ∧ N ≤ r ∧
    Cut a.erase k ∧ Fits (k+1) a.erase

/-- The stack gain from a retained high event is incompatible with the history. -/
theorem Seen.low (h : Seen l n (k+1) y) (e : LH r y z)
    (he : Earlier l N) (hc : Cut y.erase k) : r < N := by
  apply Nat.lt_of_not_ge
  intro hr
  obtain ⟨_, _, _, i, hi, u, v, w, hw⟩ := he h.trace e hr hc
  have := h.route.prior u.route v hi i w
  omega

end Statman
