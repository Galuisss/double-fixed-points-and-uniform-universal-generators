import WeakCL.Count

/-!
# Comparing two head counts

Projection can discard P-events, so the count decreases weakly. Equality
forces every early P-event to survive in the sense of `Early`. If P is
stable under the control, projection preserves the count exactly, in both
directions.
-/

namespace WeakCL

structure Comparison (B : List T) (k : Nat) (P Q R : T → Prop) (t u : T) (n m : Nat) : Prop where
  count : Count k P Q u m
  le : m ≤ n
  eq : Stable B P → m = n
  early : m = n → Early k P Q R t → Early k P Q R u

variable {B : List T} {P Q R : T → Prop} {k n m l : Nat} {t u v x y : T}

namespace Comparison

theorem refl (h : Count k P Q t n) : Comparison B k P Q R t t n n :=
  ⟨h, Nat.le_refl _, fun _ => rfl, fun _ e => e⟩

theorem trans (a : Comparison B k P Q R t u n m) (b : Comparison B k P Q R u v m l) :
    Comparison B k P Q R t v n l := by
  have f := a.le
  have g := b.le
  exact ⟨b.count, Nat.le_trans g f, fun p => (b.eq p).trans (a.eq p),
    fun e r => b.early (by omega) (a.early (by omega) r)⟩

theorem skip (a : Comparison B k P Q R u v n m) (e : Quiet B t u) :
    Comparison B k P Q R t v (n + score P k t) m := by
  have f := a.le
  refine ⟨a.count, by omega, ?_, ?_⟩
  · intro p
    rw [score_zero (e.silent p.clear), a.eq p, Nat.add_zero]
  · intro eq early
    cases early with
    | found r =>
      have := score_one r
      omega
    | next g _ _ tail =>
      cases e.head.det g
      exact a.early (by omega) tail

theorem sync (a : Comparison B k P Q R u y n m) (e : Aligned B t x)
    (h : Head t u) (g : Head x y) (f : ¬ Hit Q k t)
    (p : Pull P) (q : Pull Q) (r : Pull R) :
    Comparison B k P Q R t x (n + score P k t) (m + score P k x) := by
  have f' : ¬ Hit Q k x := fun z => f (e.pull q z)
  have le := e.score_le p k
  have lt := a.le
  refine ⟨.next g f' a.count, Nat.add_le_add lt le, ?_, ?_⟩
  · intro s
    rw [a.eq s, e.score_eq p s]
  · intro eq early
    cases early with
    | found z _ b =>
      have := score_one z
      exact .found (score_hit (by omega)) f' fun w => b (e.pull r w)
    | next z _ b tail =>
      cases h.det z
      exact .next g f' (fun w => b (e.pull r w)) (a.early (by omega) tail)

end Comparison

namespace Count

theorem project (h : Count k P Q t n) (e : Dev (Local B) t u)
    (p : Pull P) (q : Pull Q) (r : Pull R) (s : Stable B Q) :
    ∃ m, Comparison B k P Q R t u n m := by
  induction h generalizing u with
  | stop f =>
    rcases e.split with a | ⟨_, g, _⟩
    · exact ⟨0, .stop (a.keep s f), Nat.le_refl _, fun _ => rfl,
        fun _ early => (early.noQ f).elim⟩
    · exact (g.silent s.clear f).elim
  | next g f _ ih =>
    rcases e.split with a | ⟨_, b, d⟩
    · obtain ⟨_, w, z⟩ := a.forward g
      obtain ⟨_, m⟩ := ih z
      exact ⟨_, m.sync a g w f p q r⟩
    · cases g.det b.head
      obtain ⟨_, m⟩ := ih d
      exact ⟨_, m.skip b⟩

theorem walk (h : Count k P Q t n) (e : Walk B t u)
    (p : Pull P) (q : Pull Q) (r : Pull R) (s : Stable B Q) :
    ∃ m, Comparison B k P Q R t u n m := by
  induction e generalizing n with
  | refl => exact ⟨_, .refl h⟩
  | cons g _ ih =>
    obtain ⟨_, a⟩ := h.project g p q r s
    obtain ⟨_, b⟩ := ih a.count
    exact ⟨_, a.trans b⟩

theorem quiet (h : Count k P Q u n) (e : Star (Quiet B) t u)
    (p : Stable B P) (q : Stable B Q) : Count k P Q t n := by
  induction e with
  | refl => exact h
  | cons g _ ih =>
    have f := Count.next g.head (g.silent q.clear) (ih h)
    rwa [score_zero (g.silent p.clear), Nat.add_zero] at f

theorem back (h : Count k P Q u n) (e : Dev (Local B) t u)
    (p : Pull P) (q : Pull Q) (f : Stable B P) (s : Stable B Q) :
    Count k P Q t n := by
  induction h generalizing t with
  | stop g =>
    obtain ⟨_, a, b⟩ := e.expose
    exact (Count.stop (b.pull q g)).quiet a f s
  | next g z _ ih =>
    obtain ⟨_, a, b⟩ := e.expose
    obtain ⟨_, r, v⟩ := b.back g
    rw [b.score_eq p f]
    exact (Count.next r (fun w => z (b.keep s w)) (ih v)).quiet a f s

theorem bridge (e : Bridge B t u)
    (p : Pull P) (q : Pull Q) (f : Stable B P) (s : Stable B Q) :
    Count k P Q t n ↔ Count k P Q u n := by
  induction e with
  | refl => exact Iff.rfl
  | dev g =>
    refine ⟨fun h => ?_, fun h => h.back g p q f s⟩
    obtain ⟨_, a⟩ := h.project g p q q s
    rw [← a.eq f]
    exact a.count
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

end Count

/-- The first selected event at the intermediate state must carry R.
    Going through that state therefore loses at least one early P-event. -/
theorem Early.drop (early : Early k P Q R t) (h : Count k P Q t n)
    (a : Walk B t u) (b : Walk B u v) (g : Focus R k u)
    (p : Pull P) (q : Pull Q) (r : Pull R) (s : Stable B Q) :
    ∃ m, Count k P Q v m ∧ m < n := by
  obtain ⟨_, x⟩ := h.walk a p q r s
  have ne := fun eq => (x.early eq early).noFocus g
  obtain ⟨_, y⟩ := x.count.walk b p q r s
  exact ⟨_, y.count, Nat.lt_of_le_of_lt y.le (Nat.lt_of_le_of_ne x.le ne)⟩

end WeakCL
