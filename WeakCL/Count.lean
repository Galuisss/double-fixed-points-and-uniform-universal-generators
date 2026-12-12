import WeakCL.Occurrences

/-!
# A count up to a first occurrence

Count P-events strictly before the first Q-event. An early P-event is one
strictly before any Q- or R-event. This auxiliary test detects when the
count strictly decreases under projection.
-/

namespace WeakCL

open Classical in
noncomputable def score (P : T → Prop) (k : Nat) (t : T) :=
  if Hit P k t then 1 else 0

inductive Count (k : Nat) (P Q : T → Prop) : T → Nat → Prop
  | stop {t} : Hit Q k t → Count k P Q t 0
  | next {t u n} : Head t u → ¬ Hit Q k t → Count k P Q u n →
      Count k P Q t (n + score P k t)

inductive Early (k : Nat) (P Q R : T → Prop) : T → Prop
  | found {t} : Hit P k t → ¬ Hit Q k t → ¬ Hit R k t → Early k P Q R t
  | next {t u} : Head t u → ¬ Hit Q k t → ¬ Hit R k t → Early k P Q R u →
      Early k P Q R t

variable {B : List T} {P Q R : T → Prop} {k d n m : Nat} {t u : T}

theorem score_one (h : Hit P k t) : score P k t = 1 := ite_eq_left h
theorem score_zero (h : ¬ Hit P k t) : score P k t = 0 := ite_eq_right h

theorem score_hit (g : score P k t = 1) : Hit P k t := by
  apply Classical.byContradiction
  intro h
  rw [score_zero h] at g
  cases g

theorem Aligned.score_le (e : Aligned B t u) (f : Pull P) (k : Nat) :
    score P k u ≤ score P k t := by
  by_cases h : Hit P k u
  · rw [score_one h, score_one (e.pull f h)]
    exact Nat.le_refl _
  · rw [score_zero h]
    exact Nat.zero_le _

theorem Aligned.score_eq (e : Aligned B t u) (f : Pull P) (g : Stable B P) (k : Nat) :
    score P k u = score P k t := by
  by_cases h : Hit P k t
  · rw [score_one h, score_one (e.keep g h)]
  · rw [score_zero h, score_zero (fun q => h (e.pull f q))]

theorem Count.det (p : Count k P Q t n) (q : Count k P Q t m) : n = m := by
  induction p generalizing m with
  | stop h =>
    cases q with
    | stop => rfl
    | next _ g => exact (g h).elim
  | next h g _ ih =>
    cases q with
    | stop e => exact (g e).elim
    | next e _ r =>
      cases h.det e
      rw [ih r]

theorem Count.exists_of (P : T → Prop) (h : Occurs (Hit Q k) t) : ∃ n, Count k P Q t n := by
  obtain ⟨_, p, e⟩ := h
  induction p with
  | refl => exact ⟨_, .stop e⟩
  | @cons a _ _ g _ ih =>
    by_cases f : Hit Q k a
    · exact ⟨_, .stop f⟩
    · obtain ⟨_, r⟩ := ih e
      exact ⟨_, .next g f r⟩

theorem Early.noQ (h : Early k P Q R t) : ¬ Hit Q k t := by
  cases h with
  | found _ e | next _ e => exact e

theorem Early.noFocus (h : Early k P Q R t) (f : Focus R k t) : False := by
  induction h with
  | found e _ g => exact f.elim g fun p => g (p.hit e)
  | next e _ g _ ih => exact f.elim g fun p => ih (.inr (p.step e g))

/-- Pick the index i after fixing a finite prefix through a P-event.
    The control for the later index z can still depend on i. -/
theorem Lower.early (h : Lower d) (B : List T) (e : Occurs (Hit P k) t) :
    ∃ N, ∀ i, N ≤ i → ∀ D, ∃ Z, ∀ z, Z ≤ z →
      Early k P (Tag D d z) (Tag B d i) t := by
  obtain ⟨_, p, f⟩ := e
  induction p with
  | @refl t =>
    obtain ⟨N, g⟩ := h.hits B k t
    refine ⟨N, fun i hi D => ?_⟩
    obtain ⟨Z, r⟩ := h.hits D k t
    exact ⟨Z, fun z hz => .found f (fun q => Nat.not_lt_of_ge hz (r _ q))
      (fun q => Nat.not_lt_of_ge hi (g _ q))⟩
  | @cons t _ _ a _ ih =>
    obtain ⟨N, g⟩ := h.hits B k t
    obtain ⟨M, s⟩ := ih f
    refine ⟨max N M, fun i hi D => ?_⟩
    obtain ⟨Z, r⟩ := h.hits D k t
    obtain ⟨W, b⟩ := s i (by omega) D
    refine ⟨max Z W, fun z hz => .next a ?_ ?_ (b z (by omega))⟩
    · intro q
      have := r z q
      omega
    · intro q
      have := g i q
      omega

end WeakCL
