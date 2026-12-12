import Uniform.Image

/-!
# Representing β-saturated sets of closed terms

The positive enumeration hypothesis supplies a closed λ-program computing
the literal terms of a sequence from the iterates Jⁱ Z. The empty set is
included separately.
-/

namespace Uniform

open Statman T

/-- Stability under β-conversion among closed terms. -/
def Saturated (s : T → Prop) : Prop :=
  ∀ ⦃a b : T⦄, s a → b.Closed → Conv a b → s b

/-- A single λ-program produces each prescribed output by directed reduction. -/
def Enumerates (e : T) (f : Nat → T) : Prop :=
  e.Closed ∧ ∀ i, Steps Beta (e ⬝ num i) (f i)

def LambdaEnumerable (s : T → Prop) : Prop :=
  (∀ a, ¬ s a) ∨ ∃ (e : T) (f : Nat → T), Enumerates e f ∧
    ∀ a, s a ↔ ∃ i, f i = a

variable {s : T → Prop} {e a p q : T} {f : Nat → T}

theorem Enumerates.closed (h : Enumerates e f) (i : Nat) : (f i).Closed :=
  (red_iff_betaSteps.mpr (h.2 i)).closed (h.1.app (num_closed i))

theorem LambdaEnumerable.closed (h : LambdaEnumerable s) (ha : s a) : a.Closed := by
  rcases h with empty | ⟨_, _, he, range⟩
  · exact (empty a ha).elim
  · obtain ⟨i, rfl⟩ := (range a).mp ha
    exact he.closed i

theorem Enumerates.compiled (h : Enumerates e f) (i : Nat) :
    Red ((compile e).term ⬝ num i) (f i) :=
  ((compile_red h.1).left _).trans (red_iff_betaSteps.mpr (h.2 i))

/-- Nonempty case. The representation is unchanged throughout the cycle. -/
theorem representRange (hs : Saturated s) (he : Enumerates e f)
    (range : ∀ a, s a ↔ ∃ i, f i = a)
    (hp : Steps Beta (one (compile e)) p) (hq : Steps Beta (one (compile e)) q) (a : T) :
    s a ↔ Steps Beta q (lam p ⬝ a) := by
  rw [← red_iff_betaSteps,
    exactReducts _ (red_iff_betaSteps.mpr hp) (red_iff_betaSteps.mpr hq)]
  constructor
  · intro ha
    obtain ⟨i, rfl⟩ := (range a).mp ha
    exact ⟨i, he.compiled i⟩
  · rintro ⟨i, h⟩
    have ha := h.closed ((compile e).term_closed.app (num_closed i))
    have c := (he.compiled i).eqv.symm.trans h.eqv
    exact hs ((range (f i)).mpr ⟨i, rfl⟩) ha c.conv

theorem representEmpty (p a : T) : ¬ Steps Beta (lam x) (p ⬝ a) := by
  intro h
  obtain ⟨_, he, _⟩ := (red_iff_betaSteps.mpr h).lam_inv
  cases he

/-- A single closed M represents the set by Q = M and P = λz.M. -/
theorem representEnumerable (hs : Saturated s) (hen : LambdaEnumerable s) :
    ∃ m : T, m.Closed ∧ redexes m ≤ 1 ∧
      (∀ u, Steps Beta m u → Steps Beta u m) ∧
      ∀ a, s a ↔ Steps Beta m (lam m ⬝ a) := by
  rcases hen with empty | ⟨e, _, he, range⟩
  · refine ⟨lam x, Nat.zero_lt_succ _, Nat.zero_le _, ?_, ?_⟩
    · intro u h
      obtain ⟨b, rfl, d⟩ := (red_iff_betaSteps.mpr h).lam_inv
      rw [d.var_inv]
      exact .refl
    · intro a
      exact iff_of_false (empty a) (representEmpty _ _)
  · refine ⟨one (compile e), Cycle.one_closed _, Nat.le_of_eq (Cycle.one_count _), ?_,
      representRange hs he range .refl .refl⟩
    intro u h
    exact red_iff_betaSteps.mp (Cycle.recurrent_one _ (red_iff_betaSteps.mpr h))

theorem representEnumerableContext (hs : Saturated s) (hen : LambdaEnumerable s) :
    ∃ (m : T) (c : Ctx), m.Closed ∧ c ≠ .hole ∧
      (∀ a, s a ↔ Steps Beta m (c.plug a)) ∧ ∀ a, Beta (c.plug a) m := by
  obtain ⟨m, hm, _, _, spec⟩ := representEnumerable hs hen
  exact ⟨m, outputContext m, hm, outputContext_proper m, spec, outputContext_return hm⟩

/-- A saturated property of the images holds for every right argument. -/
theorem imageGenerator_saturated (he : e.Closed) (hs : Saturated s)
    (inside : ∀ p : T, p.Closed → s (e ⬝ p))
    (h : Steps Beta (imageGenerator e) (lam (imageGenerator e) ⬝ a)) : s a := by
  obtain ⟨ha, p, hp, d⟩ := imageGenerator_only he h
  exact hs (inside p hp) ha d.symm.conv

/-- Specialization to closed fixed-point combinators at the fresh variable x. -/
theorem imageGenerator_fixed (he : e.Closed)
    (fixed : ∀ p : T, p.Closed → Conv (e ⬝ p ⬝ x) (x ⬝ (e ⬝ p ⬝ x)))
    (h : Steps Beta (imageGenerator e) (lam (imageGenerator e) ⬝ a)) :
    a.Closed ∧ Conv (a ⬝ x) (x ⬝ (a ⬝ x)) := by
  obtain ⟨ha, p, hp, d⟩ := imageGenerator_only he h
  have c := d.left x
  exact ⟨ha, ((c.trans (fixed p hp).eqv).trans (c.symm.right x)).conv⟩

end Uniform
