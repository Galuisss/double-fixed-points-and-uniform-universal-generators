import EHKP.Descent

/-!
# Freeness at a fixed seed

A comparison of two words gives a complete suffix. The fixed-point
equation for this suffix supplies the one output needed by separation.
-/

namespace EHKP
open Statman

variable {y : T} {as bs ds : List T}

private theorem no_extra (cl : y.Closed) (h : y ⬝ x ≋ x ⬝ (y ⬝ x))
    (w : Word bs) (d : Word ds)
    (e : spine y (ds ++ bs) ⬝ x ≋ spine y bs ⬝ x) : ds ++ bs = bs := by
  by_cases ne : ds = []
  · rw [ne, List.nil_append]
  exact (word_separation (Weak.of_fixed cl h) d ne w (p := 1) (by decide)
    (e.trans (w.fixed cl h))).elim

/-- Even the observations at one fresh variable determine the word. -/
theorem word_observe_iff (cl : y.Closed) (h : y ⬝ x ≋ x ⬝ (y ⬝ x))
    (u : Word as) (v : Word bs) :
    spine y as ⬝ x ≋ spine y bs ⬝ x ↔ as = bs := by
  constructor
  · intro e
    have w := Weak.of_fixed cl h
    rcases suffix_compare w w u v e with ⟨ds,d,rfl⟩ | ⟨ds,d,rfl⟩
    · exact no_extra cl h v d e
    · exact (no_extra cl h u d e.symm).symm
  · rintro rfl
    exact .refl _

/-- Arbitrary-arity generator words act freely at every closed fpc. -/
theorem word_eq_iff (cl : y.Closed) (h : y ⬝ x ≋ x ⬝ (y ⬝ x))
    (u : Word as) (v : Word bs) : spine y as ≋ spine y bs ↔ as = bs :=
  ⟨fun e => (word_observe_iff cl h u v).mp (e.left x), by rintro rfl; exact .refl _⟩

/-- The seed may be open. Closing it leaves every letter of the words intact. -/
theorem word_eq_iff_open (h : δ ⬝ y ≋ y) (u : Word as) (v : Word bs) :
    spine y as ≋ spine y bs ↔ as = bs := by
  constructor
  · intro e
    let σ : Nat → T := fun _ => δ
    have cl : (y.sub σ).Closed := y.closed_sub (fun _ => delta_closed)
    have f := h.sub σ
    rw [T.sub_app,delta_closed.sub] at f
    have g := e.sub σ
    rw [closed_spine_sub _ u.closed,closed_spine_sub _ v.closed] at g
    exact (word_eq_iff cl ((delta_fixed_iff cl).mp f) u v).mp g
  · rintro rfl
    exact .refl _

/-- Freeness in terms of ordinary β-conversion, including the empty word. -/
theorem free_words (h : Conv (δ ⬝ y) y) (u : Word as) (v : Word bs) :
    Conv (spine y as) (spine y bs) ↔ as = bs :=
  conv_iff.trans (word_eq_iff_open h.eqv u v)

end EHKP
