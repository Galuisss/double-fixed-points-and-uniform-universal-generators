import EHKP.Free

/-! Preservation of fixed points by arbitrary words, stated for ordinary β. -/

namespace EHKP
open Statman

variable {y : T} {as : List T}

/-- To expose two unary outputs, the operator must first become an abstraction.
Until that happens the last argument remains the bare test variable. -/
private theorem exposes_binder {t u : T} (h : Red (t ⬝ x) (x ⬝ (x ⬝ u))) :
    ∃ b, Red t (.lam b) := by
  generalize src : t ⬝ x = p at h
  generalize dst : x ⬝ (x ⬝ u) = q at h
  induction h generalizing t with
  | refl => cases (T.app.inj (src.trans dst.symm)).2
  | step d _ ih =>
    rw [← src] at d
    cases d with
    | app f a =>
      cases a
      obtain ⟨b, e⟩ := ih rfl dst
      exact ⟨b, .step f e⟩
    | beta => exact ⟨_, .refl⟩

private theorem observe_binder {t : T} (h : Red y (.lam t)) :
    Red (y.ren Nat.succ ⬝ x) t := by
  have e := Red.beta (t.ren (upRen Nat.succ)) x
  have idSub : (fun i => ext x T.var (upRen Nat.succ i)) = T.var := by
    funext i
    cases i <;> rfl
  rw [T.inst, T.sub_ren, idSub, T.sub_id] at e
  exact ((h.ren Nat.succ).left x).trans e

/-- The fresh-variable and δ equations agree for arbitrary finite terms. -/
theorem delta_fresh_iff (y : T) :
    δ ⬝ y ≋ y ↔ y.ren Nat.succ ⬝ x ≋ x ⬝ (y.ren Nat.succ ⬝ x) := by
  constructor
  · intro h
    exact ((h.symm.ren Nat.succ).left x).trans (Hs.delta _ _).eqv
  · intro h
    obtain ⟨_, e⟩ := Obs.of_fixed h 2
    obtain ⟨_, f⟩ := exposes_binder e
    obtain ⟨v, g, eq⟩ := Hole.red_lift f
    cases v with
    | var | app => cases eq
    | lam b =>
      exact (H.delta₁ y).eqv.trans
        ((h.symm.trans (observe_binder g).eqv).lam.trans g.eqv.symm)

/-- Transfer the seed equation through the word at an arbitrary argument. -/
theorem Word.fixed_at (w : Word as) (h : δ ⬝ y ≋ y) (a : T) :
    spine y as ⬝ a ≋ a ⬝ (spine y as ⬝ a) := by
  have g (b : T) := (h.symm.left b).trans (Hs.delta y b).eqv
  cases as with
  | nil => exact g a
  | cons b bs => exact (((g b).spine bs).left a).trans (Path.release w (y ⬝ b) a).eqv

theorem Word.fixed_open (w : Word as) (h : δ ⬝ y ≋ y) :
    δ ⬝ spine y as ≋ spine y as := by
  apply (delta_fresh_iff _).mpr
  have same : as.map (T.ren Nat.succ) = as :=
    (List.map_congr_left (l := as) (g := id)
      (fun a ha => (w.closed a ha).ren Nat.succ)).trans (List.map_id _)
  rw [spine_ren, same]
  exact w.fixed_at (h.ren Nat.succ) x

/-- Shifting an open seed reserves index zero for a fresh test variable. -/
theorem delta_fixed_conv_iff_open (y : T) :
    Conv (δ ⬝ y) y ↔ Conv (y.ren Nat.succ ⬝ x) (x ⬝ (y.ren Nat.succ ⬝ x)) := by
  rw [conv_iff, conv_iff, delta_fresh_iff]

/-- Words preserve the fixed-point equation even for open seeds. -/
theorem Word.preserves (w : Word as) (h : Conv (δ ⬝ y) y) :
    Conv (δ ⬝ spine y as) (spine y as) :=
  (w.fixed_open h.eqv).conv

/-- The same preservation statement with the fresh test on both sides. -/
theorem Word.preserves_fresh (w : Word as)
    (h : Conv (y.ren Nat.succ ⬝ x) (x ⬝ (y.ren Nat.succ ⬝ x))) :
    Conv ((spine y as).ren Nat.succ ⬝ x) (x ⬝ ((spine y as).ren Nat.succ ⬝ x)) :=
  (delta_fixed_conv_iff_open _).mp (w.preserves ((delta_fixed_conv_iff_open y).mpr h))

/-- A closed weak fpc still exposes every finite prefix after a word. -/
theorem Word.preserves_weak (w : Word as) (h : OrdWeak y) : OrdWeak (spine y as) :=
  ordWeak_iff.mpr (w.weak (ordWeak_iff.mp h))

end EHKP
