import EHKP.Fibres
import EHKP.Pass

/-!
# Separation of the common predecessors

Each orbit of B has cofinal observations with a bare final argument x.
Factorization of β-reductions from the body of Z excludes this shape, even
when the parameter itself contains free occurrences of x.
-/

namespace EHKP

open Statman Statman.Hole

namespace Fibres

variable {p t u : T} {as : List T}

/-! ## Cofinal observations of B -/

/-- Normalize every S S before taking complete developments. -/
private theorem op_word (t : T) (a : Op) :
    ∃ as, Word as ∧ Red (a.apply t) (spine t as) := by
  cases a with
  | delta => exact ⟨[δ], .cons (.give 0 0) (.nil _), .refl⟩
  | scott k =>
    have path : Path 1 (List.replicate k S) 1 := by
      induction k with
      | zero => exact .nil _
      | succ k ih => exact .cons (.give 1 0) ih
    refine ⟨D 1 :: (List.replicate k S ++ [I]), .cons (.give 0 1) (path.snoc (.pop 0)), ?_⟩
    rw [spine, spine_snoc]
    exact ((ss.right t).spine _).left _

theorem run_word (t : T) (us : List Op) :
    ∃ as, Word as ∧ Red (run t us) (spine t as) := by
  induction us generalizing t with
  | nil => exact ⟨[], .nil _, .refl⟩
  | cons a us ih =>
    obtain ⟨as, w, h⟩ := op_word t a
    obtain ⟨bs, z, g⟩ := ih (a.apply t)
    refine ⟨as ++ bs, w.append z, ?_⟩
    rw [spine_append]
    exact g.trans (h.spine bs)

private theorem dev_spine (h : ∀ b, t ≠ .lam b) (n : ∀ a ∈ as, Normal a) :
    (spine t as).dev = spine t.dev as := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih =>
    have fix : a.dev = a := (n a (List.mem_cons_self ..)).par (Par.refl a).triangle
    have e : (t ⬝ a).dev = t.dev ⬝ a := by
      cases t with
      | lam => exact (h _ rfl).elim
      | var | app => exact congrArg _ fix
    rw [spine, ih (by intro b e; cases e) (fun u hu => n u (List.mem_cons_of_mem _ hu)), e]
    rfl

private theorem dev_B (f : T) : Hs (B.dev ⬝ f) (f ⬝ (B ⬝ f)) :=
  .step (.left .root) (.single (H.delta₂ B f))

/-- The only active redex in the observation is the initial pair of codes.
    The pending word passes the observation back to its original state. -/
private theorem dev_obs (w : Word as) :
    Red (spine B as ⬝ x).dev (x ⬝ (spine B as ⬝ x)) := by
  have n : ∀ a ∈ as ++ [x], Normal a := by
    intro a h
    rcases List.mem_append.mp h with e | e
    · exact Path.normal w a e
    · rw [List.mem_singleton.mp e]
      exact .var
  rw [← spine_snoc, dev_spine (by intro b h; cases h) n, spine_snoc, spine_snoc]
  cases as with
  | nil => exact (dev_B x).red
  | cons a as =>
    exact (((dev_B a).spine as).left x).red.trans (Path.release w (B ⬝ a) x).red

private theorem cofinal_pref (step : Red t.dev (x ⬝ t)) (h : Red t u) :
    ∃ n, Red u (pref x n t) := by
  have next (n : Nat) : Red (pref x n t).dev (pref x (n+1) t) := by
    induction n with
    | zero => exact step
    | succ n ih => exact ih.right x
  let P (a : T) := ∃ n, Red a (pref x n t)
  suffices ∀ {a b}, Red a b → P a → P b from this h ⟨0, .refl⟩
  intro a b r ha
  induction r with
  | refl => exact ha
  | step d _ ih =>
    obtain ⟨n, e⟩ := ha
    obtain ⟨_, f, g⟩ := e.strip d
    exact ih ⟨n+1, f.trans (g.triangle.red.trans (next n))⟩

/-! ## No bare final observer from Z -/

/-- Throughout the head cycle the final argument is either the forwarder
    or the recursive call. This only inspects the spine outside the marker. -/
private theorem last_arg (h : Hs (body p x) t) :
    ∃ u v, t = u ⬝ v ∧ (v = eta x ∨ v = body p x) := by
  rcases h with _ | ⟨d, h⟩
  · exact ⟨_, _, rfl, .inl rfl⟩
  rw [d.det (.left (.left .root))] at h
  rcases h with _ | ⟨d, h⟩
  · exact ⟨_, _, rfl, .inl rfl⟩
  rw [d.det (.left .root)] at h
  rcases h with _ | ⟨d, h⟩
  · exact ⟨_, _, rfl, .inl rfl⟩
  rw [d.det (H.delta₂ (code ⬝ code ⬝ marker p x) (eta x))] at h
  rcases h with _ | ⟨d, h⟩
  · exact ⟨_, _, rfl, .inr rfl⟩
  rw [d.det (show H (eta x ⬝ body p x) (x ⬝ body p x) from .root)] at h
  rcases h with _ | ⟨d, _⟩
  · exact ⟨_, _, rfl, .inr rfl⟩
  · exact d.not_x.elim

private theorem no_bare {n : Nat} (h : Red (body p x) (pref x n (t ⬝ x))) : False := by
  induction n with
  | zero =>
    obtain ⟨_, hs, f⟩ := h.factor
    obtain ⟨_, _, rfl, e⟩ := last_arg hs
    rcases f with _ | _ | ⟨_, z⟩
    rcases e with rfl | rfl
    · obtain ⟨_, e, _⟩ := z.lam_inv
      cases e
    · obtain ⟨_, _, e, _⟩ := last_arg z.head_var
      cases e
  | succ n ih =>
    obtain ⟨_, hs, g⟩ := h.head_x
    obtain ⟨_, _, e, f⟩ := last_arg hs
    cases e
    rcases f with rfl | rfl
    · obtain ⟨_, e, _⟩ := g.lam_inv
      cases n <;> cases e
    · exact ih g

end Fibres

open Fibres

/-- Separation holds for every normalized generator word, including the empty one. -/
theorem Z_ne_spine_B (p : T) {as : List T} (w : Word as) : ¬ Z p ≋ spine B as := by
  intro h
  have step : H (Z p ⬝ x) (body ((p.ren Nat.succ).inst x) x) := .root
  obtain ⟨_, a, b⟩ := step.eqv.symm.trans (h.left x)
  obtain ⟨_, d⟩ := cofinal_pref (dev_obs w) b
  exact no_bare (a.trans d)

theorem Z_ne_run_B (p : T) (us : List Op) : ¬ Z p ≋ run B us := by
  obtain ⟨_, w, e⟩ := run_word B us
  exact fun h => Z_ne_spine_B p w (h.trans e.eqv)

/-- Assuming freeness on B, the operation word is always determined.
    The parameter's β-class is retained exactly at the empty word. -/
theorem Z_run_eq_iff (free : ∀ u v, run B u ≋ run B v → u = v)
    (p q : T) (us vs : List Op) :
    run (Z p) us ≋ run (Z q) vs ↔ us = vs ∧ (us ≠ [] ∨ p ≋ q) := by
  constructor
  · intro h
    by_cases hu : us = []
    · subst us
      by_cases hv : vs = []
      · subst vs
        exact ⟨rfl, .inr (Z_eq_iff.mp h)⟩
      exact (Z_ne_run_B p vs (h.trans (Z_run q hv))).elim
    by_cases hv : vs = []
    · subst vs
      exact (Z_ne_run_B q us (h.symm.trans (Z_run p hu))).elim
    exact ⟨free us vs (((Z_run p hu).symm.trans h).trans (Z_run q hv)), .inl hu⟩
  · rintro ⟨rfl, g⟩
    by_cases hu : us = []
    · subst us
      exact Z_eq_iff.mpr (g.resolve_left (fun e => e rfl))
    exact (Z_run p hu).trans (Z_run q hu).symm

end EHKP
