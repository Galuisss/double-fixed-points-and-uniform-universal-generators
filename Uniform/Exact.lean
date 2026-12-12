import Uniform.Recurrence
import Statman.Consequences

/-!
# Exact right arguments

Follow the deterministic head path. At a root redex (λb) a whose body can
reduce to a closed term, the argument must be one of the program calls.
Head factorization then accounts for arbitrary reductions of its arguments.
-/

namespace Uniform

open Statman T Cycle

namespace Head

variable (e : SK) {p q r t : T}

def Allowed (t : T) : Prop :=
  ∀ {b a m : T}, t = lam b ⬝ a → Red b m → m.Closed → ∃ j, a = e.term ⬝ num j

def Safe (t u : T) : Prop := H t u ∧ Allowed e t
abbrev Path := Steps (Safe e)

theorem safe_left (d : H p q) (r : T) : Safe e (p ⬝ r) (q ⬝ r) := by
  refine ⟨.left d, ?_⟩
  intro b a m he
  cases he
  cases d

theorem path_left (d : Hs p q) (r : T) : Path e (p ⬝ r) (q ⬝ r) :=
  d.map (· ⬝ r) (fun h => safe_left e h r)

private theorem spine_closed {args : List T} (h : (spine t args).Closed) : t.Closed := by
  induction args generalizing t with
  | nil => exact h
  | cons _ _ ih => exact (ih h).left

/-- The first root event consumes h with head variable h in the body. -/
theorem handler_safe (hp : p.Closed) :
    Safe e (lam (handler e) ⬝ p) (p ⬝ Z ⬝ (stem e ⬝ bump e p)) := by
  refine ⟨handler_step e hp, ?_⟩
  intro b a m he d hm
  cases he
  obtain ⟨args, hm', _⟩ := Red.neutral_inv (i := 0)
    (args := [Z, stem e ⬝ bump e (var 2)]) d
  rw [hm'] at hm
  exact False.elim (Nat.lt_irrefl _ (spine_closed hm))

/-- A continuation-consuming operator reduces to λr.r. -/
theorem allowed_id (d : Red p (lam x)) (q : T) : Allowed e (p ⬝ q) := by
  intro b a m he hb hm
  cases he
  obtain ⟨c, hc, h⟩ := d.lam_inv
  cases hc
  obtain ⟨u, hu, g⟩ := hb.join h
  have cu := hu.closed hm
  rw [g.var_inv] at cu
  exact False.elim (Nat.lt_irrefl _ cu)

theorem consume₂ (b m r : T) (d : Red (lam (lam b) ⬝ m) (lam x)) :
    Path e (lam (lam b) ⬝ m ⬝ r) (b.sub (ext r (ext m var))) := by
  have f : H (lam (lam b) ⬝ m) ((lam b).sub (ext m var)) := .root
  rcases d.project f with h | ⟨_, h, _⟩
  · exact .step (safe_left e f r) (.single ⟨betaSub b r _, allowed_id e h r⟩)
  · cases h

/-- The K-event exposes exactly the requested argument. -/
theorem erase_wrap (j : Nat) (r : T) : Path e (wrap e j r) r := by
  refine .step (safe_left e H.root _) (.single ⟨betaSub (var 1) _ (ext r var), ?_⟩)
  intro b a m he _ _
  cases he
  exact ⟨j, rfl⟩

theorem seed_id (i j : Nat) : Red (seedAt e i ⬝ num j) (lam x) :=
  ((seedAt_reset e i).left _).trans H.root.red

theorem consume (i j : Nat) (r : T) :
    Path e (seedAt e i ⬝ num j ⬝ r) r := by
  induction i generalizing j r with
  | zero =>
    apply (consume₂ e _ _ _ (seed_id e 0 j)).trans
    simp only [sub_app, e.term_closed.sub]
    exact erase_wrap e j r
  | succ i ih =>
    apply (consume₂ e _ _ _ (seed_id e (i+1) j)).trans
    simp only [sub_app, e.term_closed.sub, (seedAt_closed e i).sub]
    exact (ih (j+1) (wrap e j r)).trans (erase_wrap e j r)

/-- A certified nonempty segment leading to a stage boundary. -/
def Ready (t : T) : Prop :=
  ∃ u, Safe e t u ∧ ∃ i, Path e u (stage e i)

theorem ready_stage (i : Nat) : Ready e (stage e i) := by
  have tail : Path e (lam (handler e) ⬝ seedAt e i) (stage e (i+1)) :=
    .step (handler_safe e (seedAt_closed e i)) (consume e i 0 _)
  have hd := path_left e (stem_head e) (seedAt e i)
  generalize h : lam (handler e) ⬝ seedAt e i = t at hd tail
  cases hd with
  | refl => cases h
  | step step path => exact ⟨_, step, i+1, path.trans tail⟩

theorem ready_step (g : Ready e p) (h : H p q) : Ready e q := by
  obtain ⟨u, ⟨f, _⟩, i, d⟩ := g
  rw [h.det f]
  cases d with
  | refl => exact ready_stage e i
  | step step tail => exact ⟨_, step, i, tail⟩

theorem allowed (g : Ready e p) (h : Hs p q) : Allowed e q := by
  induction h with
  | refl => obtain ⟨_, ⟨_, a⟩, _⟩ := g; exact a
  | step f _ ih => exact ih (ready_step e g f)

theorem upper {m a : T} (hm : m.Closed) (h : Red (stage e 0) (lam m ⬝ a)) :
    ∃ j, Red (e.term ⬝ num j) a := by
  obtain ⟨t, d, g⟩ := h.factor
  have f : Allowed e t := allowed e (ready_stage e 0) d
  cases g with
  | app h₁ h₂ =>
    cases h₁ with
    | lam h₁ =>
      obtain ⟨j, rfl⟩ := f rfl h₁ hm
      exact ⟨j, h₂⟩

end Head

/-- Both the starting point and the closed body may be arbitrary β-reducts
    of the one-redex generator. -/
theorem exactReducts (e : SK) {p q : T} (hp : Red (one e) p) (hq : Red (one e) q) (a : T) :
    Red q (lam p ⬝ a) ↔ ∃ j, Red (e.term ⬝ num j) a := by
  constructor
  · intro h
    exact Head.upper e (hp.closed (one_closed e)) ((stage_reset e 0).trans (hq.trans h))
  · rintro ⟨j, h⟩
    exact (recurrent_one e hq).trans ((generate_one e j).trans (hp.lam.app h))

theorem exactArguments (e : SK) (a : T) :
    Steps Beta (one e) (lam (one e) ⬝ a) ↔ ∃ j, Steps Beta (e.term ⬝ num j) a := by
  simpa only [red_iff_betaSteps] using exactReducts e .refl .refl a

theorem exactStageArguments (e : SK) (a : T) :
    Steps Beta (stage e 0) (lam (stage e 0) ⬝ a) ↔ ∃ j, Steps Beta (e.term ⬝ num j) a := by
  simpa only [red_iff_betaSteps] using exactReducts e (restart e) (restart e) a

end Uniform
