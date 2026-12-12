import Statman.HoleEval

namespace Statman.Hole

def omega : T := let d := T.lam (x ⬝ x); d ⬝ d

def cut : Nat → T
  | 0 => .lam omega
  | n+1 => .lam (x ⬝ (cut n ⬝ x))

variable {m n : Nat} {u v t p q a b : T} {us vs : List T}

theorem cut_closed (n : Nat) : (cut n).Closed := by
  induction n with
  | zero => simp [cut, omega, x, T.Closed, T.Scoped]
  | succ n ih => exact ⟨Nat.zero_lt_succ _, ih.scoped 1, Nat.zero_lt_succ _⟩

theorem cut_step (n : Nat) (a : T) :
    Red (cut (n+1) ⬝ a) (a ⬝ (cut n ⬝ a)) := by
  have e := Red.beta (x ⬝ (cut n ⬝ x)) a
  simpa [cut, T.inst, x, (cut_closed n).sub] using e

theorem inst_x (h : p.Scoped 1) : p.inst x = p := by
  calc
    _ = p.sub T.var := h.sub_congr (by intro i hi; obtain rfl : i = 0 := (by omega); rfl)
    _ = p := p.sub_id

theorem open_inst_ren (h : p.Scoped 1) (a : T) (f : Nat → Nat) :
    (p.inst a).ren f = p.inst (a.ren f) := by
  unfold T.inst; rw [T.ren_sub]
  exact h.sub_congr (by intro i hi; obtain rfl : i = 0 := (by omega); rfl)

theorem open_inst_sub (h : p.Scoped 1) (a : T) (σ : Nat → T) :
    (p.inst a).sub σ = p.inst (a.sub σ) := by
  unfold T.inst; rw [T.sub_sub]
  exact h.sub_congr (by intro i hi; obtain rfl : i = 0 := (by omega); rfl)

/-- Each exposed occurrence of an open unary observer carries at least n levels. -/
inductive Approx (n : Nat) : T → T → Prop
  | var {i : Nat} : Approx n (.var i) (.var i)
  | lam {b b' : T} : Approx n b b' → Approx n (.lam b) (.lam b')
  | app {p p' q q' : T} :
      Approx n p p' → Approx n q q' → Approx n (p ⬝ q) (p' ⬝ q')
  | exposed {g a a' : T} {j : Nat} :
      g.Scoped 1 → Obs g → n ≤ j → Approx n a a' →
      Approx n (g.inst a) (cut j ⬝ a')

theorem Approx.refl (n : Nat) (u : T) : Approx n u u := by
  induction u with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik

theorem Approx.lower (h : Approx n t u) (le : m ≤ n) : Approx m t u := by
  induction h with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih ik => exact .app ih ik
  | exposed g o k _ ih => exact .exposed g o (Nat.le_trans le k) ih

theorem Approx.ren (h : Approx n t u) (f : Nat → Nat) :
    Approx n (t.ren f) (u.ren f) := by
  induction h generalizing f with
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ik => exact .app (ih _) (ik _)
  | @exposed g a a' j hg o k _ ih =>
    rw [open_inst_ren hg, T.ren_app, (cut_closed j).ren]
    exact .exposed hg o k (ih _)

theorem Approx.sub {σ τ : Nat → T} (h : Approx n t u)
    (r : ∀ i, Approx n (σ i) (τ i)) :
    Approx n (t.sub σ) (u.sub τ) := by
  induction h generalizing σ τ with
  | @var i => exact r i
  | lam _ ih =>
    apply Approx.lam
    apply ih
    intro i
    cases i with
    | zero => exact .var
    | succ i => exact (r i).ren Nat.succ
  | app _ _ ih ik => exact .app (ih r) (ik r)
  | @exposed g a a' j hg o k _ ih =>
    rw [open_inst_sub hg, T.sub_app, (cut_closed j).sub]
    exact .exposed hg o k (ih r)

theorem Approx.inst (h : Approx n t u) (r : Approx n a b) :
    Approx n (t.inst a) (u.inst b) := by
  apply h.sub
  intro i
  cases i
  · exact r
  · exact .var

theorem pw_spine (e : Pairwise Red us vs) (f : Red t u) :
    Red (spine t us) (spine u vs) := by
  induction e generalizing t u with
  | nil => exact f
  | cons h _ ih => exact ih (f.app h)

/-- Even a zero-step observation of the head variable requires one stack push.
    This pays for the single output lost when advancing a truncation. -/
theorem Eval.approx (h : Eval n t us v) (g : Approx n t u)
    (r : Pairwise (Approx n) us vs) : Red (spine u vs) v := by
  induction n generalizing t u us vs v with
  | zero => cases h
  | succ n ih =>
    have le : n ≤ n+1 := Nat.le_succ n
    have low := r.imp (fun x => x.lower le)
    cases g with
    | @var i =>
      obtain ⟨ws,rfl,e⟩ := h
      exact pw_spine (low.sync e (fun a b => ih b a .nil)) .refl
    | @app p p' q q' ep eq =>
      exact ih (vs := q' :: vs) h (ep.lower le) (.cons (eq.lower le) low)
    | @lam b c e =>
      cases low with
      | nil =>
        obtain ⟨d,rfl,f⟩ := h
        exact (ih f (e.lower le) .nil).lam
      | @cons a a' as as' f w =>
        exact ((Red.beta c a').spine as').trans (ih h ((e.lower le).inst f) w)
    | @exposed g a a' j hg og k e =>
      obtain ⟨b, hb, ob⟩ := og.head
      have sb : b.Scoped 1 := (hb.scoped hg).2
      have f := h.hs (hb.sub (ext a T.var))
      change Eval n a (b.inst a :: us) v at f
      cases j with
      | zero => omega
      | succ j =>
        have l := e.lower le
        have m : Approx n (b.inst a) (cut j ⬝ a') :=
          .exposed sb ob (Nat.le_of_succ_le_succ k) l
        exact ((cut_step j a').spine vs).trans (ih (vs := (cut j ⬝ a') :: vs) f l (.cons m low))

end Statman.Hole
