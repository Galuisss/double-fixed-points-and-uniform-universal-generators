import EHKP.Terms

/-!
# Replacing oversaturated occurrences of the observer

A unary observation never inspects a subterm headed by the observer with
at least two arguments. The same simulation permits filling a divergence.
-/

namespace EHKP.Inversion

open Statman Statman.Hole

variable {a b c t u v w : T} {i j k n : Nat} {ts us vs : List T}

inductive Patch : Nat → T → T → Prop
  | var {k i : Nat} : Patch k (.var i) (.var i)
  | lam {k : Nat} {b c : T} : Patch (k+1) b c → Patch k (.lam b) (.lam c)
  | app {k : Nat} {t u v w : T} :
      Patch k t u → Patch k v w → Patch k (t ⬝ v) (u ⬝ w)
  | block {k : Nat} {us : List T} {v : T} :
      2 ≤ us.length → Patch k (spine (.var k) us) v
  | loop {k : Nat} {v : T} : Patch k omega v

theorem Patch.refl (k : Nat) (t : T) : Patch k t t := by
  induction t generalizing k with
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih ig => exact .app (ih _) (ig _)

theorem omega_closed : omega.Closed := by simp [omega, x, T.Closed, T.Scoped]

theorem Patch.ren (h : Patch k t u) (f : Nat → Nat) :
    Patch (f k) (t.ren f) (u.ren f) := by
  induction h generalizing f with
  | var => exact .var
  | lam _ ih => exact .lam (ih (upRen f))
  | app _ _ ih ig => exact .app (ih f) (ig f)
  | block e =>
    rw [spine_ren]
    exact .block (by simpa)
  | loop => rw [omega_closed.ren]; exact .loop

theorem Patch.sub {σ τ : Nat → T} (h : Patch k t u)
    (s : σ k = .var i) (e : ∀ j, Patch i (σ j) (τ j)) :
    Patch i (t.sub σ) (u.sub τ) := by
  induction h generalizing i σ τ with
  | var => exact e _
  | lam _ ih =>
    apply Patch.lam
    apply ih (by rw [up_succ, s]; rfl)
    intro j
    cases j with
    | zero => exact .var
    | succ j => exact (e j).ren Nat.succ
  | app _ _ ih ig => exact .app (ih s e) (ig s e)
  | block d =>
    rw [spine_sub, T.sub_var, s]
    exact .block (by simpa)
  | loop => rw [omega_closed.sub]; exact .loop

theorem Patch.inst (h : Patch (k+1) t u) (e : Patch k a b) :
    Patch k (t.inst a) (u.inst b) := by
  apply h.sub (σ := ext a T.var) (τ := ext b T.var) (i := k) rfl
  intro j
  cases j
  · exact e
  · exact .var

theorem Patch.lam_inv (h : Patch k (.lam t) u) :
    ∃ v, u = .lam v ∧ Patch (k+1) t v := by
  generalize hs : T.lam t = a at h
  cases h with
  | lam h => cases hs; exact ⟨_, rfl, h⟩
  | block => exact (neutral_not_lam _ _ _ hs.symm).elim
  | _ => cases hs

theorem Patch.head (h : Patch k t u) (e : H t v) :
    ∃ w, Red u w ∧ Patch k v w := by
  induction h generalizing v with
  | var => cases e
  | lam => cases e
  | app l r ih _ =>
    cases e with
    | root =>
      obtain ⟨_, rfl, g⟩ := l.lam_inv
      exact ⟨_, Red.beta .., g.inst r⟩
    | left f =>
      obtain ⟨_,g,d⟩ := ih f
      exact ⟨_,g.left _,.app d r⟩
  | block => exact (neutral_not_head _ _ _ e).elim
  | loop =>
    rw [e.det omega_head]
    exact ⟨_, .refl, .loop⟩

theorem Patch.heads (h : Patch k t u) (e : Hs t v) :
    ∃ w, Red u w ∧ Patch k v w := by
  induction e generalizing u with
  | refl => exact ⟨_, .refl, h⟩
  | step f _ ih =>
    obtain ⟨_,g,d⟩ := h.head f
    obtain ⟨_,r,z⟩ := ih d
    exact ⟨_, g.trans r, z⟩

theorem Patch.var_inv (h : Patch k (.var i) u) : u = .var i := by
  generalize hs : T.var i = a at h
  cases h with
  | var => rfl
  | block d =>
    obtain ⟨_,rfl⟩ := neutral_inj (us := []) (i := i) hs
    contradiction
  | _ => cases hs

theorem Patch.out (h : Patch 0 (x ⬝ t) u) :
    ∃ v, u = x ⬝ v ∧ Patch 0 t v := by
  generalize hs : x ⬝ t = a at h
  cases h with
  | app l r => cases hs; exact ⟨_,by rw [l.var_inv]; rfl,r⟩
  | block d =>
    obtain ⟨_,rfl⟩ := neutral_inj (us := [t]) (i := 0) hs
    contradiction
  | _ => cases hs

/-- The first `n` unary layers, with an unrestricted remainder. -/
def Emits (n : Nat) (t : T) := ∃ v, Red t (pref x n v)

theorem Emits.red (h : Emits n t) (e : Red t u) : Emits n u := by
  obtain ⟨_,d⟩ := h
  obtain ⟨_,r,f⟩ := e.join d
  obtain ⟨_,rfl,_⟩ := f.pref_inv
  exact ⟨_,r⟩

theorem Emits.hs (h : Emits n t) (e : Hs t u) : Emits n u := h.red e.red

theorem Emits.expand (h : Emits n u) (e : Red t u) : Emits n t := by
  obtain ⟨_,d⟩ := h
  exact ⟨_,e.trans d⟩

theorem Emits.head (h : Emits (n+1) t) : ∃ v, Hs t (x ⬝ v) ∧ Emits n v := by
  obtain ⟨a,d⟩ := h
  rw [pref] at d
  obtain ⟨v,e,f⟩ := d.head_x
  exact ⟨v,e,a,f⟩

theorem Emits.out (h : Emits (n+1) (x ⬝ t)) : Emits n t := by
  obtain ⟨v,e,f⟩ := h.head
  cases e with
  | refl => exact f
  | step g => exact g.not_x.elim

theorem Emits.no_loop (h : Emits (n+1) t) (e : H t t) : False := by
  obtain ⟨_,r,_⟩ := h.head
  rw [← loop_hs r e] at e
  exact e.not_x

theorem Patch.emits (h : Patch 0 t u) (o : Emits n t) : Emits n u := by
  induction n generalizing t u with
  | zero => exact ⟨_, .refl⟩
  | succ n ih =>
    obtain ⟨_,e,f⟩ := o.head
    obtain ⟨_,g,r⟩ := h.heads e
    obtain ⟨_,rfl,z⟩ := r.out
    obtain ⟨_,d⟩ := ih z f
    exact ⟨_,g.trans (d.right x)⟩

theorem pw_refl {R : T → T → Prop} (h : ∀ a, R a a) (ts : List T) : Pairwise R ts ts := by
  induction ts with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (h _) ih

theorem pw_append {R : T → T → Prop} {as bs : List T}
    (h : Pairwise R ts us) (e : Pairwise R as bs) :
    Pairwise R (ts ++ as) (us ++ bs) := by
  induction h with
  | nil => exact e
  | cons g _ ih => exact .cons g ih

theorem pw_length {R : T → T → Prop} (h : Pairwise R ts us) : ts.length = us.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem pw_split {R : T → T → Prop} (h : Pairwise R ts (us ++ vs)) :
    ∃ as bs, ts = as ++ bs ∧ Pairwise R as us ∧ Pairwise R bs vs := by
  induction us generalizing ts with
  | nil => exact ⟨[],_,rfl,.nil,h⟩
  | cons _ _ ih =>
    cases h with
    | cons g e =>
      obtain ⟨_,_,rfl,d,f⟩ := ih e
      exact ⟨_ :: _,_,rfl,.cons g d,f⟩

theorem Patch.spine (h : Patch k t u) (g : Pairwise (Patch k) ts us) :
    Patch k (spine t ts) (spine u us) := by
  induction g generalizing t u with
  | nil => exact h
  | cons e _ ih => exact ih (.app h e)

/-- A finite β-reduction followed by simultaneous replacements. -/
def To (k : Nat) (t u : T) := ∃ v, Red t v ∧ Patch k v u

theorem To.refl (k : Nat) (t : T) : To k t t := ⟨_, .refl, .refl ..⟩

theorem To.pre (g : To k u v) (h : Red t u) : To k t v := by
  obtain ⟨_,e,f⟩ := g
  exact ⟨_, h.trans e, f⟩

theorem To.lam (h : To (k+1) t u) : To k (.lam t) (.lam u) := by
  obtain ⟨_,e,f⟩ := h
  exact ⟨_,e.lam,f.lam⟩

theorem To.lams (h : To (k+n) t u) : To k (lams n t) (lams n u) := by
  induction n generalizing k with
  | zero => exact h
  | succ n ih =>
    apply To.lam
    apply ih
    rwa [Nat.add_right_comm]

theorem To.app (h : To k t u) (e : To k a b) : To k (t ⬝ a) (u ⬝ b) := by
  obtain ⟨_,g,d⟩ := h
  obtain ⟨_,f,r⟩ := e
  exact ⟨_,g.app f,.app d r⟩

theorem To.spine (h : To k t u) (g : Pairwise (To k) ts us) :
    To k (spine t ts) (spine u us) := by
  induction g generalizing t u with
  | nil => exact h
  | cons e _ ih => exact ih (.app h e)

theorem To.emits (h : To 0 t u) (o : Emits n t) : Emits n u := by
  obtain ⟨_,e,f⟩ := h
  exact f.emits (o.red e)

theorem To.obs (h : To 0 t u) (o : Obs t) : Obs u := fun n => h.emits (o n)

end EHKP.Inversion
