import Statman.Cuts

namespace Statman.Hole

inductive Pairwise (R : T → T → Prop) : List T → List T → Prop
  | nil : Pairwise R [] []
  | cons {p q : T} {ps qs : List T} :
      R p q → Pairwise R ps qs → Pairwise R (p :: ps) (q :: qs)

theorem Pairwise.imp {R S : T → T → Prop} {ps qs : List T}
    (h : Pairwise R ps qs) (f : ∀ {u v}, R u v → S u v) : Pairwise S ps qs := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (f e) ih

theorem Pairwise.sync {R S U : T → T → Prop} {ls ms ns : List T}
    (h : Pairwise R ls ms) (g : Pairwise S ls ns)
    (f : ∀ {u v w}, R u v → S u w → U v w) : Pairwise U ms ns := by
  induction h generalizing ns with
  | nil => cases g; exact .nil
  | cons e _ ih =>
    cases g with
    | cons e' g => exact .cons (f e e') (ih g)

theorem spine_retract {p s : T} {args : List T} {σ : Nat → T}
    (h : s.sub σ = spine p args) (hh : ∃ u, H s u) :
    ∃ c l, s = spine c l ∧ c.sub σ = p ∧ l.map (fun u => u.sub σ) = args := by
  induction args using bySnoc generalizing s with
  | nil => exact ⟨s, [], rfl, h, rfl⟩
  | snoc as a ih =>
    obtain ⟨_, hs⟩ := hh
    rw [spine_append] at h
    cases hs with
    | root =>
      simp only [spine, T.sub_app, T.app.injEq] at h
      cases as using bySnoc with
      | nil => exact ⟨_, [_], rfl, h.1, congrArg (fun v => [v]) h.2⟩
      | snoc as a =>
        rw [spine_append] at h
        exact False.elim (by cases h.1)
    | @left p₀ p₁ q e =>
      simp only [spine, T.sub_app, T.app.injEq] at h
      obtain ⟨c, l, ec, es, el⟩ := ih h.1 ⟨_, e⟩
      refine ⟨c, l ++ [q], ?_, es, ?_⟩
      · rw [spine_append, ← ec]; rfl
      · simp [el, h.2]

variable {u v t p q : T} {i j k n : Nat} {us vs : List T}

theorem neutral_not_lam (i : Nat) (us : List T) (b : T) :
    spine (.var i) us ≠ .lam b := by
  cases us using bySnoc with
  | nil => intro e; cases e
  | snoc => simp [spine_append, spine]

theorem neutral_not_head (i : Nat) (us : List T) (t : T) :
    ¬ H (spine (.var i) us) t := by
  induction us using bySnoc generalizing t with
  | nil => intro e; cases e
  | snoc us u ih =>
    rw [spine_append, spine, spine]
    generalize hs : spine (.var i) us = p
    intro h
    cases h with
    | root => exact neutral_not_lam _ _ _ hs
    | left h => subst p; exact ih _ h

theorem neutral_hs_inv (h : Hs (spine (.var i) us) t) :
    spine (.var i) us = t := by
  cases h with
  | refl => rfl
  | step g => exact (neutral_not_head _ _ _ g).elim

theorem neutral_inj (h : spine (.var i) us = spine (.var j) vs) :
    i = j ∧ us = vs := by
  induction us using bySnoc generalizing vs with
  | nil =>
    cases vs using bySnoc with
    | nil => exact ⟨T.var.inj h, rfl⟩
    | snoc => simp [spine_append, spine] at h
  | snoc us u ih =>
    rw [spine_append] at h
    cases vs using bySnoc with
    | nil => cases h
    | snoc vs v =>
      rw [spine_append] at h
      have ⟨e,f⟩ := T.app.inj h
      obtain ⟨rfl,rfl⟩ := ih e
      exact ⟨rfl, by rw [f]⟩

theorem h_or_var_or_lam (t : T) :
    (∃ u, H t u) ∨ (∃ i l, t = spine (.var i) l) ∨ (∃ b, t = .lam b) := by
  induction t with
  | var i => exact .inr (.inl ⟨i, [], rfl⟩)
  | lam b => exact .inr (.inr ⟨b, rfl⟩)
  | app p q ih _ =>
    rcases ih with ⟨u,e⟩ | ⟨i,l,rfl⟩ | ⟨b,rfl⟩
    · exact .inl ⟨_,e.left⟩
    · exact .inr (.inl ⟨i, l ++ [q], by rw [spine_append]; rfl⟩)
    · exact .inl ⟨_,.root⟩

theorem nonlam_par_inv (nlam : ∀ b, p ≠ .lam b) (h : Par (p ⬝ q) t) :
    ∃ p' q', t = p' ⬝ q' ∧ Par p p' ∧ Par q q' := by
  cases h with
  | app e f => exact ⟨_, _, rfl, e, f⟩
  | beta => exact (nlam _ rfl).elim

theorem neutral_par_inv (h : Par (spine (.var i) us) t) :
    ∃ vs, t = spine (.var i) vs ∧ Pairwise Par us vs := by
  induction us using bySnoc generalizing t with
  | nil => cases h; exact ⟨[], rfl, .nil⟩
  | snoc us u ih =>
    rw [spine_append] at h
    obtain ⟨a,b,rfl,e,f⟩ := nonlam_par_inv (neutral_not_lam _ _) h
    obtain ⟨vs,rfl,g⟩ := ih e
    refine ⟨vs ++ [b], by rw [spine_append]; rfl, ?_⟩
    clear ih e h
    induction g with
    | nil => exact .cons f .nil
    | cons h _ ih => exact .cons h ih

theorem Pairwise.comp {R S U : T → T → Prop} {ls ms ns : List T}
    (h : Pairwise R ls ms) (g : Pairwise S ms ns)
    (f : ∀ {u v w}, R u v → S v w → U u w) : Pairwise U ls ns := by
  induction h generalizing ns with
  | nil => cases g; exact .nil
  | cons a _ ih =>
    cases g with
    | cons b e => exact .cons (f a b) (ih e)

theorem neutral_red_inv (h : Red (spine (.var i) us) t) :
    ∃ vs, t = spine (.var i) vs ∧ Pairwise Red us vs := by
  generalize hu : spine (.var i) us = u at h
  induction h generalizing us with
  | refl =>
    refine ⟨us, hu.symm, ?_⟩
    clear hu
    induction us with
    | nil => exact .nil
    | cons _ _ ih => exact .cons .refl ih
  | step a _ ih =>
    rw [← hu] at a
    obtain ⟨ms,rfl,f⟩ := neutral_par_inv a
    obtain ⟨vs,e,g⟩ := ih rfl
    exact ⟨vs,e,f.comp g (fun h k => .step h k)⟩

inductive Normal : T → Prop where
  | var {i : Nat} : Normal (.var i)
  | lam {b : T} : Normal b → Normal (.lam b)
  | app {p q : T} : Normal p → (∀ b, p ≠ .lam b) → Normal q → Normal (p ⬝ q)

theorem Normal.neut (i : Nat) (us : List T) (h : ∀ a ∈ us, Normal a) :
    Normal (spine (.var i) us) := by
  induction us using bySnoc with
  | nil => exact .var
  | snoc us u ih =>
    rw [spine_append]
    exact .app (ih (fun a ha => h a (by simp [ha]))) (neutral_not_lam i us)
      (h u (by simp))

theorem Normal.par (h : Normal u) (g : Par u t) : t = u := by
  induction h generalizing t with
  | var => cases g; rfl
  | lam _ ih => cases g with | lam f => rw [ih f]
  | app _ e _ ih ig =>
    obtain ⟨p',q',rfl,f,k⟩ := nonlam_par_inv e g
    rw [ih f,ig k]

theorem Normal.red (h : Normal u) (g : Red u t) : t = u := by
  induction g with
  | refl => rfl
  | step f _ ih => cases h.par f; exact ih h

theorem Normal.pull (h : Normal u) (g : t ≋ u) : Red t u := by
  obtain ⟨v,e,f⟩ := g
  exact h.red f ▸ e

theorem Normal.delta : Normal δ :=
  .lam (.lam (.app .var (by intro; simp) (.app .var (by intro; simp) .var)))

def goal (z : T) (q p : Nat) : T := pref x p (rights z q ⬝ x)

theorem goal_normal (i q p : Nat) : Normal (goal (.var i) q p) := by
  induction p with
  | zero =>
    exact .app (.neut i _ (by
      intro a h
      exact (List.mem_replicate.mp h).2.symm ▸ Normal.delta))
      (neutral_not_lam i _) .var
  | succ p ih => exact .app .var (by intro; simp [x]) ih

end Statman.Hole
