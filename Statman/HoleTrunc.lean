import Statman.HoleApprox

namespace Statman.Hole

variable {k m n i : Nat} {u v t p q a b : T} {us vs : List T}

theorem closed_app_abs (h : Hs (u ⬝ x) (x ⬝ v)) (c : u.Closed) :
    ∃ b, Hs u (.lam b) := by
  generalize he : u ⬝ x = s at h
  generalize hf : x ⬝ v = z at h
  induction h generalizing u with
  | refl =>
    rw [← he] at hf
    cases hf
    exact (Nat.lt_irrefl 0 c).elim
  | step f _ ih =>
    rw [← he] at f
    cases f with
    | root => exact ⟨_, .refl⟩
    | left e =>
      obtain ⟨b,g⟩ := ih (e.closed c) rfl hf
      exact ⟨b,.step e g⟩

theorem weak_abs (c : Weak u) : ∃ b, Red u (.lam b) ∧ b.Scoped 1 ∧ Obs b := by
  obtain ⟨v,h,_⟩ := c.head
  obtain ⟨b,e⟩ := closed_app_abs h c.closed
  have g := e.closed c.closed
  have o := (c.red e.red).obs.red (Red.beta b x)
  exact ⟨b,e.red,g,(inst_x g) ▸ o⟩

theorem cut_eta (n : Nat) : Red (.lam (cut n ⬝ x)) (cut n) := by
  obtain ⟨b,e⟩ : ∃ b, cut n = .lam b := by cases n <;> exact ⟨_,rfl⟩
  have c := cut_closed n
  rw [e] at c ⊢
  have f := Red.beta b x
  rw [inst_x c] at f
  exact f.lam

theorem Approx.spine {n : Nat} (e : Approx n t u) (args : List T) :
    Approx n (Statman.spine t args) (Statman.spine u args) := by
  induction args generalizing t u with
  | nil => exact e
  | cons a as ih => exact ih (.app e (.refl _ _))

/-- Replacing a weak kernel with one of its finite truncations preserves
a prescribed finite open normal form. -/
theorem finite_cut (c : Weak u) (h : Normal v) (g : Reads v)
    (e : Red (spine u us) v) : ∃ n, Red (spine (cut n) us) v := by
  obtain ⟨b,hb,sb,ob⟩ := weak_abs c
  obtain ⟨n,a⟩ := g _ (h.pull ((hb.spine us).eqv.symm.trans e.eqv))
  have f : Approx n b (cut n ⬝ x) := by
    have r : Approx n (b.inst x) (cut n ⬝ x) :=
      .exposed sb ob (Nat.le_refl n) .var
    rwa [inst_x sb] at r
  have d := a.approx ((Approx.lam f).spine us) .nil
  exact ⟨n,h.pull (((cut_eta n).spine us).eqv.symm.trans d.eqv)⟩

theorem omega_head : H omega omega := .root

theorem loop_hs (h : Hs t u) (l : H t t) : u = t := by
  induction h with
  | refl => rfl
  | step e _ ih =>
    cases l.det e
    exact ih l

theorem delta_tail (u : T) (k : Nat) :
    Red (rights (δ ⬝ u) k ⬝ x) (x ⬝ (rights u k ⬝ x)) := by
  induction k generalizing u with
  | zero => exact (Hs.delta u x).red
  | succ k ih =>
    exact (((Hs.delta u δ).red.spine (List.replicate k δ)).left x).trans
      (ih (u ⬝ δ))

theorem cut_tail (n k : Nat) :
    Red (rights (cut (n+1)) k ⬝ x) (x ⬝ (rights (cut n) k ⬝ x)) := by
  cases k with
  | zero => exact cut_step n x
  | succ k =>
    exact (((cut_step n δ).spine (List.replicate k δ)).left x).trans
      (delta_tail (cut n ⬝ δ) k)

theorem cut_empty (a : T) : Red (cut 0 ⬝ a) omega :=
  (Red.beta omega a).trans (by
    have h : omega.Closed := by simp [omega, x, T.Closed, T.Scoped]
    rw [h.inst]; exact .refl)

theorem no_obs_loop (l : H t t) : ¬ Obs t := by
  intro o
  obtain ⟨u,e,_⟩ := o.head
  have h := loop_hs e l
  rw [← h] at l
  exact l.not_x

theorem cut_not_obs (n k : Nat) : ¬ Obs (rights (cut n) k ⬝ x) := by
  induction n with
  | zero =>
    intro o
    cases k with
    | zero => exact no_obs_loop omega_head (o.red (cut_empty x))
    | succ k =>
      exact no_obs_loop (H.left (omega_head.spine (List.replicate k δ)))
        (o.red (((cut_empty δ).spine (List.replicate k δ)).left x))
  | succ n ih => exact fun o => ih (o.red (cut_tail n k)).out

theorem cut_incompatible (d : Ds us) (w : Obs v)
    (h : Red (spine (cut n) us ⬝ x) v) : False :=
  cut_not_obs n us.length ((w.expand h).eqv ((d.normalize _).left _))

end Statman.Hole
