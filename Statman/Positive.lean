import Statman.Back

namespace Statman

variable {m n i : Nat} {p q t a b u v w : T}

/-- Run one more copy of the two-argument combinator around the observation. -/
def plug (t d : T) := t.sub (ext d T.var)
def wrap (t : T) := plug t δ ⬝ x

@[simp] theorem plug_app (p q d : T) :
    plug (p ⬝ q) d = plug p d ⬝ plug q d := rfl
@[simp] theorem plug_x (d : T) : plug x d = d := rfl
theorem T.Closed.plug (h : p.Closed) (d : T) : Statman.plug p d = p := h.sub _

theorem wrap_closed_app (h : p.Closed) : wrap (p ⬝ x) = p ⬝ δ ⬝ x := by
  simp [wrap, h.plug]

def supply (a : T) : T := .lam (.var 0 ⬝ (a.ren Nat.succ ⬝ .var 0))

theorem H.delta₁ (a : T) : H (δ ⬝ a) (supply a) := .root

theorem H.delta₂ (a b : T) : H (supply a ⬝ b) (b ⬝ (a ⬝ b)) := by
  have e : H (supply a ⬝ b) ((T.var 0 ⬝ (a.ren Nat.succ ⬝ .var 0)).inst b) := .root
  simpa [T.inst, T.sub_ren] using e

theorem Hs.delta (a b : T) : Hs (δ ⬝ a ⬝ b) (b ⬝ (a ⬝ b)) :=
  .step (.left (.delta₁ _)) (.single (.delta₂ ..))

theorem wrap_emit (u : T) : Hs (wrap (x ⬝ u)) (x ⬝ wrap u) := Hs.delta _ _

theorem H.wrap (h : H t u) : H (Statman.wrap t) (Statman.wrap u) :=
  .left (h.sub _)

theorem Red.wrap (h : Red t u) : Red (Statman.wrap t) (Statman.wrap u) :=
  (h.sub _).left _

theorem wrap_pref (n : Nat) (t : T) : Red (wrap (pref x n t)) (pref x n (wrap t)) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (wrap_emit _).red.trans (ih.right _)

theorem Obs.wrap (h : Obs t) : Obs (Statman.wrap t) := by
  intro k
  obtain ⟨u, e⟩ := h k
  exact ⟨_, e.wrap.trans (wrap_pref k u)⟩

theorem Obs.plug_weak (h : Obs t) (sc : t.Scoped 1)
    (cl : a.Closed) (e : a ≋ δ) : Weak (plug t a) := by
  refine ⟨sc.sub ?_, h.wrap.eqv ?_⟩
  · intro k hk
    have : k = 0 := by omega
    subst k
    exact cl
  · apply BEqv.left
    exact (BEqv.refl _).sub₂ (s := ext δ T.var) (r := ext a T.var)
      (by intro i; cases i; exact e.symm; exact .refl _)

theorem Weak.delta (h : Weak t) : Weak (t ⬝ δ) := by
  refine ⟨h.closed.app delta_closed, ?_⟩
  rw [← wrap_closed_app h.closed]
  exact h.obs.wrap

theorem Trace.wrap (h : Trace t n p) : Trace (Statman.wrap t) n (Statman.wrap p) := by
  induction h with
  | init => exact .init
  | head _ e ih => exact ih.head e.wrap
  | emit _ ih => exact (ih.hs (wrap_emit _)).emit

theorem H.not_x (h : H (x ⬝ t) u) : False := by
  cases h with | left e => cases e

theorem H.app_src (h : H t u) : ∃ v w, t = v ⬝ w := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem Obs.source (h : Obs p) : (∃ u, H p u) ∨ ∃ u, p = x ⬝ u := by
  obtain ⟨u, e, _⟩ := h.head
  cases e with
  | refl => exact .inr ⟨_, rfl⟩
  | step g _ => exact .inl ⟨_, g⟩

theorem Obs.app_src (h : Obs p) : ∃ u v, p = u ⬝ v := by
  rcases h.source with ⟨_, f⟩ | ⟨_, rfl⟩
  · exact f.app_src
  · exact ⟨_, _, rfl⟩

theorem Obs.closed_app_head (h : Obs (t ⬝ x)) (c : t.Closed) : ∃ u, H (t ⬝ x) u := by
  rcases h.source with e | ⟨u, f⟩
  · exact e
  · have : t = x := (T.app.inj f).1
    subst t
    exact False.elim (Nat.lt_irrefl _ c)

/-- The outside observer remains a literal free variable up to the final head step. -/
def Positive (p : T) := ∀ {n a b}, Trace p n a → H a b → ∃ u, a = u ⬝ x ∧ u.Closed

private inductive Phase : T → Prop where
  | run {t : T} : Obs t → t.Scoped 1 → Phase (wrap t)
  | pass {v : T} : Obs v → v.Scoped 1 → Phase (supply (plug v δ) ⬝ x)
  | out {v : T} : Obs v → v.Scoped 1 → Phase (x ⬝ wrap v)

private theorem Phase.head (h : Phase a) (e : H a b) : Phase b := by
  cases h with
  | @run t ht st =>
    rcases ht.source with ⟨u, hu⟩ | ⟨u, rfl⟩
    · rw [e.det hu.wrap]
      exact .run (ht.step hu) (hu.scoped st)
    · rw [e.det (.left (.delta₁ (plug u δ)))]
      exact .pass ht.out st.2
  | pass h s =>
    rw [e.det (.delta₂ ..)]
    exact .out h s
  | out => exact e.not_x.elim

private theorem Phase.emit (h : Phase (x ⬝ a)) : Phase a := by
  generalize he : x ⬝ a = u at h
  cases h with
  | run h _ =>
    obtain ⟨p,q,rfl⟩ := h.app_src
    cases he
  | pass => cases he
  | out h s => cases he; exact .run h s

theorem positive_wrap (o : Obs t) (sc : t.Scoped 1) : Positive (wrap t) := by
  intro n a b h e
  have ph : Phase a := by
    clear e
    induction h with
    | init => exact .run o sc
    | head _ f ih => exact ih.head f
    | emit _ ih => exact ih.emit
  clear h
  cases ph with
  | run h s => exact ⟨_, rfl, (h.plug_weak s delta_closed (.refl _)).closed⟩
  | pass h s =>
    have cv := (h.plug_weak s delta_closed (.refl _)).closed
    exact ⟨_, rfl, (H.delta₁ _).closed (delta_closed.app cv)⟩
  | out => exact e.not_x.elim

theorem Weak.positive (h : Weak t) : Positive (t ⬝ δ ⬝ x) := by
  rw [← wrap_closed_app h.closed]
  exact positive_wrap h.obs ⟨h.closed.scoped _, Nat.zero_lt_succ _⟩

end Statman
