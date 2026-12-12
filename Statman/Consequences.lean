import Statman.Descent

namespace Statman

/-- One ordinary β-contraction, including beneath abstractions. -/
inductive Beta : T → T → Prop where
  | root {b u} : Beta (.lam b ⬝ u) (b.inst u)
  | left {p p' q} : Beta p p' → Beta (p ⬝ q) (p' ⬝ q)
  | right {p q q'} : Beta q q' → Beta (p ⬝ q) (p ⬝ q')
  | lam {b b'} : Beta b b' → Beta (.lam b) (.lam b')

/-- Ordinary λβ-conversion on de Bruijn terms. -/
inductive Conv : T → T → Prop where
  | beta {a b} : Beta a b → Conv a b
  | refl {a} : Conv a a
  | symm {a b} : Conv a b → Conv b a
  | trans {a b c} : Conv a b → Conv b c → Conv a c

variable {a b c t u v w y : T} {i j m n r s : Nat}

theorem Beta.par (h : Beta a b) : Par a b := by
  induction h with
  | root => exact .beta (.refl _) (.refl _)
  | left _ ih => exact .app ih (.refl _)
  | right _ ih => exact .app (.refl _) ih
  | lam _ ih => exact .lam ih

theorem Par.betaSteps (h : Par a b) : Steps Beta a b := by
  induction h with
  | var => exact .refl
  | lam _ ih => exact ih.map T.lam (fun e => .lam e)
  | @app p p' q q' _ _ ih₁ ih₂ =>
    exact (ih₁.map (S := Beta) (· ⬝ q) (fun e => .left e)).trans
      (ih₂.map (p' ⬝ ·) (fun e => .right e))
  | @beta p p' q q' _ _ ih₁ ih₂ =>
    exact ((ih₁.map (S := Beta) (fun b => T.lam b ⬝ q) (fun e => .left (.lam e))).trans
      (ih₂.map (T.lam p' ⬝ ·) (fun e => .right e))).snoc .root

theorem red_iff_betaSteps : Red a b ↔ Steps Beta a b :=
  ⟨fun e => e.bind (fun d => d.betaSteps), fun e => e.map id (fun d => d.par)⟩

theorem Red.conv (e : Red a b) : Conv a b := by
  have h := red_iff_betaSteps.mp e
  clear e
  induction h with
  | refl => exact .refl
  | step d _ ih => exact .trans (.beta d) ih

theorem Conv.eqv (e : Conv a b) : a ≋ b := by
  induction e with
  | beta d => exact d.par.eqv
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem BEqv.conv (h : a ≋ b) : Conv a b := by
  obtain ⟨_, e, f⟩ := h
  exact .trans e.conv f.conv.symm

theorem conv_iff : Conv a b ↔ a ≋ b := ⟨Conv.eqv, BEqv.conv⟩

theorem T.exists_scoped (t : T) : ∃ n, t.Scoped n := by
  induction t with
  | var i => exact ⟨i+1, Nat.lt_succ_self _⟩
  | lam _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, hn.mono (Nat.le_succ _)⟩
  | app _ _ ih₁ ih₂ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₂
    exact ⟨max n m, hn.mono (Nat.le_max_left _ _), hm.mono (Nat.le_max_right _ _)⟩

theorem T.closed_sub (t : T) {σ : Nat → T} (h : ∀ i, (σ i).Closed) :
    (t.sub σ).Closed := by
  obtain ⟨_, ht⟩ := t.exists_scoped
  exact ht.sub (fun i _ => h i)

theorem Obs.of_fixed (h : t ≋ x ⬝ t) : Obs t := by
  intro k
  have h' : t ≋ pref x k t := by
    induction k with
    | zero => exact .refl _
    | succ _ ih => exact h.trans (ih.right x)
  obtain ⟨_, a, b⟩ := h'
  obtain ⟨u, rfl, _⟩ := b.pref_inv
  exact ⟨u, a⟩

theorem Weak.of_fixed (c : w.Closed) (h : w ⬝ x ≋ x ⬝ (w ⬝ x)) : Weak w :=
  ⟨c, .of_fixed h⟩

/-- Opening a closed abstraction with the first free variable recovers its body. -/
theorem T.Scoped.inst_x (h : t.Scoped 1) : t.inst x = t := by
  apply (T.Scoped.sub_congr h (s := ext x T.var) (r := T.var) ?_).trans (T.sub_id _)
  intro i hi
  have : i = 0 := by omega
  subst i
  rfl

private theorem exposes_lam (cl : w.Closed) (h : Hs (w ⬝ x) (x ⬝ t)) :
    ∃ b, Red w (.lam b) := by
  generalize e : w ⬝ x = p at h
  generalize e' : x ⬝ t = q at h
  induction h generalizing w t with
  | refl =>
    have : w = x := (T.app.inj (e.trans e'.symm)).1
    subst w
    exact False.elim (Nat.lt_irrefl _ cl)
  | step d _ ih =>
    subst_vars
    cases d with
    | root => exact ⟨_, .refl⟩
    | left u =>
      obtain ⟨b, hb⟩ := ih (u.closed cl) rfl rfl
      exact ⟨b, u.red.trans hb⟩

theorem observe_lam (cl : w.Closed) (h : Red w (.lam b)) : Red (w ⬝ x) b := by
  have sc : b.Scoped 1 := h.closed cl
  simpa only [sc.inst_x] using (h.left x).trans (Red.beta b x)

theorem Weak.body (hw : Weak w) : ∃ b, Red w (.lam b) ∧ Obs b := by
  obtain ⟨_, he, _⟩ := hw.head
  obtain ⟨b, hb⟩ := exposes_lam hw.closed he
  exact ⟨b, hb, hw.obs.red (observe_lam hw.closed hb)⟩

/-- The closed term exposes every finite prefix of λf.f(f(...)) by ordinary β. -/
def OrdWeak (w : T) : Prop :=
  w.Closed ∧ ∀ n, ∃ u, Steps Beta w (.lam (pref x n u))

theorem ordWeak_iff : OrdWeak w ↔ Weak w := by
  constructor
  · rintro ⟨cl, h⟩
    refine ⟨cl, fun n => ?_⟩
    obtain ⟨u, hu⟩ := h n
    exact ⟨u, observe_lam cl (red_iff_betaSteps.mpr hu)⟩
  · intro hw
    obtain ⟨b, hb, ob⟩ := hw.body
    refine ⟨hw.closed, fun n => ?_⟩
    obtain ⟨u, hu⟩ := ob n
    exact ⟨u, red_iff_betaSteps.mp (hb.trans hu.lam)⟩

theorem delta_fixed_iff (cl : y.Closed) : δ ⬝ y ≋ y ↔ y ⬝ x ≋ x ⬝ (y ⬝ x) := by
  constructor
  · intro e
    exact (e.symm.left x).trans (Hs.delta _ _).eqv
  · intro e
    obtain ⟨b, hb, _⟩ := (Weak.of_fixed cl e).body
    have g := (H.delta₁ y).eqv
    unfold supply at g
    rw [cl.ren] at g
    exact g.trans ((e.symm.trans (observe_lam cl hb).eqv).lam.trans hb.eqv.symm)

theorem delta_fixed_conv_iff (cl : y.Closed) :
    Conv (δ ⬝ y) y ↔ Conv (y ⬝ x) (x ⬝ (y ⬝ x)) := by
  rw [conv_iff, conv_iff, delta_fixed_iff cl]

theorem rights_add (w : T) (m n : Nat) :
    rights w (m+n) = rights (rights w m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, rights_succ, ih, rights_succ]

theorem T.Closed.rights (c : w.Closed) (k : Nat) : (Statman.rights w k).Closed :=
  (Ds.replicate k).closed c

theorem BEqv.wrap (h : t ≋ u) : Statman.wrap t ≋ Statman.wrap u :=
  (h.sub _).left _

theorem pref_delta_observe (w : T) (k : Nat) :
    Red (pref δ k w ⬝ x) (pref x k (w ⬝ x)) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Hs.delta _ _).red.trans (ih.right x)

/-- Observe a proposed identity between r right and s left applications of δ. -/
def Cross (w : T) (r s : Nat) := rights w r ⬝ x ≋ pref x s (w ⬝ x)

theorem Cross.more (h : Cross w r s) (cl : w.Closed) (k : Nat) :
    Cross (rights w k) r s := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have e := (BEqv.wrap ih).trans (wrap_pref s (rights w k ⬝ x)).eqv
    rw [wrap_closed_app ((cl.rights k).rights r),
      wrap_closed_app (cl.rights k), ← rights_succ, ← rights_succ] at e
    unfold Cross
    rw [← rights_add, Nat.add_assoc, Nat.add_comm 1 r]
    rw [← rights_add] at e
    exact e

theorem Cross.add (h : Cross w r s) (g : Cross w m n) (cl : w.Closed) :
    Cross w (r+m) (s+n) := by
  unfold Cross
  rw [Nat.add_comm r m, rights_add, pref_add]
  exact (BEqv.trans (h.more cl m) (BEqv.pref g x s))

/-- The positive representative and the lower bound on the right power may be dropped. -/
theorem weak_crossing (hw : Weak w) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬ (rights w r ⬝ x ≋ pref x s (w ⬝ x)) := by
  intro e
  change Cross w r s at e
  have large := e.add e hw.closed
  exact noCrossing (r := r+r) (s := s+s) hw (by omega) (by omega) (large.more hw.closed 1)

theorem weak_powers_ne (hw : Weak w) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬ (rights w r ≋ pref δ s w) := by
  intro e
  exact weak_crossing hw hr hs ((e.left x).trans (pref_delta_observe _ _).eqv)

theorem fpc_rights_fixed (cl : y.Closed) (e : y ⬝ x ≋ x ⬝ (y ⬝ x)) (k : Nat) :
    rights y k ⬝ x ≋ x ⬝ (rights y k ⬝ x) :=
  Cross.more (r := 0) (s := 1) e cl k

theorem fpc_rights_ne (cl : y.Closed)
    (e : y ⬝ x ≋ x ⬝ (y ⬝ x)) (ne : i ≠ j) :
    ¬ (rights y i ≋ rights y j) := by
  have lt : ∀ {i j : Nat}, i < j → ¬ (rights y i ≋ rights y j) := by
    intro i j hij g
    have hw := (Weak.of_fixed cl e).rights i
    apply weak_crossing hw (r := j-i) (s := 1) (by omega) (by omega)
    rw [← rights_add, Nat.add_sub_of_le (Nat.le_of_lt hij)]
    exact (g.symm.left x).trans (fpc_rights_fixed cl e i)
  intro g
  rcases Nat.lt_or_gt_of_ne ne with d | d
  · exact lt d g
  · exact lt d g.symm

theorem rights_sub (y : T) (n : Nat) (σ : Nat → T) :
    (rights y n).sub σ = rights (y.sub σ) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rights_succ, T.sub_app, ih, delta_closed.sub, rights_succ]

theorem fpc_rights_ne_open (e : δ ⬝ y ≋ y) (ne : i ≠ j) :
    ¬ (rights y i ≋ rights y j) := by
  intro g
  let σ : Nat → T := fun _ => δ
  have c : (y.sub σ).Closed := y.closed_sub (fun _ => delta_closed)
  have e' := e.sub σ
  have g' := g.sub σ
  rw [T.sub_app, delta_closed.sub] at e'
  rw [rights_sub, rights_sub] at g'
  exact fpc_rights_ne c ((delta_fixed_iff c).mp e') ne g'

theorem no_double :
    ¬ ∃ y : T, δ ⬝ y ≋ y ∧ y ⬝ δ ≋ y := by
  rintro ⟨y, l, r⟩
  exact fpc_rights_ne_open l (i := 1) (j := 0) (by decide) r

theorem ordWeak_powers_ne (hw : OrdWeak w) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬ Conv (rights w r) (pref δ s w) :=
  fun e => weak_powers_ne (ordWeak_iff.mp hw) hr hs e.eqv

theorem fpc_rights_ne_open_conv (e : Conv (δ ⬝ y) y) (ne : i ≠ j) :
    ¬ Conv (rights y i) (rights y j) :=
  fun g => fpc_rights_ne_open e.eqv ne g.eqv

theorem weak_crossing_conv (hw : Weak w) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬ Conv (rights w r ⬝ x) (pref x s (w ⬝ x)) :=
  fun e => weak_crossing hw hr hs e.eqv

theorem weak_powers_ne_conv (hw : Weak w) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬ Conv (rights w r) (pref δ s w) :=
  fun e => weak_powers_ne hw hr hs e.eqv

theorem fpc_rights_ne_conv (cl : y.Closed)
    (e : Conv (y ⬝ x) (x ⬝ (y ⬝ x))) (ne : i ≠ j) :
    ¬ Conv (rights y i) (rights y j) :=
  fun g => fpc_rights_ne cl e.eqv ne g.eqv

theorem no_double_conv :
    ¬ ∃ y : T, Conv (δ ⬝ y) y ∧ Conv (y ⬝ δ) y := by
  rintro ⟨y, l, r⟩
  exact no_double ⟨y, l.eqv, r.eqv⟩

end Statman
