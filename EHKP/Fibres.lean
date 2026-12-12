import EHKP.Basic

/-!
# Faithful common predecessors for the EHKP operations

Each `Z p` carries the parameter in a neutral marker. An application to δ
or to S S erases the marker. Before such an application, the parameter
can be recovered up to β-conversion from any common reduct.
-/

namespace EHKP

open Statman

namespace Fibres

/-- The Turing code λu a g. g (u u a g), with a passive argument a. -/
def code : T := .lam (.lam (.lam (x ⬝ (.var 2 ⬝ .var 2 ⬝ .var 1 ⬝ x))))

def marker (p f : T) := f ⬝ I ⬝ I ⬝ I ⬝ .lam I ⬝ p

def eta (f : T) := T.lam (f.ren Nat.succ ⬝ x)

def body (p f : T) := code ⬝ code ⬝ marker p f ⬝ eta f

end Fibres

open Fibres

def B : T := code ⬝ code ⬝ I

/-- The uniform predecessor, with the parameter shifted under the binder. -/
def Z (p : T) : T := .lam (body (p.ren Nat.succ) x)

theorem B_closed : B.Closed := by
  simp [B, code, I, x, T.Closed, T.Scoped]

theorem Z_closed {p : T} (hp : p.Closed) : (Z p).Closed := by
  rw [Z, hp.ren]
  simp [body, code, marker, eta, x, I, T.Closed, T.Scoped, hp.scoped]

namespace Fibres

/-- The first head step exposes the binder for the marker. -/
private def stage : T := .lam (.lam (x ⬝ (code ⬝ code ⬝ .var 1 ⬝ x)))

private theorem start : H (code ⬝ code) stage := .root

private theorem take_marker (a : T) :
    H (stage ⬝ a) (supply (code ⬝ code ⬝ a)) := .root

private theorem advance (a f : T) :
    Hs (stage ⬝ a ⬝ f) (f ⬝ (code ⬝ code ⬝ a ⬝ f)) :=
  .step (.left (take_marker a)) (.single (.delta₂ ..))

private theorem expose (p f : T) : H (Z p ⬝ f) (body p f) := by
  have e : H (Z p ⬝ f) ((body (p.ren Nat.succ) x).inst f) := .root
  change H (Z p ⬝ f) (body ((p.ren Nat.succ).inst f) f) at e
  rwa [T.inst_ren_succ] at e

private theorem forwarder (f a : T) : H (eta f ⬝ a) (f ⬝ a) := by
  have e : H (eta f ⬝ a) ((f.ren Nat.succ).inst a ⬝ a) := .root
  rwa [T.inst_ren_succ] at e

private theorem finish (p f : T) :
    Hs (stage ⬝ marker p f ⬝ eta f) (f ⬝ body p f) :=
  (advance (marker p f) (eta f)).snoc (forwarder f _)

private theorem cycle (p f : T) : Hs (body p f) (f ⬝ body p f) :=
  .step (.left (.left start)) (finish p f)

end Fibres

theorem B_fixed_at (f : T) : B ⬝ f ≋ f ⬝ (B ⬝ f) :=
  Hs.eqv (.step (.left (.left start)) (advance I f))

theorem Z_fixed_at (p f : T) : Z p ⬝ f ≋ f ⬝ (Z p ⬝ f) := by
  have e := (expose p f).eqv
  exact (e.trans (cycle p f).eqv).trans (e.symm.right f)

theorem B_fixed : B ⬝ x ≋ x ⬝ (B ⬝ x) := B_fixed_at x

theorem Z_fixed (p : T) : Z p ⬝ x ≋ x ⬝ (Z p ⬝ x) := Z_fixed_at p x

namespace Fibres

variable {p q t u v : T}

/-! ## Cofinality and readback -/

/-- Completing all redexes at once unfolds the active pair of codes.
    The remaining head steps restore the template one layer deeper. -/
private theorem dev_step (p : T) (n : Nat) :
    Red (pref x n (body p x)).dev (pref x (n+1) (body p.dev x)) := by
  induction n with
  | zero => exact (finish p.dev x).red
  | succ n ih => exact ih.right x

private theorem cofinal (h : Red (body p x) t) :
    ∃ n q, Red p q ∧ Red t (pref x n (body q x)) := by
  let P (u : T) := ∃ n q, Red p q ∧ Red u (pref x n (body q x))
  suffices ∀ {u v}, Red u v → P u → P v from this h ⟨0, p, .refl, .refl⟩
  intro u v r hu
  induction r with
  | refl => exact hu
  | step d _ ih =>
    obtain ⟨n, q, eq, e⟩ := hu
    obtain ⟨_, f, g⟩ := e.strip d
    exact ih ⟨n+1, q.dev, eq.snoc (Par.refl q).triangle,
      f.trans (g.triangle.red.trans (dev_step q n))⟩

private theorem read_marker (h : Red (marker p x) (marker q x)) : Red p q := by
  obtain ⟨_, hs, e⟩ := h.factor
  cases hs with
  | refl => cases e with | app _ d => exact d
  | step g _ => exact (Hole.neutral_not_head 0 [I, I, I, .lam I, p] _ g).elim

/-- A nonempty head prefix removes at least one of the three outer arguments.
    Factorization therefore forces the marker to reduce in its original slot. -/
private theorem read_body (h : Red (body p x) (body q x)) : Red p q := by
  obtain ⟨_, hs, e⟩ := h.factor
  rcases e with _ | _ | ⟨f, _⟩
  rcases f with _ | _ | ⟨g, m⟩
  rcases g with _ | _ | ⟨_, _⟩
  rcases hs with _ | ⟨d, hs⟩
  · exact read_marker m
  rw [d.det (.left (.left start))] at hs
  rcases hs with _ | ⟨d, hs⟩
  rw [d.det (.left (take_marker _))] at hs
  rcases hs with _ | ⟨d, hs⟩
  rw [d.det (H.delta₂ ..)] at hs
  rcases hs with _ | ⟨d, hs⟩
  rw [d.det (forwarder x (body p x))] at hs
  cases hs with | step d _ => exact d.not_x.elim

private theorem consume (hs : Hs t u) (h : Red t (x ⬝ v)) : Red u (x ⬝ v) := by
  induction hs with
  | refl => exact h
  | step e _ ih =>
    rcases h.project e with d | ⟨_, g, _⟩
    · exact ih d
    · exact g.not_x.elim

private theorem readback {n : Nat} (h : Red (body p x) (pref x n (body q x))) : Red p q := by
  induction n with
  | zero => exact read_body h
  | succ n ih =>
    obtain ⟨_, e, d⟩ := (consume (cycle p x) h).x_inv
    cases e
    exact ih d

end Fibres

/-- The family faithfully encodes the β-classes of all parameters. -/
theorem Z_eq_iff {p q : T} : Z p ≋ Z q ↔ p ≋ q := by
  constructor
  · intro e
    have h := ((expose p x).eqv.symm.trans (e.left x)).trans (expose q x).eqv
    obtain ⟨_, hp, hq⟩ := h
    obtain ⟨_, _, f, g⟩ := cofinal hp
    exact ⟨_, f, readback (hq.trans g)⟩
  · intro h
    have m := (h.ren Nat.succ).right (x ⬝ I ⬝ I ⬝ I ⬝ .lam I)
    exact ((m.right (code ⬝ code)).left (eta x)).lam

/-! ## Erasure of the marker at the first operation -/

namespace Fibres

private theorem reset {m : Nat} (hm : m ≤ 1) : Hs (D m ⬝ I ⬝ I ⬝ I) I := by
  have triple : Hs (I ⬝ I ⬝ I) I := .step (.left .root) (.single .root)
  match m with
  | 0 => exact ((Hs.delta I I).left I).trans (.step (.left .root) triple)
  | 1 =>
    have pass : Hs (D 1 ⬝ I ⬝ I ⬝ I) (I ⬝ I ⬝ (I ⬝ I ⬝ I)) :=
      .step (.left (.left .root)) (.step (.left .root) (.single .root))
    exact pass.trans (.step (.left .root) (.step .root triple))
  | _+2 => cases Nat.le_of_succ_le_succ hm

private theorem erase_marker (p : T) {m : Nat} (hm : m ≤ 1) : Red (marker p (D m)) I := by
  have h : Hs (I ⬝ .lam I ⬝ p) I := .step (.left .root) (.single .root)
  exact (((reset hm).left (.lam I)).left p).red.trans h.red

/-- The forwarder on an abstraction contracts back to it by β alone. -/
private theorem eta_lam (b : T) : Red (eta (.lam b)) (.lam b) := by
  have e := Red.beta (b.ren (upRen Nat.succ)) x
  have g : (fun i => ext x T.var (upRen Nat.succ i)) = T.var := by
    funext i
    cases i <;> rfl
  rw [T.inst, T.sub_ren, g, T.sub_id] at e
  exact e.lam

theorem ss : Red (S ⬝ S) (D 1) := by
  have h : H (S ⬝ S) (.lam (.lam (S ⬝ x ⬝ (.var 1 ⬝ x)))) := .root
  have g : Hs (S ⬝ x ⬝ (.var 1 ⬝ x)) (.lam (.var 1 ⬝ x ⬝ (.var 2 ⬝ .var 1 ⬝ x))) :=
    .step (.left .root) (.single .root)
  exact h.red.trans g.red.lam.lam

private theorem run_congr {t u : T} (h : t ≋ u) (us : List Op) : run t us ≋ run u us := by
  induction us generalizing t u with
  | nil => exact h
  | cons a us ih =>
    apply ih
    cases a with
    | delta => exact h.left _
    | scott => exact ((h.left _).spine _).left _

end Fibres

/-- Both possible normalized initial arguments erase the parameter. -/
theorem Z_D_red (p : T) {m : Nat} (hm : m ≤ 1) : Red (Z p ⬝ D m) (B ⬝ D m) :=
  (expose p (D m)).red.trans (((erase_marker p hm).right _).app (eta_lam _))

/-- Every nonempty sequence of EHKP operations has the same result on
    `Z p` as on the fixed seed `B`, independently of the parameter. -/
theorem Z_run (p : T) {us : List Op} (ne : us ≠ []) : run (Z p) us ≋ run B us := by
  cases us with
  | nil => contradiction
  | cons a us =>
    apply run_congr (us := us)
    cases a with
    | delta => exact (Z_D_red p (m := 0) (by decide)).eqv
    | scott =>
      have h := (ss.eqv.right (Z p)).trans (Z_D_red p (m := 1) (by decide)).eqv
      exact ((h.trans (ss.eqv.symm.right B)).spine _).left _

end EHKP
