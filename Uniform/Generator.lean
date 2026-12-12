import Uniform.SK

/-! A cycle of states for a fixed applicative program. -/

namespace Uniform

open Statman T

/-- The seed H. The variable 0 is the continuation, 1 is the numeral. -/
def seed (e : SK) : T := lam (lam (K ⬝ var 0 ⬝ (e.term ⬝ var 1)))

def bump (e : SK) (h : T) : T :=
  lam (lam (h ⬝ (J ⬝ var 1) ⬝ (K ⬝ var 0 ⬝ (e.term ⬝ var 1))))

def seedAt (e : SK) : Nat → T
  | 0 => seed e
  | i+1 => bump e (seedAt e i)

/-- Body of G under g,s,k,j,h. Inside the two new binders the program
    is an application tree in indices 5 and 4, so it creates no redex. -/
def gBody (e : SK) : T := var 0 ⬝ Z ⬝
  (var 4 ⬝ var 4 ⬝ var 3 ⬝ var 2 ⬝ var 1 ⬝
    lam (lam (var 2 ⬝ (var 3 ⬝ var 1) ⬝
      (var 4 ⬝ var 0 ⬝ (e.plug (var 5) (var 4) ⬝ var 1)))))

def G (e : SK) : T := lam (lam (lam (lam (lam (gBody e)))))

def stem (e : SK) : T := G e ⬝ G e ⬝ S ⬝ K ⬝ J
def stage (e : SK) (i : Nat) : T := stem e ⬝ seedAt e i

/-- Z also serves as the reset state λm r.r. -/
def one (e : SK) : T := stem e ⬝ Z

namespace Cycle

variable (e : SK)

theorem seed_closed : (seed e).Closed :=
  ⟨⟨K_closed.scoped 2, by simp [Scoped]⟩, e.term_closed.scoped 2, by simp [Scoped]⟩

theorem bump_closed {h : T} (ch : h.Closed) : (bump e h).Closed :=
  ⟨⟨ch.scoped 2, J_closed.scoped 2, by simp [Scoped]⟩, seed_closed e⟩

theorem seedAt_closed (i : Nat) : (seedAt e i).Closed := by
  induction i with
  | zero => exact seed_closed e
  | succ i ih => exact bump_closed e ih

theorem G_closed : (G e).Closed := by
  simp [G, gBody, Z, Closed, Scoped]
  exact e.plug_scoped (n := 7) (by simp [Scoped]) (by simp [Scoped])

theorem stem_closed : (stem e).Closed :=
  ((((G_closed e).app (G_closed e)).app S_closed).app K_closed).app J_closed

theorem stage_closed (i : Nat) : (stage e i).Closed :=
  (stem_closed e).app (seedAt_closed e i)

theorem one_closed : (one e).Closed := (stem_closed e).app Z_closed

theorem seed_reset : Red (seed e) Z :=
  (K_two (var 0) (e.term ⬝ var 1)).lam.lam

theorem bump_seed {h : T} (d : Red h Z) : Red (bump e h) (seed e) := by
  let r := K ⬝ var 0 ⬝ (e.term ⬝ var 1)
  apply Red.lam
  apply Red.lam
  exact ((d.left (J ⬝ var 1)).left r).trans (apply₂ (var 0) (J ⬝ var 1) r).red

theorem seedAt_reset (i : Nat) : Red (seedAt e i) Z := by
  induction i with
  | zero => exact seed_reset e
  | succ _ ih => exact (bump_seed e ih).trans (seed_reset e)

theorem stage_reset (i : Nat) : Red (stage e i) (one e) :=
  (seedAt_reset e i).right (stem e)

theorem stage_return (i : Nat) : Red (stage e (i+1)) (stage e 0) :=
  (bump_seed e (seedAt_reset e i)).right (stem e)

/-- Body of the last binder after consuming g,s,k,j. -/
def handler : T := var 0 ⬝ Z ⬝ (stem e ⬝ bump e (var 2))

theorem stem_head : Hs (stem e) (lam (handler e)) := by
  apply (apply₄ (lam (gBody e)) (G e) S K J).trans
  simp only [gBody, sub_lam, sub_app, sub_var, up_succ, up_zero, ext_succ, ext_zero,
    SK.plug_sub, Z_closed.sub, (G_closed e).ren, S_closed.ren, K_closed.ren, J_closed.ren,
    ren_var]
  exact .refl

theorem handler_step {h : T} (ch : h.Closed) :
    H (lam (handler e) ⬝ h) (h ⬝ Z ⬝ (stem e ⬝ bump e h)) := by
  have he : (handler e).inst h = h ⬝ Z ⬝ (stem e ⬝ bump e h) := by
    simp only [handler, inst, bump, sub_lam, sub_app, sub_var, up_succ, up_zero,
      ext_zero, (stem_closed e).sub, e.term_closed.sub, Z_closed.sub, K_closed.sub,
      J_closed.sub, ch.ren, ren_var]
  rw [← he]
  exact .root

theorem unfold_stage (i : Nat) :
    Hs (stage e i) (seedAt e i ⬝ Z ⬝ stage e (i+1)) :=
  ((stem_head e).left _).snoc (handler_step e (seedAt_closed e i))

theorem unfold_one :
    Hs (one e) (Z ⬝ Z ⬝ (stem e ⬝ bump e Z)) :=
  ((stem_head e).left _).snoc (handler_step e Z_closed)

theorem enter_stage : Red (Z ⬝ Z ⬝ (stem e ⬝ bump e Z)) (stage e 0) :=
  (apply₂ (var 0) Z _).red.trans ((bump_seed e .refl).right _)

theorem restart : Red (one e) (stage e 0) :=
  (unfold_one e).red.trans (enter_stage e)

theorem advance (i : Nat) : Red (stage e i) (stage e (i+1)) :=
  (unfold_stage e i).red.trans ((((seedAt_reset e i).left Z).left _).trans
    (apply₂ (var 0) Z _).red)

theorem reach (i : Nat) : Red (stage e 0) (stage e i) := by
  induction i with
  | zero => exact .refl
  | succ i ih => exact ih.trans (advance e i)

def wrap (j : Nat) (r : T) := K ⬝ r ⬝ (e.term ⬝ num j)

theorem seed_head (j : Nat) (r : T) :
    Hs (seed e ⬝ num j ⬝ r) (wrap e j r) := by
  apply (apply₂ (K ⬝ var 0 ⬝ (e.term ⬝ var 1)) _ _).trans
  rw [sub_app, sub_app, sub_app, e.term_closed.sub]
  exact .refl

theorem bump_head {h : T} (ch : h.Closed) (j : Nat) (r : T) :
    Hs (bump e h ⬝ num j ⬝ r) (h ⬝ num (j+1) ⬝ wrap e j r) := by
  apply (apply₂ (h ⬝ (J ⬝ var 1) ⬝ (K ⬝ var 0 ⬝ (e.term ⬝ var 1))) _ _).trans
  simp only [sub_app, e.term_closed.sub, ch.sub]
  exact .refl

/-- On entry with counter j, the outermost erasing redex carries counter j+i. -/
theorem visit (i j : Nat) (r : T) :
    ∃ t, Hs (seedAt e i ⬝ num j ⬝ r) (wrap e (j+i) t) ∧ Red t r := by
  induction i generalizing j r with
  | zero => exact ⟨r, seed_head e j r, .refl⟩
  | succ i ih =>
    obtain ⟨t, h, d⟩ := ih (j+1) (wrap e j r)
    rw [Nat.succ_add] at h
    exact ⟨t, (bump_head e (seedAt_closed e i) j r).trans h,
      d.trans (K_two r _)⟩

theorem expose (i : Nat) :
    Red (stage e i) (lam (stage e 0) ⬝ (e.term ⬝ num i)) := by
  obtain ⟨t, h, d⟩ := visit e i 0 (stage e (i+1))
  rw [Nat.zero_add] at h
  apply (unfold_stage e i).red.trans
  apply h.red.trans
  apply Red.left
  apply (Red.right (d.trans (stage_return e i)) K).trans
  simpa only [(stage_closed e 0).ren] using K_one (stage e 0)

theorem generate (i : Nat) :
    Red (stage e 0) (lam (stage e 0) ⬝ (e.term ⬝ num i)) :=
  (reach e i).trans (expose e i)

theorem generate_one (i : Nat) :
    Red (one e) (lam (one e) ⬝ (e.term ⬝ num i)) :=
  (restart e).trans ((generate e i).trans ((stage_reset e 0).lam.left _))

end Cycle

end Uniform
