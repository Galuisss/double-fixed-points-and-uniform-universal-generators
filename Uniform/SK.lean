import Statman.CoreRed

/-! Directional bracket abstraction for finite de Bruijn terms. -/

namespace Uniform

open Statman T

def S : T := lam (lam (lam (var 2 ⬝ var 0 ⬝ (var 1 ⬝ var 0))))
def K : T := lam (lam (var 1))
def J : T := lam (lam (lam (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0))))
def Z : T := lam (lam (var 0))

theorem S_closed : S.Closed := by simp [S, Closed, Scoped]
theorem K_closed : K.Closed := by simp [K, Closed, Scoped]
theorem J_closed : J.Closed := by simp [J, Closed, Scoped]
theorem Z_closed : Z.Closed := by simp [Z, Closed, Scoped]

/-- The iterates used at generation points are left unreduced. -/
def num : Nat → T
  | 0 => Z
  | n+1 => J ⬝ num n

theorem num_closed (n : Nat) : (num n).Closed := by
  induction n with
  | zero => exact Z_closed
  | succ n ih => exact J_closed.app ih

/-- β-contraction extends the environment already supplied to a binder. -/
theorem betaSub (b u : T) (σ : Nat → T) :
    H ((lam b).sub σ ⬝ u) (b.sub (ext u σ)) := by
  have he : (b.sub (up σ)).inst u = b.sub (ext u σ) := by
    rw [inst, sub_sub]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => exact inst_ren_succ (σ i) u
  rw [← he]
  exact .root

theorem apply₂ (b p q : T) :
    Hs (lam (lam b) ⬝ p ⬝ q) (b.sub (ext q (ext p var))) :=
  .step (.left .root) (betaSub b q (ext p var)).hs

theorem apply₃ (b p q r : T) :
    Hs (lam (lam (lam b)) ⬝ p ⬝ q ⬝ r) (b.sub (ext r (ext q (ext p var)))) :=
  ((apply₂ (lam b) p q).left r).snoc (betaSub b r _)

theorem apply₄ (b p q r s : T) :
    Hs (lam (lam (lam (lam b))) ⬝ p ⬝ q ⬝ r ⬝ s)
      (b.sub (ext s (ext r (ext q (ext p var))))) :=
  ((apply₃ (lam b) p q r).left s).snoc (betaSub b s _)

theorem apply₅ (b p q r s t : T) :
    Hs (lam (lam (lam (lam (lam b)))) ⬝ p ⬝ q ⬝ r ⬝ s ⬝ t)
      (b.sub (ext t (ext s (ext r (ext q (ext p var)))))) :=
  ((apply₄ (lam b) p q r s).left t).snoc (betaSub b t _)

theorem K_one (p : T) : Red (K ⬝ p) (lam (p.ren Nat.succ)) :=
  H.root.red

theorem K_two (p q : T) : Red (K ⬝ p ⬝ q) p :=
  (apply₂ (var 1) p q).red

theorem S_two (p q : T) :
    Red (S ⬝ p ⬝ q) (lam (p.ren Nat.succ ⬝ x ⬝ (q.ren Nat.succ ⬝ x))) :=
  (apply₂ (lam (var 2 ⬝ var 0 ⬝ (var 1 ⬝ var 0))) p q).red

/-- A pure applicative expression in two constants. -/
inductive SK where
  | s
  | k
  | app (p q : SK)

namespace SK

def plug (s k : T) : SK → T
  | .s => s
  | .k => k
  | .app p q => p.plug s k ⬝ q.plug s k

def term (e : SK) := e.plug S K

theorem term_closed (e : SK) : e.term.Closed := by
  induction e with
  | s => exact S_closed
  | k => exact K_closed
  | app _ _ hp hq => exact hp.app hq

theorem plug_sub (e : SK) (s k : T) (σ : Nat → T) :
    (e.plug s k).sub σ = e.plug (s.sub σ) (k.sub σ) := by
  induction e <;> simp only [plug, sub_app, *]

theorem plug_scoped (e : SK) {s k : T} {n : Nat} (hs : s.Scoped n) (hk : k.Scoped n) :
    (e.plug s k).Scoped n := by
  induction e with
  | s => exact hs
  | k => exact hk
  | app _ _ hp hq => exact ⟨hp, hq⟩

def ident := app (app s k) k

theorem ident_red : Red ident.term (lam x) := by
  apply (S_two K K).trans
  rw [K_closed.ren]
  exact (K_two x (K ⬝ x)).lam

end SK

namespace Bracket

/-- Open applicative expressions. -/
inductive Expr where
  | lit (r : SK)
  | v (i : Nat)
  | ap (p q : Expr)

namespace Expr

def eval (ρ : Nat → T) : Expr → T
  | .lit r => r.term
  | .v i => ρ i
  | .ap p q => p.eval ρ ⬝ q.eval ρ

def abstr : Expr → Expr
  | .lit r => .ap (.lit .k) (.lit r)
  | .v 0 => .lit .ident
  | .v (i+1) => .ap (.lit .k) (.v i)
  | .ap p q => .ap (.ap (.lit .s) p.abstr) q.abstr

private theorem apply_fresh {p b : T} (h : Red p (lam b)) :
    Red (p.ren Nat.succ ⬝ x) b := by
  apply ((h.ren Nat.succ).left x).trans
  apply (Red.beta _ _).trans
  have eq : (fun i => ext x var (upRen Nat.succ i)) = var := by
    funext i
    cases i <;> rfl
  rw [inst, sub_ren, eq, sub_id]
  exact .refl

theorem abstr_red (p : Expr) (ρ : Nat → T) :
    Red (p.abstr.eval ρ) (lam (p.eval (up ρ))) := by
  induction p with
  | lit r =>
    apply (K_one r.term).trans
    rw [r.term_closed.ren]
    exact .refl
  | v i =>
    cases i with
    | zero => exact SK.ident_red
    | succ i => exact K_one (ρ i)
  | ap p q hp hq =>
    exact (S_two (p.abstr.eval ρ) (q.abstr.eval ρ)).trans
      ((apply_fresh hp).app (apply_fresh hq)).lam

def ground : Expr → SK
  | .lit r => r
  | .v _ => .k
  | .ap p q => .app p.ground q.ground

theorem ground_eq (p : Expr) : p.ground.term = p.eval (fun _ => K) := by
  induction p with
  | lit => rfl
  | v => rfl
  | ap p q hp hq =>
    change p.ground.term ⬝ q.ground.term = _
    rw [hp, hq]
    rfl

end Expr

def translate : T → Expr
  | .var i => .v i
  | .lam b => (translate b).abstr
  | .app p q => .ap (translate p) (translate q)

theorem translate_red (t : T) (ρ : Nat → T) :
    Red ((translate t).eval ρ) (t.sub ρ) := by
  induction t generalizing ρ with
  | var => exact .refl
  | lam b ih => exact ((translate b).abstr_red ρ).trans (ih (up ρ)).lam
  | app _ _ hp hq => exact (hp ρ).app (hq ρ)

end Bracket

def compile (t : T) : SK := (Bracket.translate t).ground

/-- Even redexes beneath binders are reproduced syntactically. -/
theorem compile_red {t : T} (ht : t.Closed) : Red (compile t).term t := by
  rw [compile, Bracket.Expr.ground_eq]
  simpa only [ht.sub] using Bracket.translate_red t (fun _ => K)

end Uniform
