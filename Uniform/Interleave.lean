import Uniform.SK

/-! Alternating two programs with a Church fold. -/

namespace Uniform

open Statman T

namespace Interleave

/-- A tagged counter answers two continuations by calling the one at its tag. -/
def even : T := lam (lam (lam (var 1 ⬝ var 2)))
def odd : T := lam (lam (lam (var 0 ⬝ var 2)))
def nextEven : T := lam (even ⬝ (J ⬝ var 0))
def toggle : T := lam (var 0 ⬝ odd ⬝ nextEven)
def state (i : Nat) : T := num i ⬝ toggle ⬝ (even ⬝ Z)

theorem step (i : Nat) : Red (state (i+1)) (toggle ⬝ state i) :=
  (apply₃ (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0)) (num i) toggle (even ⬝ Z)).red

theorem toggle_even (n : Nat) : Red (toggle ⬝ (even ⬝ num n)) (odd ⬝ num n) := by
  apply (Red.beta _ _).trans
  exact (apply₃ (var 1 ⬝ var 2) (num n) odd nextEven).red

theorem toggle_odd (n : Nat) : Red (toggle ⬝ (odd ⬝ num n)) (even ⬝ num (n+1)) := by
  apply (Red.beta _ _).trans
  apply (apply₃ (var 0 ⬝ var 2) (num n) odd nextEven).red.trans
  exact H.root.red

theorem odd_of_even {n : Nat} (h : Red (state (2*n)) (even ⬝ num n)) :
    Red (state (2*n+1)) (odd ⬝ num n) :=
  (step _).trans ((h.right toggle).trans (toggle_even n))

theorem state_even (n : Nat) : Red (state (2*n)) (even ⬝ num n) := by
  induction n with
  | zero => exact (apply₂ (var 0) toggle (even ⬝ Z)).red
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (step (2*n+1)).trans (((odd_of_even ih).right toggle).trans (toggle_odd n))

theorem state_odd (n : Nat) : Red (state (2*n+1)) (odd ⬝ num n) :=
  odd_of_even (state_even n)

def body (f g : T) : T := lam (var 0 ⬝ toggle ⬝ (even ⬝ Z) ⬝ f ⬝ g)

theorem body_closed {f g : T} (hf : f.Closed) (hg : g.Closed) : (body f g).Closed := by
  simp [body, toggle, nextEven, even, odd, J, Z, Closed, Scoped]
  exact ⟨hf.scoped 1, hg.scoped 1⟩

theorem evaluate {f g : T} (hf : f.Closed) (hg : g.Closed) (i : Nat) :
    Red ((compile (body f g)).term ⬝ num i) (state i ⬝ f ⬝ g) := by
  apply ((compile_red (body_closed hf hg)).left _).trans
  apply (Red.beta _ _).trans
  simp only [inst, sub_app, hf.sub, hg.sub]
  exact .refl

end Interleave

open Interleave

/-- Interleave programs while preserving each literal counter Jⁿ Z. -/
theorem interleave (f g : T) (hf : f.Closed) (hg : g.Closed) :
    ∃ e : SK, (∀ n, Red (e.term ⬝ num (2*n)) (f ⬝ num n)) ∧
      (∀ n, Red (e.term ⬝ num (2*n+1)) (g ⬝ num n)) := by
  refine ⟨compile (body f g), ?_, ?_⟩
  · intro n
    apply (evaluate hf hg _).trans
    apply (((state_even n).left f).left g).trans
    exact (apply₃ (var 1 ⬝ var 2) (num n) f g).red
  · intro n
    apply (evaluate hf hg _).trans
    apply (((state_odd n).left f).left g).trans
    exact (apply₃ (var 0 ⬝ var 2) (num n) f g).red

end Uniform
