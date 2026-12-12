import Uniform.SK

/-!
A λ-enumerator. A ternary counter lists postfix programs over S, K and
application. Each program for a tree leaves its literal term on the stack.
-/

namespace Uniform.Enumeration

open Statman T

/-- The outermost digit is the last instruction and the least significant digit. -/
inductive Word where
  | nil
  | s (w : Word)
  | k (w : Word)
  | a (w : Word)

namespace Word

def next : Word → Word
  | .nil => .s .nil
  | .s w => .k w
  | .k w => .a w
  | .a w => .s w.next

def nth : Nat → Word
  | 0 => .nil
  | n+1 => (nth n).next

def index : Word → Nat
  | .nil => 0
  | .s w => 3 * w.index + 1
  | .k w => 3 * w.index + 2
  | .a w => 3 * w.index + 3

theorem nth_s (n : Nat) : nth (3*n+1) = .s (nth n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, nth, nth, nth, ih]
    rfl

theorem nth_index (w : Word) : nth w.index = w := by
  induction w with
  | nil => rfl
  | s w ih => rw [index, nth_s, ih]
  | k w ih => rw [index, nth, nth_s, ih]; rfl
  | a w ih => rw [index, nth, nth, nth_s, ih]; rfl

end Word

/-- Scott constructors in the order empty, S, K and application. -/
def empty : T := lam (lam (lam (lam (var 3))))
def cons (i : Nat) : T := lam (lam (lam (lam (lam (var i ⬝ var 4)))))

def Word.code : Word → T
  | .nil => empty
  | .s w => cons 2 ⬝ w.code
  | .k w => cons 1 ⬝ w.code
  | .a w => cons 0 ⬝ w.code

theorem empty_closed : empty.Closed := by simp [empty, Closed, Scoped]

theorem case_nil (z s k a : T) : Red (empty ⬝ z ⬝ s ⬝ k ⬝ a) z :=
  (apply₄ (var 3) z s k a).red

theorem case_s (w : Word) (z s k a : T) :
    Red ((Word.s w).code ⬝ z ⬝ s ⬝ k ⬝ a) (s ⬝ w.code) :=
  (apply₅ (var 2 ⬝ var 4) w.code z s k a).red

theorem case_k (w : Word) (z s k a : T) :
    Red ((Word.k w).code ⬝ z ⬝ s ⬝ k ⬝ a) (k ⬝ w.code) :=
  (apply₅ (var 1 ⬝ var 4) w.code z s k a).red

theorem case_a (w : Word) (z s k a : T) :
    Red ((Word.a w).code ⬝ z ⬝ s ⬝ k ⬝ a) (a ⬝ w.code) :=
  (apply₅ (var 0 ⬝ var 4) w.code z s k a).red

/-- Carry on the last digit only. -/
def incBody : T := lam (lam (var 0 ⬝ (cons 2 ⬝ empty) ⬝ cons 1 ⬝ cons 0 ⬝
  lam (cons 2 ⬝ (var 2 ⬝ var 2 ⬝ var 0))))

def inc : T := incBody ⬝ incBody

def carry : T := lam (cons 2 ⬝ (inc ⬝ var 0))

theorem incBody_closed : incBody.Closed := by
  simp [incBody, cons, empty, Closed, Scoped]
theorem inc_closed : inc.Closed := incBody_closed.app incBody_closed

theorem inc_open (w : Word) : Red (inc ⬝ w.code)
    (w.code ⬝ (cons 2 ⬝ empty) ⬝ cons 1 ⬝ cons 0 ⬝ carry) := by
  apply ((Red.beta _ _).left w.code).trans
  apply (Red.beta _ _).trans
  exact .refl

theorem inc_red (w : Word) : Red (inc ⬝ w.code) w.next.code := by
  induction w <;> apply (inc_open _).trans
  case nil => exact case_nil _ _ _ _
  case s w _ => exact case_s w _ _ _ _
  case k w _ => exact case_k w _ _ _ _
  case a w ih =>
    apply (case_a w _ _ _ _).trans
    apply (Red.beta _ _).trans
    exact ih.right (cons 2)

theorem num_run (n : Nat) : Red (num n ⬝ inc ⬝ empty) (Word.nth n).code := by
  induction n with
  | zero => exact (apply₂ (var 0) inc empty).red
  | succ n ih =>
    apply (apply₃ (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0)) (num n) inc empty).red.trans
    exact (ih.right inc).trans (inc_red _)

/-- A stack entry v over t answers a continuation c by c v t. -/
def push : T := lam (lam (lam (var 0 ⬝ var 2 ⬝ var 1)))
def combine : T := lam (lam (var 0 ⬝ lam (lam (push ⬝ (var 1 ⬝ var 3) ⬝ var 0))))
def merge : T := lam (var 0 ⬝ combine)

theorem push_closed : push.Closed := by simp [push, Closed, Scoped]

theorem push_case (v z c : T) : Red (push ⬝ v ⬝ z ⬝ c) (c ⬝ v ⬝ z) :=
  (apply₃ (var 0 ⬝ var 2 ⬝ var 1) v z c).red

theorem merge_red (u v z : T) :
    Red (merge ⬝ (push ⬝ v ⬝ (push ⬝ u ⬝ z))) (push ⬝ (u ⬝ v) ⬝ z) := by
  apply (Red.beta _ _).trans
  apply (push_case v _ combine).trans
  apply (apply₂ (var 0 ⬝ lam (lam (push ⬝ (var 1 ⬝ var 3) ⬝ var 0))) v _).red.trans
  change Red (push ⬝ u ⬝ z ⬝ _) _
  apply (push_case u z _).trans
  apply ((betaSub _ u _).red.left z).trans
  exact (betaSub _ z _).red

def evalBody : T := lam (lam (var 0 ⬝ K
  ⬝ lam (push ⬝ S ⬝ (var 2 ⬝ var 2 ⬝ var 0))
  ⬝ lam (push ⬝ K ⬝ (var 2 ⬝ var 2 ⬝ var 0))
  ⬝ lam (merge ⬝ (var 2 ⬝ var 2 ⬝ var 0))))

def eval : T := evalBody ⬝ evalBody
def execute (w : Word) := eval ⬝ w.code
def branch (p : T) := lam (p ⬝ (eval ⬝ var 0))

theorem evalBody_closed : evalBody.Closed := by
  simp [evalBody, push, S, K, merge, combine, Closed, Scoped]
theorem eval_closed : eval.Closed := evalBody_closed.app evalBody_closed

theorem eval_open (w : Word) : Red (execute w)
    (w.code ⬝ K ⬝ branch (push ⬝ S) ⬝ branch (push ⬝ K) ⬝ branch merge) := by
  apply ((Red.beta _ _).left w.code).trans
  apply (Red.beta _ _).trans
  exact .refl

theorem branch_red {p : T} (hp : p.Closed) (w : Word) :
    Red (branch p ⬝ w.code) (p ⬝ execute w) := by
  apply (Red.beta _ _).trans
  simp only [inst, sub_app, hp.sub, eval_closed.sub, sub_var, ext_zero]
  exact .refl

/-- Append the postfix instructions for a tree to any previous program. -/
def emit : SK → Word → Word
  | .s, w => .s w
  | .k, w => .k w
  | .app p q, w => .a (emit q (emit p w))

theorem execute_emit (r : SK) (w : Word) :
    Red (execute (emit r w)) (push ⬝ r.term ⬝ execute w) := by
  induction r generalizing w <;> apply (eval_open _).trans
  case s =>
    have h := push_closed.app S_closed
    exact (case_s w K _ _ _).trans (branch_red h w)
  case k =>
    have h := push_closed.app K_closed
    exact (case_k w K _ _ _).trans (branch_red h w)
  case app p q hp hq =>
    apply (case_a (emit q (emit p w)) _ _ _ _).trans
    have hm : merge.Closed := by simp [merge, combine, push, Closed, Scoped]
    apply (branch_red hm _).trans
    apply ((hq (emit p w)).right merge).trans
    apply (((hp w).right (push ⬝ q.term)).right merge).trans
    exact merge_red p.term q.term (execute w)

/-- Iterate the counter, run the program, select the top of the resulting stack. -/
def decoder : T := lam (eval ⬝ (var 0 ⬝ inc ⬝ empty) ⬝ K)

theorem decoder_closed : decoder.Closed :=
  ⟨⟨eval_closed.scoped 1, ⟨Nat.zero_lt_succ _, inc_closed.scoped 1⟩,
    empty_closed.scoped 1⟩, K_closed.scoped 1⟩

theorem decoder_sk (r : SK) :
    Red (decoder ⬝ num (emit r .nil).index) r.term := by
  apply (Red.beta _ _).trans
  apply (((num_run _).right eval).left K).trans
  rw [Word.nth_index]
  apply ((execute_emit r .nil).left K).trans
  apply (push_case r.term (execute .nil) K).trans
  exact K_two _ _

def program : SK := compile decoder

/-- A concrete code is available for every closed term, with ordinary β as the
    only computation rule, including for inputs containing arbitrary redexes. -/
theorem enumerate {t : T} (ht : t.Closed) :
    ∃ n, Red (program.term ⬝ num n) t := by
  refine ⟨(emit (compile t) .nil).index, ?_⟩
  apply ((compile_red decoder_closed).left _).trans
  exact (decoder_sk (compile t)).trans (compile_red ht)

end Uniform.Enumeration
