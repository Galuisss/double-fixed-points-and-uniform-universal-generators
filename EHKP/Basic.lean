import Statman

/-!
# Words of fixed-point generators

States are indexed by the number of extra arguments. Thus state `p`
has arity `p + 1`, and `comb p m` denotes T_{p+1,m+1}.
-/

namespace EHKP

open Statman

/-- Left-associated application of a nonempty list. -/
def chain : List T → T
  | [] => x
  | a :: as => spine a as

/-- Variables in binder order, ending at index `k`. -/
def vec (k : Nat) : Nat → List T
  | 0 => []
  | n+1 => .var (k+n) :: vec k n

def lams : Nat → T → T
  | 0, t => t
  | n+1, t => .lam (lams n t)

def comb (p m : Nat) : T :=
  lams (p + (m+2)) (chain (vec (m+2) p ++ vec 0 (m+1)) ⬝
    spine (.var (m+1)) (vec 0 (m+1)))

def I : T := .lam x
def D (m : Nat) := comb 0 m
def S : T := comb 1 0

inductive Move : Nat → T → Nat → Prop where
  | give (p m : Nat) : Move p (comb p m) (p+m)
  | pop (p : Nat) : Move (p+1) I p

inductive Path : Nat → List T → Nat → Prop where
  | nil (p : Nat) : Path p [] p
  | cons {p q r : Nat} {a : T} {as : List T} :
      Move p a q → Path q as r → Path p (a :: as) r

def Word (us : List T) := Path 0 us 0

/-- The shape of one displayed layer at arity `p + 1`. -/
def Layer (p : Nat) (t : T) :=
  ∃ r, Red t (lams (p+1) (chain (vec 0 (p+1)) ⬝ r))

/-- The operations in EHKP, conjecture 66. -/
inductive Op where
  | delta
  | scott (k : Nat)
deriving DecidableEq, Repr

def Op.apply (a : Op) (t : T) : T :=
  match a with
  | .delta => t ⬝ δ
  | .scott k => spine (t ⬝ (S ⬝ S)) (List.replicate k S) ⬝ I

def run (t : T) : List Op → T
  | [] => t
  | a :: as => run (a.apply t) as

end EHKP
