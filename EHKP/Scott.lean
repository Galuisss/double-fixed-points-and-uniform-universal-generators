import EHKP.Free
import EHKP.Fibres

/-!
# Encoding the EHKP operations by generator words

A Scott block begins with the normal form of S S, stays at arity two
for k steps, then returns to arity one at I. The terminating I makes
the number k readable before decoding any later operations.
-/

namespace EHKP
open Statman

/-- One complete first-return block for each operation. -/
def Op.block : Op → List T
  | .delta => [δ]
  | .scott k => D 1 :: (List.replicate k S ++ [I])

def encode : List Op → List T
  | [] => []
  | a :: us => a.block ++ encode us

theorem Op.word (a : Op) : Word a.block := by
  cases a with
  | delta => exact Word.delta
  | scott k =>
    have path : Path 1 (List.replicate k S) 1 := by
      induction k with
      | zero => exact .nil _
      | succ k ih => exact .cons (.give 1 0) ih
    exact Path.cons (Move.first 1) (path.snoc (.pop 0))

theorem encode_word (us : List Op) : Word (encode us) := by
  induction us with
  | nil => exact Word.nil
  | cons a us ih => exact a.word.append ih

theorem Op.normalize (a : Op) (t : T) : Red (a.apply t) (spine t a.block) := by
  cases a with
  | delta => exact .refl
  | scott k =>
    rw [block,spine,spine_snoc]
    exact ((Fibres.ss.right t).spine _).left _

theorem run_red (t : T) (us : List Op) : Red (run t us) (spine t (encode us)) := by
  induction us generalizing t with
  | nil => exact .refl
  | cons a us ih =>
    rw [encode,spine_append]
    exact (ih (a.apply t)).trans ((a.normalize t).spine _)

private theorem read_scott {i j : Nat} {as bs : List T}
    (h : List.replicate i S ++ I :: as = List.replicate j S ++ I :: bs) :
    i = j ∧ as = bs := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, (List.cons.inj h).2⟩
    | succ => exact (show I ≠ S by decide) (List.cons.inj h).1 |>.elim
  | succ i ih =>
    cases j with
    | zero => exact (show S ≠ I by decide) (List.cons.inj h).1 |>.elim
    | succ j =>
      obtain ⟨rfl,rfl⟩ := ih (j := j) (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

theorem Op.read_block {a b : Op} {as bs : List T} (h : a.block ++ as = b.block ++ bs) :
    a = b ∧ as = bs := by
  cases a <;> cases b
  · exact ⟨rfl,(List.cons.inj h).2⟩
  · exact (show δ ≠ D 1 by decide) (List.cons.inj h).1 |>.elim
  · exact (show D 1 ≠ δ by decide) (List.cons.inj h).1 |>.elim
  · simp only [block,List.cons_append,List.append_assoc] at h
    obtain ⟨rfl,rfl⟩ := read_scott (List.cons.inj h).2
    exact ⟨rfl,rfl⟩

theorem encode_injective {u v : List Op} (e : encode u = encode v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b => cases b <;> cases e
  | cons a u ih =>
    cases v with
    | nil => cases a <;> cases e
    | cons b v =>
      rw [encode,encode] at e
      obtain ⟨rfl,f⟩ := Op.read_block e
      rw [ih f]

theorem run_spines_iff {y z : T} {u v : List Op} :
    run y u ≋ run z v ↔ spine y (encode u) ≋ spine z (encode v) :=
  ⟨fun e => ((run_red y u).eqv.symm.trans e).trans (run_red z v).eqv,
   fun e => ((run_red y u).eqv.trans e).trans (run_red z v).eqv.symm⟩

end EHKP
