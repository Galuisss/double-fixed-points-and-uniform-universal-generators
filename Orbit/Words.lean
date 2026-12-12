import EHKP.Fibres
import EHKP.Tree
import Uniform

/-! Word codes use a left fold with two constructors. The second constructor
takes the Church index of a Scott operation. The interpreter produces the
literal term with its S S subterms still present. -/

namespace Orbit

open Statman Statman.T EHKP
open Uniform (num num_closed apply₂ apply₃)

def insert (a : Op) (t : T) : T :=
  match a with
  | .delta => var 2 ⬝ t
  | .scott k => var 1 ⬝ num k ⬝ t

def fold (t : T) : List Op → T
  | [] => t
  | a :: us => fold (insert a t) us

def word (us : List Op) : T := lam (lam (lam (fold x us)))

private theorem fold_scoped {t : T} (h : t.Scoped 3) (us : List Op) : (fold t us).Scoped 3 := by
  induction us generalizing t with
  | nil => exact h
  | cons a us ih =>
    apply ih
    cases a with
    | delta => exact ⟨by simp [Scoped], h⟩
    | scott k => exact ⟨⟨by simp [Scoped], (num_closed k).scoped _⟩, h⟩

theorem word_closed (us : List Op) : (word us).Closed :=
  fold_scoped (t := x) (by simp [Scoped, x]) us

def del : T := lam (x ⬝ δ)
def addS : T := lam (x ⬝ S)
def sc : T := lam (lam (var 1 ⬝ addS ⬝ (x ⬝ (S ⬝ S)) ⬝ I))

theorem del_closed : del.Closed := by simp [del, δ, x, Closed, Scoped]
theorem addS_closed : addS.Closed :=
  show (x ⬝ S).Scoped 1 from ⟨Nat.zero_lt_succ _, (comb_closed 1 0).scoped _⟩
theorem sc_closed : sc.Closed := by
  have h : S.Scoped 2 := (comb_closed 1 0).scoped _
  exact ⟨⟨⟨Nat.lt_succ_self _, addS_closed.scoped 2⟩, Nat.zero_lt_succ _, h, h⟩,
    I_closed.scoped 2⟩

private theorem addS_apply (t : T) : Red (addS ⬝ t) (t ⬝ S) := by
  have hs : S.Closed := comb_closed _ _
  apply (Red.beta _ _).trans
  simp only [inst, sub_app, x, sub_var, ext_zero, hs.sub]
  exact .refl

private theorem accumulate (k : Nat) (t : T) :
    Red (num k ⬝ addS ⬝ t) (spine t (List.replicate k S)) := by
  induction k with
  | zero => exact (apply₂ (var 0) addS t).red
  | succ k ih =>
    apply (apply₃ (var 1 ⬝ (var 2 ⬝ var 1 ⬝ var 0)) (num k) addS t).red.trans
    rw [List.replicate_succ', spine_append]
    exact (ih.right addS).trans (addS_apply _)

private def env (t : T) := ext t (ext sc (ext del var))

private theorem insert_run (a : Op) {u v : T} (e : Red u v) :
    Red ((insert a x).sub (env u)) (a.apply v) := by
  cases a with
  | delta =>
    apply (e.right del).trans
    exact H.root.red
  | scott k =>
    have hs : S.Closed := comb_closed 1 0
    simp only [insert, sub_app, sub_var, x, (num_closed _).sub, env, ext_succ, ext_zero]
    apply (e.right (sc ⬝ num k)).trans
    apply (apply₂ (var 1 ⬝ addS ⬝ (x ⬝ (S ⬝ S)) ⬝ I) (num k) v).red.trans
    simp only [sub_app, sub_var, x, addS_closed.sub, hs.sub, I_closed.sub, ext_succ, ext_zero]
    exact (accumulate k _).left _

private theorem fold_run (us : List Op) (t : T) {u v : T} (e : Red (u.sub (env t)) v) :
    Red ((fold u us).sub (env t)) (run v us) := by
  induction us generalizing u v with
  | nil => exact e
  | cons a us ih =>
    apply ih
    have same : (insert a u).sub (env t) = (insert a x).sub (env (u.sub (env t))) := by
      cases a
      · rfl
      · simp only [insert, sub_app, (num_closed _).sub]; rfl
    rw [same]
    exact insert_run a e

theorem interpret (us : List Op) (t : T) :
    Red (word us ⬝ del ⬝ sc ⬝ t) (run t us) :=
  (apply₃ (fold x us) del sc t).red.trans
    (fold_run us t (u := x) .refl)

def reader (p : T) := lam (p ⬝ x ⬝ del ⬝ sc ⬝ B)

theorem reader_closed {p : T} (hp : p.Closed) : (reader p).Closed :=
  ⟨⟨⟨⟨hp.scoped 1, Nat.zero_lt_succ _⟩, del_closed.scoped 1⟩,
    sc_closed.scoped 1⟩, B_closed.scoped 1⟩

theorem reader_red {p : T} (hp : p.Closed) {n : Nat} {us : List Op}
    (e : Red (p ⬝ num n) (word us)) : Red (reader p ⬝ num n) (run B us) := by
  apply (Red.beta _ _).trans
  simp only [inst, sub_app, hp.sub, x, sub_var, ext_zero, del_closed.sub, sc_closed.sub, B_closed.sub]
  exact (((e.left del).left sc).left B).trans (interpret _ _)

end Orbit
