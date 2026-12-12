import EHKP.InversionNeeded

/-!
# Suffix and cut inversion

`suffix_inversion` identifies the last letter of a specialized path.
For a weak kernel, `weak_inversion` recovers the open tree and all
actual argument reductions. Specializing these
reductions at another first letter gives `cut_inversion`.
-/

namespace EHKP
open Statman Statman.Hole

/-- Erasing a single subterm of any letter prevents even the first two
unary outputs of the word on a weak seed. -/
theorem word_necessity {c a b : T} {as bs : List T}
    (h : Weak c) (l : Word (as ++ a :: bs)) (e : Inversion.Erase a b) :
    ¬ ∃ t, Red (spine c (as ++ b :: bs) ⬝ x) (x ⬝ (x ⬝ t)) := by
  intro o
  obtain ⟨u,r,_,f⟩ := weak_abs h
  have g : Inversion.Route 0 ((as ++ a :: bs) ++ [x]) :=
    Inversion.Route.pre l (.last (.inl rfl))
  rw [List.append_assoc,List.cons_append] at g
  obtain ⟨p,d,w⟩ := g.split
  apply Inversion.first_pass d w (f 2) e
  rw [← List.cons_append,← List.append_assoc,spine_snoc]
  exact Inversion.Emits.red o ((r.spine _).left _)

/-- The open kernel exposes the unary tree under its first binder. The
last argument reduces to the observer or its one-binder η-expansion. -/
theorem weak_inversion {c : T} {es fs : List T} {r m : Nat}
    (sc : (spine c es).Scoped 1) (o : Obs (spine c es)) (ne : es ≠ [])
    (h : Weak (plug c (D m))) (a : Pairwise (fun e f => plug e (D m) ≋ f) es fs)
    (l : Path 0 fs r) :
    ∃ ws b z, fs = ws ++ [D m] ∧ Word ws ∧ Red c (.lam b) ∧ Obs b ∧
      (z = x ∨ z = .lam (.var 1 ⬝ x)) ∧ Pairwise Red es (ws ++ [z]) := by
  have v : Layer 0 (plug c (D m)) := by
    obtain ⟨_,e,_,f⟩ := weak_abs h
    obtain ⟨_,r,_⟩ := f.head
    exact ⟨_,e.trans r.red.lam⟩
  obtain ⟨⟨b,d⟩,ws,z,rfl,w,e,y⟩ := Inversion.temporary sc o ne v a l
  have g := Inversion.recover (Inversion.scoped_parts sc).1 d h w e
    (((Inversion.To.refl 0 c).spine y).obs o)
  have path := Inversion.Route.pre w (.last e)
  exact ⟨ws,b,z,rfl,w,d,g,e,Inversion.necessary path (g 2) (o.red (d.spine _) 2) y⟩

/-- Specialization to a known cut prefix. -/
theorem cut_inversion_generic {c : T} {es ws : List T} {m : Nat}
    (sc : (spine c es).Scoped 1) (o : Obs (spine c es))
    (h : Weak (plug c (D m))) (a : Pairwise (fun e f => plug e (D m) ≋ f) es (ws ++ [D m]))
    (l : Word ws) :
    ∃ b z, Red c (.lam b) ∧ Obs b ∧ (z = x ∨ z = .lam (.var 1 ⬝ x)) ∧
      Pairwise Red es (ws ++ [z]) := by
  have ne : es ≠ [] := by
    have f := Inversion.pw_length a
    simp at f
    intro e
    rw [e] at f
    contradiction
  have first : Move 0 (D m) m := by simpa [D] using Move.give 0 m
  obtain ⟨us,b,z,f,_,d⟩ := weak_inversion sc o ne h a (Path.snoc l first)
  obtain rfl : ws = us := List.append_cancel_right f
  exact ⟨b,z,d⟩

private theorem eta_plug (n : Nat) :
    Red (plug (.lam (.var 1 ⬝ x)) (D n)) (D n) := by
  have s := D_closed n
  change Red (.lam ((D n).ren Nat.succ ⬝ x)) (D n)
  rw [s.ren]
  obtain ⟨b,e⟩ : ∃ b, D n = .lam b := ⟨_,rfl⟩
  rw [e] at s ⊢
  have d := Red.beta b x
  rw [inst_x s] at d
  exact d.lam

private theorem replug {es ws : List T} {z : T} (e : z = x ∨ z = .lam (.var 1 ⬝ x))
    (r : Pairwise Red es (ws ++ [z])) (s : ∀ a ∈ ws, a.Closed) (n : Nat) :
    Pairwise (fun e f => plug e (D n) ≋ f) es (ws ++ [D n]) := by
  induction ws generalizing es with
  | nil =>
    cases r with
    | cons d g =>
      cases g
      refine .cons ((d.sub (ext (D n) T.var)).eqv.trans ?_) .nil
      rcases e with rfl | rfl
      · exact .refl _
      · exact (eta_plug n).eqv
  | cons w ws ih =>
    cases r with
    | cons d g =>
      have f := d.sub (ext (D n) T.var)
      rw [(s w (by simp)).sub] at f
      exact .cons f.eqv (ih g (fun _ h => s _ (by simp [h])))

/-- A cut of this shape persists at the same syntactic position when the
first letter specializing the observer is changed. -/
theorem cut_inversion {c : T} {es ws : List T} {m : Nat}
    (sc : (spine c es).Scoped 1) (o : Obs (spine c es))
    (h : Weak (plug c (D m))) (a : Pairwise (fun e f => plug e (D m) ≋ f) es (ws ++ [D m]))
    (l : Word ws) (n : Nat) :
    Weak (plug c (D n)) ∧ Pairwise (fun e f => plug e (D n) ≋ f) es (ws ++ [D n]) := by
  obtain ⟨b,z,r,g,e,d⟩ := cut_inversion_generic sc o h a l
  exact ⟨Inversion.generic_weak (Inversion.scoped_parts sc).1 r g (D_closed n),
    replug e d l.closed n⟩

end EHKP
