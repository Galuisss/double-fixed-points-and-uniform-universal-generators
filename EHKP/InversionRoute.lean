import EHKP.InversionErase

/-!
# Following an argument through a complete path

A route includes the final observer as its last entry. It has enough
entries for every intermediate state.
-/

namespace EHKP.Inversion
open Statman Statman.Hole

variable {a b c t u v w z : T} {i k n p q : Nat} {as bs es ts us vs xs ys : List T}

inductive Route : Nat → List T → Prop
  | last {z : T} : Last z → Route 0 [z]
  | cons {p q : Nat} {a : T} {us : List T} : Move p a q → Route q us → Route p (a :: us)

theorem Route.pre (h : Path p ts q) (g : Route q us) : Route p (ts ++ us) := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem Route.bound (h : Route p ts) : p+1 ≤ ts.length := by
  induction h with
  | last => exact Nat.le_refl _
  | cons e _ ih =>
    have := e.lower
    simp only [List.length_cons]
    omega

theorem Route.split (h : Route p (as ++ a :: bs)) :
    ∃ q, Path p as q ∧ Route q (a :: bs) := by
  induction as generalizing p with
  | nil => exact ⟨_,.nil _,h⟩
  | cons c cs ih =>
    rw [List.cons_append] at h
    generalize eq : cs ++ a :: bs = us at h
    cases h with
    | last => simp at eq
    | cons e f =>
      subst us
      obtain ⟨q,l,t⟩ := ih f
      exact ⟨_,.cons e l,t⟩

theorem Route.release (h : Route p ts) (o : Emits (n+1) (dispatch p ts t)) :
    Emits n (spine t (ts.drop (p+1))) := by
  induction h generalizing t with
  | last g => exact (o.red (g.emit _)).out
  | @cons p q a us e l ih =>
    have f := ih (o.hs (e.pass l.bound t))
    rw [← spine_append, ← List.drop_append_of_le_length (by
      have := l.bound
      have := e.lower
      simp only [List.length_take]
      omega),List.take_append_drop] at f
    exact f

theorem Route.missing (h : Route p ts) (g : Missing ts us) (o : Emits (n+1) (dispatch p us t)) :
    False := by
  obtain ⟨as,a,bs,rfl,rfl⟩ := g
  obtain ⟨q,r,y⟩ := h.split
  have f := o.hs (r.pass (us := omega :: bs) y.bound t)
  rw [dispatch_cons] at f
  exact omega_spine _ f

theorem Route.front (h : Route p ts) (g : Missing (ts.take (p+1)) vs)
    (o : Emits (n+1) (spine (chain vs ⬝ t) (ts.drop (p+1)))) : False := by
  have l : vs.length = p+1 := by
    have u : (ts.take (p+1)).length = vs.length := by
      obtain ⟨_,_,_,e,rfl⟩ := g
      rw [e]; simp
    rw [← u,List.length_take,Nat.min_eq_left h.bound]
  have d := g.append [] (ts.drop (p+1))
  rw [List.nil_append,List.nil_append,List.take_append_drop] at d
  apply h.missing d (n := n) (t := t)
  rw [dispatch_eq (by simp [l]),← l,List.take_left,List.drop_left,l]
  exact o

theorem start_pass (h : Path 0 as p) (len : p+1 ≤ us.length)
    (d : Red b (x ⬝ v)) (o : Emits n (spine (.lam b) (as ++ us))) :
    Emits n (dispatch p us (spine (.lam v) (as ++ us.take (p+1)))) := by
  have g := o.red (d.lam.spine _)
  cases as with
  | nil =>
    cases h
    cases us with
    | nil => contradiction
    | cons a us =>
      have e := g.red ((Red.beta (x ⬝ v) a).spine us)
      exact e.expand (((Red.beta v a).right a).spine us)
  | cons a as =>
    have e := g.red ((Red.beta (x ⬝ v) a).spine (as ++ us))
    have y := e.hs (h.pass len (v.inst a))
    simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at y
    have u := (Red.beta v a).spine (as ++ us.take (p+1))
    rw [dispatch_eq len] at y ⊢
    exact y.expand ((u.right _).spine _)

theorem no_missing (h : Route 0 ts) (g : Missing ts us) (f : Emits 1 b)
    (o : Emits 1 (spine (.lam b) us)) : False := by
  have l : 1 ≤ us.length := by
    obtain ⟨_,_,_,_,rfl⟩ := g
    simp; omega
  obtain ⟨v,e,_⟩ := f.head
  exact h.missing g (start_pass (.nil 0) l e.red o)

theorem erase_last (h : Last z) (e : Erase z b) (o : Emits 2 (b ⬝ t)) : False := by
  rcases h with rfl | rfl
  · cases e
    exact omega_spine [t] o
  · cases e with
    | root => exact omega_spine [t] o
    | lam e =>
      cases e with
      | root =>
        have z := o.red (Red.beta _ _)
        rw [omega_closed.inst] at z
        exact z.no_loop omega_head
      | left e =>
        cases e
        have z := o.red (Red.beta _ _)
        unfold T.inst at z
        rw [T.sub_app,omega_closed.sub] at z
        exact omega_spine [_] z
      | right e =>
        cases e
        have z := o.red (Red.beta _ _)
        unfold T.inst at z
        rw [T.sub_app,omega_closed.sub] at z
        exact z.out.no_loop omega_head

end EHKP.Inversion
