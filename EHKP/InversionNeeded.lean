import EHKP.InversionRoute

/-!
# Necessity of every position of a letter

In the first pass, an erasure in the left branch loses a pending letter.
An erasure in the right branch instead damages the recursive call, so
that the next pass reaches the erasure.
-/

namespace EHKP.Inversion
open Statman Statman.Hole

variable {a b c t u v w z : T} {m n p q : Nat} {as bs es ts us vs xs ys rs : List T}

theorem vec_vars {k n : Nat} (a : T) (h : a ∈ vec k n) : ∃ i, a = .var i := by
  obtain ⟨_,rfl,_⟩ := mem_vec h
  exact ⟨_,rfl⟩

theorem comb_damage (hu : us.length = p) (hv : vs.length = m+1)
    (e : Erase (comb p m) b) (o : Emits 2 (spine b ((us ++ t :: vs) ++ rs)))
    (front : ∀ ws, Missing (us ++ vs) ws → ¬ Emits 2 (spine (chain ws ⬝ spine t vs) rs)) :
    ∃ v, Damage t vs v ∧ Emits 2 (spine (chain (us ++ vs) ⬝ v) rs) := by
  have h : (us ++ t :: vs).length = p + (m+2) := by simp [hu,hv]
  have l₁ : (vec (m+2) p).map (T.sub (bind (us ++ t :: vs))) = us := by
    simpa only [List.length_cons,hu,hv] using vec_bind_high us (t :: vs)
  have l₂ : (vec 0 (m+1)).map (T.sub (bind (us ++ t :: vs))) = vs := by
    simpa only [List.append_assoc,List.singleton_append,hv] using vec_bind_low (us ++ [t]) vs
  have l₃ : bind (us ++ t :: vs) (m+1) = t := by
    simpa only [List.append_assoc,List.singleton_append,hv,Nat.add_zero,bind_snoc,ext_zero]
      using bind_high (us ++ [t]) vs 0
  unfold comb at e
  rw [← h] at e
  obtain ⟨_,d,f⟩ := e.supply o
  cases d with
  | root =>
    rw [omega_closed.sub] at f
    exact (omega_spine _ f).elim
  | left k =>
    rw [T.sub_app,spine_sub,T.sub_var,l₂,l₃] at f
    have r := k.chain (by simp) (by
      intro a g
      rcases List.mem_append.mp g with d | d <;> exact vec_vars _ d) (bind (us ++ t :: vs))
    rw [List.map_append,l₁,l₂] at r
    rcases r with ⟨ys,g⟩ | ⟨ys,z,g⟩
    · rw [g] at f
      exact (f.no_loop ((omega_head.spine ys).left.spine rs)).elim
    · rw [g] at f
      exact (front ys z f).elim
  | right k =>
    rw [T.sub_app,chain_sub (by simp),List.map_append,l₁,l₂] at f
    have r := k.neutral vec_vars (bind (us ++ t :: vs))
    rw [l₃,l₂] at r
    exact ⟨_,r,f⟩

theorem erase_I (e : Erase I b) (o : Emits 2 (spine b (a :: as))) : False := by
  cases e with
  | root => exact omega_spine _ o
  | lam k =>
    cases k
    have f := o.red ((Red.beta omega a).spine as)
    rw [omega_closed.inst] at f
    exact omega_spine _ f

theorem pass_damage (g : Move p a q) (l : Route q ts)
    (e : Erase a b) (o : Emits 2 (dispatch p (b :: ts) t)) :
    ∃ v, Damage t ((ts.take (q+1)).drop p) v ∧ Emits 2 (dispatch q ts v) := by
  have n := l.bound
  rw [dispatch_cons] at o
  cases g with
  | pop p =>
    cases ts with
    | nil => contradiction
    | cons => exact (erase_I e o).elim
  | give p m =>
    rw [move_parts (q := p+m) (by omega) n] at o
    have hu : (ts.take p).length = p := by simp; omega
    have hv : ((ts.take (p+m+1)).drop p).length = m+1 := by simp; omega
    have f : ts.take p ++ (ts.take (p+m+1)).drop p = ts.take (p+m+1) := by
      rw [List.drop_take,← List.take_add]
      congr 1
      omega
    obtain ⟨v,d,r⟩ := comb_damage hu hv e o (by
      rw [f]
      exact fun _ h o => l.front h o)
    rw [f] at r
    exact ⟨v,d,by rw [dispatch_eq n]; exact r⟩

theorem second_pass (h : Route 0 (as ++ a :: ts)) (g : Move p a q)
    (l : Route q ts) (f : Emits 1 v)
    (d : Damage (spine (.lam v) (as ++ a :: ts.take p)) ((ts.take (q+1)).drop p) u)
    (o : Emits 2 (dispatch q ts u)) : False := by
  have r := l.release o
  rcases d with ⟨_,rfl⟩ | ⟨_,miss,rfl⟩
  · rw [← spine_append] at r
    exact omega_spine _ r
  · rw [← spine_append,← spine_append] at r
    have e := miss.append (as ++ a :: ts.take p) (ts.drop (q+1))
    have y : ts.take p ++ (ts.take (q+1)).drop p = ts.take (q+1) := by
      have := g.lower
      rw [List.drop_take,← List.take_add]
      congr 1
      omega
    rw [List.append_assoc as,List.cons_append,y,List.append_assoc as,List.cons_append,
      List.take_append_drop] at e
    exact no_missing h e f (by rwa [List.append_assoc])

theorem first_pass (h : Path 0 as p) (l : Route p (a :: ts)) (ob : Emits 2 c)
    (e : Erase a b) (o : Emits 2 (spine (.lam c) (as ++ b :: ts))) : False := by
  obtain ⟨v,d,f⟩ := ob.head
  have n : p+1 ≤ (b :: ts).length := l.bound
  have k := start_pass h n d.red o
  rw [List.take_succ_cons,dispatch_eq n] at k
  have r : Patch 0 (spine (.lam v) (as ++ b :: ts.take p))
      (spine (.lam v) (as ++ a :: ts.take p)) :=
    (Patch.refl _ _).spine (pw_append (pw_refl (Patch.refl _) as)
      (.cons (e.restore _) (pw_refl (Patch.refl _) _)))
  have s : Emits 2 (dispatch p (b :: ts) (spine (.lam v) (as ++ a :: ts.take p))) := by
    rw [dispatch_eq n]
    exact ((Patch.app (.refl ..) r).spine (pw_refl (Patch.refl _) _)).emits k
  cases l with
  | last g => exact erase_last g e s
  | cons g l =>
    obtain ⟨_,w,y⟩ := pass_damage g l e s
    exact second_pass (Route.pre h (.cons g l)) g l f w y

theorem necessary (h : Route 0 us) (ob : Emits 2 b) (o : Emits 2 (spine (.lam b) es))
    (f : Pairwise (To 0) es us) : Pairwise Red es us := by
  rcases erase_list f with r | ⟨as,a,c,ts,rfl,e,d⟩
  · exact r
  obtain ⟨_,p,l⟩ := h.split
  exact (first_pass p l ob e (((To.refl _ _).spine d).emits o)).elim

end EHKP.Inversion
