import EHKP.Pass

namespace EHKP
open Statman

/-- Number of pending arguments at a weak-head redex. -/
def width : T → Nat
  | .app t _ => width t + 1
  | _ => 0

variable {as bs cs us vs ws : List T} {a b t u v : T} {i j k m n p q r : Nat}

@[simp] theorem width_spine (t : T) (us : List T) :
    width (spine t us) = width t + us.length := by
  induction us generalizing t with
  | nil => rfl
  | cons a as ih => rw [spine, ih, List.length_cons, width]; omega

theorem width_agr (h : Agr t u) : width t = width u := by
  induction h with
  | lam => rfl
  | app _ _ ih => simp [width,ih]

theorem Move.width_zero (h : Move p a q) : width a = 0 := by
  obtain ⟨b,rfl⟩ := h.lam
  rfl

theorem Move.width_dispatch (h : Move p a q) (as : List T) (t : T) :
    width (dispatch p (a :: as) t) = as.length + 1 := by
  rw [dispatch_cons,width_spine,h.width_zero]
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

/-- All events on a transfer have strictly fewer arguments than the initial
bound, with the sole possible exception of the initial state itself. -/
def Cap (n : Nat) (a b : T) := Route (fun t => width t < n ∨ t = a) a 0 b

theorem Cap.trans {c : T} (f : Cap n a b) (g : Cap m b c) (le : m ≤ n)
    (lt : width b < n) : Cap n a c := by
  refine Route.append f (Route.mono g ?_)
  intro t ht
  rcases ht with h|rfl
  · exact .inl (by omega)
  · exact .inl lt

theorem Cap.hs (h : Cap n t u) : Hs t u := by
  unfold Cap at h
  generalize f : (fun x => width x < n ∨ x = t) = g at h
  clear f
  generalize e : 0 = k at h
  induction h with
  | init => exact .refl
  | head g _ _ ih => exact .step g (ih e)
  | emit => contradiction

theorem cap_lams (b : T) (us vs : List T) :
    Cap (us.length + vs.length) (spine (lams us.length b) (us ++ vs))
      (spine (b.sub (bind us)) vs) := by
  induction us using bySnoc generalizing b vs with
  | nil => rw [bind_nil, T.sub_id]; exact Route.init
  | snoc us u ih =>
    rw [List.length_append, List.length_singleton, lams_snoc, List.append_assoc,
      List.singleton_append, bind_snoc, Nat.add_right_comm, Nat.add_assoc]
    have g := ih (.lam b) (u :: vs)
    refine Route.append (m := 0) g ?_
    rw [T.sub_lam, ← sub_up_inst]
    refine .head (H.root.spine vs) ?_ .init
    cases us with
    | nil => exact .inr (by rw [← T.sub_lam, bind_nil,T.sub_id]; rfl)
    | cons v us =>
      left
      simp [spine,width]
      omega

theorem Move.cap (h : Move p a q) (l : q+1 ≤ us.length) (t : T) :
    Cap (us.length+1) (dispatch p (a :: us) t)
      (dispatch q us (spine t ((us.take (q+1)).drop p))) := by
  rw [dispatch_cons,dispatch_eq l, move_parts h.lower l]
  cases h with
  | pop =>
    have f : (us.take (q+1)).drop (q+1) = [] := by simp
    rw [f, spine, spine_append, spine_snoc]
    obtain ⟨b,bs,e⟩ := List.exists_cons_of_ne_nil (l := us.take (q+1)) (by
      intro h
      have := congrArg List.length h
      simp only [List.length_take,List.length_nil] at this
      omega)
    rw [e]
    exact Route.head (((I_h b).spine bs).left.spine _) (.inr rfl) .init
  | give p m =>
    let main := us.take p ++ t :: ((us.take (p+m+1)).drop p)
    let rest := us.drop (p+m+1)
    let body := chain (vec (m+2) p ++ vec 0 (m+1)) ⬝ spine (.var (m+1)) (vec 0 (m+1))
    have hu : (us.take p).length = p := by simp; omega
    have hv : ((us.take (p+m+1)).drop p).length = m+1 := by simp; omega
    have len : main.length = p + (m+2) := by simp only [main,List.length_append,
      List.length_cons,hu,hv]
    have total : main.length + rest.length = us.length+1 := by
      rw [len, show rest.length = us.length - (p+m+1) from List.length_drop]
      omega
    have g := cap_lams body main rest
    rw [total, len] at g
    have f : us.take p ++ (us.take (p+m+1)).drop p = us.take (p+m+1) := by
      rw [List.drop_take, ← List.take_add]; congr 1; omega
    have z : body.sub (bind main) =
        chain (us.take (p+m+1)) ⬝ spine t ((us.take (p+m+1)).drop p) := by
      unfold body main
      rw [comb_bind hu hv, f]
    rw [z] at g
    exact g

theorem Path.cap (h : Path p as q) (l : q+1 ≤ us.length) (t : T) :
    Cap (as.length + us.length) (dispatch p (as ++ us) t)
      (dispatch q us (spine t ((as ++ us.take (q+1)).drop (p+1)))) := by
  induction h generalizing t with
  | nil p =>
    simp only [List.nil_append, List.drop_take, Nat.sub_self, List.take_zero, spine]
    exact Route.init
  | @cons p q r a as f h ih =>
    have d : q+1 ≤ (as ++ us).length := by
      have := h.bound
      simp
      omega
    rw [List.length_cons, Nat.succ_add, ← List.length_append, List.cons_append,
      List.cons_append, List.drop_succ_cons, ← path_parts h f.lower l, spine_append]
    have g := f.cap d t
    cases as with
    | nil =>
      cases h
      simp only [List.nil_append, List.drop_take, Nat.sub_self, List.take_zero, spine]
      simpa only [List.nil_append,List.drop_take] using g
    | cons b bs =>
      refine g.trans (ih l _) (by simp; omega) ?_
      obtain ⟨_,m,_⟩ := h.tail
      rw [List.cons_append, m.width_dispatch]
      simp

theorem Path.release_cap (h : Path 0 (a :: as) 0) (t z : T) :
    Cap (as.length + 2) (spine (a ⬝ t) as ⬝ z) (z ⬝ (spine t as ⬝ z)) := by
  have e := h.cap (us := [z]) (by simp) t
  simpa only [List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, dispatch_zero, spine_snoc, spine,
    List.length_singleton, List.length_cons, List.length_nil] using e

end EHKP
