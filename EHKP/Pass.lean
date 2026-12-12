import EHKP.Terms

namespace EHKP

open Statman Statman.Hole

variable {as bs cs us vs ws : List T} {a b t u v : T} {i j k m n p q r : Nat}

/-- Insert the accumulated argument just after the pending state variables. -/
def dispatch (p : Nat) (us : List T) (t : T) : T :=
  chain (us.take (p+1) ++ t :: us.drop (p+1))

theorem dispatch_cons (p : Nat) (a : T) (as : List T) (t : T) :
    dispatch p (a :: as) t = spine a (as.take p ++ t :: as.drop p) := rfl

@[simp] theorem dispatch_zero (a : T) (as : List T) (t : T) :
    dispatch 0 (a :: as) t = spine (a ⬝ t) as := rfl

theorem dispatch_eq (l : p+1 ≤ us.length) (t : T) :
    dispatch p us t = spine (chain (us.take (p+1)) ⬝ t) (us.drop (p+1)) := by
  unfold dispatch
  rw [chain_append (by intro h; have := congrArg List.length h; simp only [List.length_take,List.length_nil] at this; omega)]
  rfl

theorem move_parts (l : p ≤ q+1) (e : q+1 ≤ us.length) (t : T) :
    us.take p ++ t :: us.drop p =
    (us.take p ++ t :: ((us.take (q+1)).drop p)) ++ us.drop (q+1) := by
  rw [List.append_assoc, List.cons_append, ← List.drop_append_of_le_length,
    List.take_append_drop]
  simp only [List.length_take]
  omega

theorem Move.pass (h : Move p a q) (l : q+1 ≤ us.length) (t : T) :
    Hs (dispatch p (a :: us) t) (dispatch q us (spine t ((us.take (q+1)).drop p))) := by
  rw [dispatch_cons, dispatch_eq l, move_parts h.lower l, spine_append]
  apply Hs.spine
  cases h with
  | pop =>
    have f : (us.take (q+1)).drop (q+1) = [] := by simp
    rw [f, spine, spine_snoc]
    obtain ⟨b,bs,e⟩ := List.exists_cons_of_ne_nil (l := us.take (q+1)) (by
      intro h
      have := congrArg List.length h
      simp only [List.length_take,List.length_nil] at this
      omega)
    rw [e]
    exact ((I_h b).spine bs).left.hs
  | give p m =>
    have hu : (us.take p).length = p := by simp; omega
    have hv : ((us.take (p+m+1)).drop p).length = m+1 := by simp; omega
    have e := comb_hs hu hv t
    have f : us.take p ++ (us.take (p+m+1)).drop p = us.take (p+m+1) := by
      rw [List.drop_take, ← List.take_add]
      congr 1
      omega
    rw [f] at e
    exact e

theorem path_parts (h : Path q as r) (l : q+1 ≥ p) (e : r+1 ≤ us.length) :
    ((as ++ us).take (q+1)).drop p ++ ((as ++ us.take (r+1)).drop (q+1)) =
      (as ++ us.take (r+1)).drop p := by
  have a : q+1 ≤ (as ++ us.take (r+1)).length := by
    have := h.bound
    simp only [List.length_append, List.length_take]
    omega
  have t : (as ++ us).take (q+1) = (as ++ us.take (r+1)).take (q+1) := by
    rw [← List.take_append_of_le_length (l₂ := us.drop (r+1)) a,
      List.append_assoc, List.take_append_drop]
  rw [t, ← List.drop_append_of_le_length (by simp only [List.length_take]; omega), List.take_append_drop]

theorem Path.pass (h : Path p as q) (l : q+1 ≤ us.length) (t : T) :
    Hs (dispatch p (as ++ us) t) (dispatch q us (spine t ((as ++ us.take (q+1)).drop (p+1)))) := by
  induction h generalizing t with
  | nil p =>
    simp only [List.nil_append, List.drop_take, Nat.sub_self, List.take_zero, spine]
    exact .refl
  | @cons p q r a as f h ih =>
    have d : q+1 ≤ (as ++ us).length := by
      have := h.bound
      simp
      omega
    refine (f.pass d t).trans ?_
    rw [List.cons_append, List.drop_succ_cons, ← path_parts h f.lower l, spine_append]
    exact ih l _

theorem Path.release (h : Path 0 (a :: as) 0) (t z : T) :
    Hs (spine (a ⬝ t) as ⬝ z) (z ⬝ (spine t as ⬝ z)) := by
  have e := h.pass (us := [z]) (by simp) t
  simpa only [List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, dispatch_zero, spine_snoc, spine] using e

end EHKP
