import Statman.History
import Statman.RankSyntax

namespace Statman

abbrev Stack := List (Nat × L)

def stack (u : L) : Stack → L
  | [] => u
  | (p,v) :: as => stack (.app p u v) as

def args (as : Stack) := as.map (fun z => z.2.erase)

variable {u v l : L} {p q t : T} {as bs : Stack} {i j k m n r : Nat}

@[simp] theorem args_nil : args [] = [] := rfl
@[simp] theorem args_cons : args ((i,u) :: as) = u.erase :: args as := rfl
@[simp] theorem args_len : (args as).length = as.length := List.length_map _
@[simp] theorem args_append : args (as ++ bs) = args as ++ args bs := List.map_append
@[simp] theorem args_single : args [(i,u)] = [u.erase] := rfl

theorem stack_append (u : L) (as bs : Stack) :
    stack u (as ++ bs) = stack (stack u as) bs := by
  induction as generalizing u with
  | nil => rfl
  | cons z _ ih => cases z; exact ih _

theorem stack_snoc (u : L) (as : Stack) (i : Nat) (v : L) :
    stack u (as ++ [(i,v)]) = .app i (stack u as) v := stack_append ..

@[simp] theorem erase_stack (u : L) (as : Stack) :
    (stack u as).erase = spine u.erase (args as) := by
  induction as generalizing u with
  | nil => rfl
  | cons z _ ih => cases z; exact ih _

theorem LH.stack (h : LH r u v) (as : Stack) :
    LH r (Statman.stack u as) (Statman.stack v as) := by
  induction as generalizing u v with
  | nil => exact h
  | cons z _ ih => cases z; exact ih h.left

theorem spine_injective (l s : List T) (h : spine p l = spine q s)
    (e : l.length = s.length) : p = q ∧ l = s := by
  induction l using bySnoc generalizing s with
  | nil =>
    have : s = [] := List.eq_nil_of_length_eq_zero e.symm
    subst s
    exact ⟨h, rfl⟩
  | snoc l a ih =>
    induction s using bySnoc with
    | nil => simp at e
    | snoc s b =>
      simp only [spine_snoc, T.app.injEq] at h
      simp at e
      obtain ⟨rfl, rfl⟩ := ih s h.1 e
      rw [h.2]
      exact ⟨rfl, rfl⟩

theorem split_stack {ts : List T} (h : u.erase = spine p ts) :
    ∃ v as, u = stack v as ∧ v.erase = p ∧ args as = ts := by
  induction ts using bySnoc generalizing u with
  | nil => exact ⟨u, [], rfl, h, rfl⟩
  | snoc l a ih =>
    rw [spine_snoc] at h
    cases u with
    | var | lam => cases h
    | app j f g =>
      obtain ⟨hf, hg⟩ := T.app.inj h
      obtain ⟨v, as, rfl, hv, rfl⟩ := ih hf
      exact ⟨v, as ++ [(j,g)], (stack_snoc ..).symm, hv, by simp [hg]⟩

theorem L.app_parts (h : u.erase = p ⬝ q) :
    ∃ i a b, u = .app i a b ∧ a.erase = p ∧ b.erase = q := by
  cases u with
  | var | lam => cases h
  | app i a b => exact ⟨i, a, b, rfl, T.app.inj h⟩

theorem L.var_parts (h : u.erase = .var i) : ∃ j, u = .var j i := by
  cases u with
  | var j a => cases h; exact ⟨_, rfl⟩
  | app | lam => cases h

theorem L.sub_fixed {s : Nat → L} (h : u.erase.Closed) : u.sub s = u := by
  suffices ∀ (v : L) (n : Nat) (f : Nat → L), v.erase.Scoped n →
      (∀ i, i < n → f i = .var 0 i) → v.sub f = v from
    this u 0 s h (fun _ e => by omega)
  intro v
  induction v with
  | var r i =>
    intro n f h g
    rw [L.sub_var, g i h]
    simp [L.bump]
  | lam r b ih =>
    intro n f h g
    apply congrArg (L.lam r)
    apply ih _ _ (show b.erase.Scoped (n+1) from h)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => rw [L.up_succ, g i (by omega)]; rfl
  | app r a b ha hb =>
    intro n f e g
    rw [L.sub_app, ha n f e.1 g, hb n f e.2 g]

theorem sub_stack_fixed (u : L) (s : Nat → L) (h : Ds (args as)) :
    (stack u as).sub s = stack (u.sub s) as := by
  induction as generalizing u with
  | nil => rfl
  | cons z as ih =>
    obtain ⟨i, v⟩ := z
    rw [stack, stack, ih _ (fun t e => h t (List.mem_cons_of_mem _ e)), L.sub_app,
      L.sub_fixed (u := v) (h v.erase (List.mem_cons_self ..)).1]

/-- A labelled observation with the variable x as its last argument. -/
def frame (p r : Nat) (m : L) (as : Stack) := L.app p (stack m as) (.var r 0)

@[simp] theorem erase_frame (p r : Nat) (u : L) (as : Stack) :
    (frame p r u as).erase = spine u.erase (args as) ⬝ x := by
  simp [frame, L.erase, x]

theorem frame_cut (h : Weak u.erase) (d : Ds (args as)) :
    Cut (frame i j u as).erase as.length := by
  exact ⟨_, _, h, d, args_len, erase_frame ..⟩

theorem sub_spine_closed {ts : List T} (h : (spine p ts).Closed) :
    p.Closed ∧ ∀ t ∈ ts, t.Closed := by
  induction ts generalizing p with
  | nil => exact ⟨h, by simp⟩
  | cons a l ih =>
    obtain ⟨c, cs⟩ := ih (p := p ⬝ a) h
    exact ⟨c.left, fun t e => (List.mem_cons.mp e).elim
      (fun g => g.symm ▸ c.right) (cs t)⟩

theorem frame_from_trace (h : Positive l.erase)
    (tr : LTrace l n (.app i (stack u as) v)) (step : ∃ w, H u.erase w) :
    (∃ j, v = .var j 0) ∧ ∀ t ∈ args as, t.Closed := by
  obtain ⟨w, hw⟩ := step
  have f := (hw.spine (args as)).left (q := v.erase)
  rw [← erase_stack] at f
  obtain ⟨p, e, cp⟩ := h tr.erase f
  obtain ⟨e₁, e₂⟩ := T.app.inj e
  rw [erase_stack] at e₁
  rw [← e₁] at cp
  exact ⟨L.var_parts e₂, (sub_spine_closed cp).2⟩

end Statman
