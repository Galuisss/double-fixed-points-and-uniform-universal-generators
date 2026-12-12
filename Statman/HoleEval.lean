import Statman.HoleSyntax

namespace Statman.Hole

/-- Full normalization with an explicit argument stack.
Every push and every β step uses one unit of fuel. -/
def Eval : Nat → T → List T → T → Prop
  | 0, _, _, _ => False
  | n+1, .app p q, us, v => Eval n p (q :: us) v
  | n+1, .lam b, [], v => ∃ c, v = .lam c ∧ Eval n b [] c
  | n+1, .lam b, u :: us, v => Eval n (b.inst u) us v
  | n+1, .var i, us, v =>
    ∃ vs, v = spine (.var i) vs ∧ Pairwise (fun a b => Eval n a [] b) us vs

variable {m n i : Nat} {p q t u v : T} {us vs : List T}

theorem Eval.grow (e : Eval n t us v) : Eval (n+1) t us v := by
  induction n generalizing t us v with
  | zero => cases e
  | succ n ih =>
    cases t with
    | app => exact ih e
    | lam =>
      cases us with
      | nil =>
        obtain ⟨c,f,g⟩ := e
        exact ⟨c,f,ih g⟩
      | cons => exact ih e
    | var =>
      obtain ⟨vs,f,g⟩ := e
      exact ⟨vs,f,g.imp (fun e => ih e)⟩

theorem Eval.mono (e : Eval n t us v) (le : n ≤ m) : Eval m t us v := by
  induction le with
  | refl => exact e
  | step _ ih => exact ih.grow

theorem Eval.head (e : Eval n t us v) (h : H t u) : Eval n u us v := by
  induction h generalizing n us with
  | root =>
    cases n with
    | zero => cases e
    | succ n =>
      cases n with
      | zero => cases e
      | succ n =>
        simp only [Eval] at e
        exact e.grow.grow
  | left _ ih =>
    cases n with
    | zero => cases e
    | succ n => simp only [Eval] at e ⊢; exact ih e

theorem Eval.hs (e : Eval n t us v) (h : Hs t u) : Eval n u us v := by
  induction h with
  | refl => exact e
  | step h _ ih => exact ih (e.head h)

theorem Eval.back (h : H t u) (e : Eval n u us v) : Eval (n+2) t us v := by
  induction h generalizing n us with
  | root => exact e
  | left _ ih =>
    cases n with
    | zero => cases e
    | succ n => simp only [Eval] at e ⊢; exact ih e

theorem Eval.back_hs (h : Hs t u) (e : Eval n u us v) : ∃ m, Eval m t us v := by
  induction h generalizing n us with
  | refl => exact ⟨_,e⟩
  | step h _ ih =>
    obtain ⟨m,e'⟩ := ih e
    exact ⟨_,e'.back h⟩

theorem Eval.unstack (e : Eval n t (vs ++ us) v) :
    Eval (n+vs.length) (spine t vs) us v := by
  induction vs generalizing n t with
  | nil => exact e
  | cons a as ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    apply ih
    exact e

def Reads (v : T) : Prop := ∀ t, Red t v → ∃ n, Eval n t [] v

theorem Reads.lam (h : Reads v) : Reads (.lam v) := by
  intro t ht
  obtain ⟨b,e,f⟩ := ht.head_lam
  obtain ⟨n,a⟩ := h b f
  exact Eval.back_hs (n := n+1) e ⟨v,rfl,a⟩

theorem Reads.neut (i : Nat) (us : List T) (h : ∀ u ∈ us, Reads u) :
    Reads (spine (.var i) us) := by
  intro t ht
  obtain ⟨vs,e,f⟩ := ht.head_neutral
  obtain ⟨ws,g,k⟩ := neutral_red_inv f
  obtain ⟨_,rfl⟩ := neutral_inj g
  have he : ∃ n, Pairwise (fun a b => Eval n a [] b) vs us := by
    clear e f g ht
    induction k with
    | nil => exact ⟨0,.nil⟩
    | @cons a b as bs hab _ ih =>
      obtain ⟨n,l⟩ := h b (by simp) a hab
      obtain ⟨m,r⟩ := ih (by intro u hu; exact h u (by simp [hu]))
      exact ⟨max n m, .cons (l.mono (Nat.le_max_left _ _))
        (r.imp (fun e => e.mono (Nat.le_max_right _ _)))⟩
  obtain ⟨n,a⟩ := he
  have b : Eval (n+1) (.var i) (vs ++ []) (spine (.var i) us) :=
    ⟨us, rfl, by simpa using a⟩
  exact b.unstack.back_hs e

theorem Reads.var (i : Nat) : Reads (.var i) := Reads.neut i [] (by simp)

theorem Reads.delta : Reads δ := by
  have h : Reads (.var 1 ⬝ .var 0) :=
    Reads.neut 1 [.var 0] (by simpa using Reads.var 0)
  exact (Reads.neut 0 [_] (by simpa using h)).lam.lam

theorem goal_reads (i q p : Nat) : Reads (goal (.var i) q p) := by
  induction p with
  | zero =>
    unfold goal rights
    rw [pref]
    change Reads (spine (spine (.var i) (List.replicate q δ)) [x])
    rw [← spine_append]
    apply Reads.neut
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · rw [(List.mem_replicate.mp h).2]; exact Reads.delta
    · simp at h; rw [h]; exact Reads.var 0
  | succ p ih =>
    exact Reads.neut 0 [goal (.var i) q p] (by simpa using ih)

end Statman.Hole
