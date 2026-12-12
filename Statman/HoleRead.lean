import Statman.HoleTrunc
import Statman.HoleNames

namespace Statman.Hole

variable {k m n i q p : Nat} {u v t C A g : T} {us vs : List T}

/-- The two tests of the same open observation use index 2 for the observer
and index 1 for the distinguished hole. -/
def see (A : T) : Nat → T
  | 1 => A
  | 2 => x
  | _ => .var 2

def ask : Nat → T
  | 2 => δ
  | i => .var i

theorem see_kernel (s : C.Scoped 2) (ca : A.Closed) (c : (C.sub (fill A)).Closed) :
    C.sub (see A) = C.sub (fill A) := by
  have e := c.ren (fun _ => 2)
  rw [T.ren_sub] at e
  exact (sub2 (σ := see A) (τ := fun i => (fill A i).ren (fun _ => 2))
    s rfl (ca.ren (fun _ => 2)).symm).trans e

theorem ask_kernel (s : C.Scoped 2) : C.sub ask = C :=
  (sub2 (σ:=ask) (τ:=T.var) s rfl rfl).trans C.sub_id

theorem closed_not_obs (c : t.Closed) (h : Obs t) : False := by
  obtain ⟨u,e,_⟩ := h.head
  exact Nat.lt_irrefl 0 (e.closed c).left

def Visible (A g : T) : Prop :=
    (∃ g', Hs g (.var 2 ⬝ g') ∧ Obs (g'.sub (see A))) ∨
    (∃ l, Hs g (spine (.var 1) l) ∧ l ≠ [])

theorem Visible.prev (h : Visible A t) (e : H g t) : Visible A g := by
  rcases h with ⟨u,r,o⟩ | ⟨l,r,k⟩
  · exact .inl ⟨_,.step e r,o⟩
  · exact .inr ⟨_,.step e r,k⟩

theorem visible_stop (ca : A.Closed) (h : Obs (g.sub (see A))) (e : ¬ ∃ u, H g u) :
    Visible A g := by
  rcases h_or_var_or_lam g with rg | ⟨i,l,rfl⟩ | ⟨b,rfl⟩
  · exact (e rg).elim
  · rw [spine_sub, T.sub_var] at h
    by_cases a : i = 1
    · subst i
      refine .inr ⟨l,.refl,?_⟩
      intro hl
      subst l
      exact closed_not_obs ca h
    obtain ⟨u,e',o⟩ := h.head
    have f : see A i = .var (if i = 2 then 0 else 2) := by
      unfold see; split <;> simp_all [x]
    rw [f] at e'
    obtain ⟨hi,hl⟩ := neutral_inj (vs:=[u]) (j:=0) (neutral_hs_inv e')
    have ih : i = 2 := by split at hi <;> omega
    subst i
    cases l with
    | nil => cases hl
    | cons v vs =>
      have hv := (List.cons.inj hl).1
      have hsv : vs = [] := List.map_eq_nil_iff.mp (List.cons.inj hl).2
      subst vs
      exact .inl ⟨v,.refl,by change v.sub (see A) = u at hv; rw [hv]; exact o⟩
  · obtain ⟨u,v,e'⟩ := h.app_src
    cases e'

theorem visible_of_hs (ca : A.Closed) (o : Obs (g.sub (see A)))
    (h : Hs (g.sub (see A)) t) (e : ¬ ∃ u, H t u) : Visible A g := by
  generalize hs : g.sub (see A) = s at h
  induction h generalizing g with
  | refl =>
    exact visible_stop ca o (by
      rintro ⟨u,f⟩; exact e ⟨_,hs ▸ f.sub (see A)⟩)
  | step f _ ih =>
    by_cases eg : ∃ u, H g u
    · obtain ⟨v,r⟩ := eg
      have k := r.sub (see A)
      have o' := o.step k
      rw [hs] at k
      exact (ih o' e (k.det f)).prev r
    · exact visible_stop ca o eg

theorem visible (ca : A.Closed) (h : Obs (g.sub (see A))) : Visible A g := by
  obtain ⟨v,e,_⟩ := h.head
  exact visible_of_hs ca h e (by rintro ⟨_,g⟩; exact g.not_x)

theorem neutral_arity {i j : Nat}
    (e : spine (.var i) us ≋ spine (.var j) vs) :
    i = j ∧ us.length = vs.length := by
  obtain ⟨w,f,g⟩ := e
  obtain ⟨as,r,a⟩ := f.neutral_inv
  obtain ⟨bs,s,b⟩ := g.neutral_inv
  obtain ⟨rfl,rfl⟩ := neutral_inj (r.symm.trans s)
  exact ⟨rfl, a.symm.trans b⟩

theorem right_stack (p : T) (l : List T) (k : Nat) :
    rights (spine p l) k ⬝ x = spine p (l ++ List.replicate k δ ++ [x]) := by
  rw [spine_append,spine_append]; rfl

theorem not_emit (e : x ⬝ t ≋ goal (.var 1) q 0) : False := by
  have h := neutral_arity (i := 0) (j := 1) (us := [t])
    (vs := List.replicate q δ ++ [x]) (by
      rw [spine_append]; exact e)
  exact Nat.zero_ne_one h.1

theorem last_arity (e : rights (spine (.var 1) us) k ⬝ x ≋ goal (.var 1) q p)
    (l : us ≠ []) : k+1 ≤ q := by
  rw [right_stack] at e
  cases p with
  | zero =>
    have h := neutral_arity (j := 1) (us := us ++ List.replicate k δ ++ [x])
      (i := 1) (vs := List.replicate q δ ++ [x]) (by
        rw [spine_snoc (.var 1) (List.replicate q δ) x]; exact e)
    have g := h.2
    cases us with
    | nil => exact (l rfl).elim
    | cons => simp at g; omega
  | succ p =>
    have h := neutral_arity (j := 0) (i := 1)
      (us := us ++ List.replicate k δ ++ [x])
      (vs := [goal (.var 1) q p]) e
    exact (Nat.one_ne_zero h.1).elim

theorem visible_arity (ca : A.Closed) (o : Obs (g.sub (see A)))
    (e : rights (g.sub ask) k ⬝ x ≋ goal (.var 1) q p) : k+1 ≤ q := by
  have step : ∀ {g p}, Obs (T.sub (see A) g) →
      rights (g.sub ask) k ⬝ x ≋ goal (.var 1) q p →
      (∃ g' : T, Obs (g'.sub (see A)) ∧
        x ⬝ (rights (g'.sub ask) k ⬝ x) ≋ goal (.var 1) q p) ∨ k+1 ≤ q := by
    intro g p o e
    rcases visible ca o with ⟨g',h,o'⟩ | ⟨l,h,hl⟩
    · have b := ((h.sub ask).red.spine (List.replicate k δ)).left x
      exact .inl ⟨g',o', (Red.eqv (b.trans (delta_tail (g'.sub ask) k))).symm.trans e⟩
    · have b := ((h.sub ask).red.spine (List.replicate k δ)).left x
      rw [spine_sub] at b
      exact .inr (last_arity (us := l.map (T.sub ask)) (b.eqv.symm.trans e) (by simpa))
  induction p generalizing g with
  | zero =>
    rcases step o e with ⟨_,_,f⟩|k
    · exact (not_emit f).elim
    · exact k
  | succ p ih =>
    rcases step o e with ⟨g',o',f⟩|k
    · exact ih o' (BEqv.x_inv f)
    · exact k

theorem kernel_arity (ca : A.Closed) (s : C.Scoped 2) (w : Weak (C.sub (fill A)))
    (e : rights C k ⬝ x ≋ goal (.var 1) q p) : k ≤ q := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    apply visible_arity (g := C ⬝ .var 2) (p:=p) ca
    · rw [T.sub_app,see_kernel s ca w.closed]; exact w.obs
    · rw [T.sub_app,ask_kernel s]; exact e

end Statman.Hole
