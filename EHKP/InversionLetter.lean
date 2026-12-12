import EHKP.InversionHead

/-!
# Finite inversion of individual letters

A specialized letter can be recovered up to replacements. The exceptional
forms are the observer and an abstraction that calls it once. For the latter
we need only distinguish an extra leading lambda from the identity.
-/

namespace EHKP.Inversion
open Statman Statman.Hole

variable {a b c t u v w : T} {i j k m n p q : Nat} {ts us vs : List T}

theorem over (h : Red t (lams j (spine (.var (k+j)) us))) (l : 2 ≤ us.length) (e : j ≤ n) :
    To k t (lams n u) := by
  have g : n = j + (n-j) := by omega
  rw [g, lams_add]
  exact (To.lams ⟨_,.refl,.block l⟩).pre h

theorem no_D_var (e : Red (lams j (spine (D m) us)) (spine (.var i) vs)) :
    2 ≤ us.length := by
  cases j with
  | succ =>
    obtain ⟨_,g,_⟩ := Red.lam_inv e
    exact (neutral_not_lam _ _ _ g).elim
  | zero =>
    cases us with
    | nil =>
      obtain ⟨_,g,_⟩ := Red.lam_inv e
      exact (neutral_not_lam _ _ _ g).elim
    | cons a as =>
      cases as with
      | nil =>
        obtain ⟨_,g,f⟩ := (D_one m a).join e
        obtain ⟨_,rfl,_⟩ := Red.lam_inv g
        obtain ⟨_,r,_⟩ := f.neutral_inv
        exact (neutral_not_lam _ _ _ r.symm).elim
      | cons => simp

theorem neutral_to (e : Red (t.sub (atD k m)) (spine (.var i) vs))
    (f : ∀ a b, b ∈ vs → Red (a.sub (atD k m)) b → To k a b) :
    To k t (spine (.var i) vs) := by
  rcases expose (n := 0) e with ⟨us,h,g⟩ | ⟨j,us,l,h,g⟩
  · refine ((To.refl _ _).spine ?_).pre h
    clear h e
    induction g with
    | nil => exact .nil
    | cons d _ ih =>
      exact .cons (f _ _ (by simp) d) (ih (fun _ _ r => f _ _ (by simp [r])))
  · have d := no_D_var (i := i) (vs := vs) g
    rw [List.length_map] at d
    exact over (n := 0) h d l

theorem var_to (h : Red (t.sub (atD k m)) (.var i)) : To k t (.var i) :=
  neutral_to (vs := []) h (by simp)

def Simple (t : T) := ∃ i us, t = spine (.var i) us ∧ ∀ a ∈ us, ∃ j, a = .var j

theorem Simple.var (i : Nat) : Simple (.var i) := ⟨i,[],rfl,by simp⟩
theorem Simple.vec (i k n : Nat) : Simple (spine (.var i) (EHKP.vec k n)) := by
  refine ⟨_,_,rfl,?_⟩
  intro a h
  obtain ⟨_,rfl,_⟩ := mem_vec h
  exact ⟨_,rfl⟩

theorem Simple.to (h : Simple v) (r : Red (t.sub (atD k m)) v) : To k t v := by
  obtain ⟨i,vs,rfl,e⟩ := h
  apply neutral_to r
  intro a b d g
  obtain ⟨_,rfl⟩ := e _ d
  exact var_to g

def dArgs (m : Nat) := vec 0 m ++ [spine (.var (m+1)) (vec 0 (m+1))]

theorem letter_form (h : Move p a q) :
    ∃ n i vs, a = lams n (spine (.var i) vs) ∧ (∀ b ∈ vs, Simple b) ∧
      ((n = i+1 ∧ vs.length = i) ∨ (n = i+2 ∧ vs = dArgs i)) := by
  cases h with
  | pop => exact ⟨1,0,[],rfl,by simp,.inl ⟨rfl,rfl⟩⟩
  | give p m =>
    cases p with
    | zero =>
      refine ⟨_,_,_,D_eq m,?_,.inr ⟨rfl,rfl⟩⟩
      intro b e
      rcases List.mem_append.mp e with f | f
      · obtain ⟨_,rfl,_⟩ := mem_vec f
        exact .var _
      · rw [List.mem_singleton.mp f]
        exact .vec ..
    | succ p =>
      let vs := vec (m+2) p ++ vec 0 (m+1) ++ [spine (.var (m+1)) (vec 0 (m+1))]
      refine ⟨p+1+(m+2),m+2+p,vs,?_,?_,.inl ⟨by omega,by simp [vs]; omega⟩⟩
      · unfold comb vs
        rw [vec, List.cons_append, chain_cons, spine_snoc]
      · intro b e
        rcases List.mem_append.mp e with f | f
        · rcases List.mem_append.mp f with g | g <;>
            obtain ⟨_,rfl,_⟩ := mem_vec g <;> exact .var _
        · rw [List.mem_singleton.mp f]
          exact .vec ..

theorem last_eqv (h : Pairwise BEqv (us ++ [a]) (us ++ [b])) : a ≋ b := by
  induction us with
  | nil => cases h with | cons e => exact e
  | cons _ _ ih => cases h with | cons _ f => exact ih f

theorem eqv_lams (h : t ≋ u) (n : Nat) : lams n t ≋ lams n u := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.lam

theorem compare_bare (h : Red (lams j (D m)) (lams n (spine (.var i) vs))) :
    j+(m+2) = n ∧ m = i := by
  rw [D_eq, ← lams_add] at h
  obtain ⟨r,s,_⟩ := lams_neutral h
  exact ⟨r,s⟩

def oneArgs (m : Nat) (t : T) :=
  vec 0 m ++ [spine (t.ren (· + (m+1))) (vec 0 (m+1))]

theorem compare_one (h : Red (lams j (D m ⬝ t)) (lams n (spine (.var i) vs))) :
    j+(m+1) = n ∧ m = i ∧ Pairwise BEqv (oneArgs m t) vs := by
  have e := (eqv_lams (D_one m t).eqv j).symm.trans h.eqv
  rw [← lams_add] at e
  exact compare_heads e

theorem D_short (m : Nat) : ∃ b, Hs (spine (D m) (vec 0 (m+1))) (.lam b) := by
  rw [D_eq]
  exact lams_short _ _ (by simp)

theorem D_full (m : Nat) (a : T) :
    Hs (spine (D m ⬝ a) (vec 0 (m+1)))
      (spine (.var m) (vec 0 m) ⬝ spine a (vec 0 (m+1))) := by
  have h := comb_hs (us := []) (p := 0) rfl (vec_length 0 (m+1)) a
  rw [List.nil_append,List.nil_append,vec_succ,chain_cons] at h
  rw [vec_succ]
  exact h

theorem no_lam_eqv (h : T.lam b ≋ spine (.var i) vs) : False := by
  obtain ⟨_,e,f⟩ := h
  obtain ⟨_,rfl,_⟩ := e.lam_inv
  obtain ⟨_,g,_⟩ := f.neutral_inv
  exact neutral_not_lam _ _ _ g.symm

/-- If a call on fresh variables returns the outer variable applied to
those same variables, the generic function either exposes a lambda or
can be patched to the outer variable. -/
theorem eta_test
    (h : spine ((t.sub (atD 1 m)).ren (· + (m+1))) (vec 0 (m+1)) ≋
      spine (.var (m+1)) (vec 0 (m+1))) :
    To 1 t x ∨ ∃ b, Red t (.lam b) := by
  let σ := fun i => (atD 1 m i).ren (· + (m+1))
  rw [T.ren_sub] at h
  have d : ∃ v, Hs t v ∧ Stopped v := by
    obtain ⟨_,e,f⟩ := h
    obtain ⟨_,rfl,_⟩ := f.neutral_inv
    obtain ⟨_,g,_⟩ := e.head_neutral
    exact stop σ (vec 0 (m+1)) g (by rintro ⟨_,r⟩; exact neutral_not_head _ _ _ r)
  obtain ⟨v,e,f⟩ := d
  rcases h_or_var_or_lam v with g | ⟨i,us,rfl⟩ | ⟨b,rfl⟩
  · exact (f g).elim
  · have g := ((e.sub σ).spine (vec 0 (m+1))).eqv.symm.trans h
    rw [spine_sub, T.sub_var] at g
    by_cases r : i = 1
    · subst i
      have s : σ 1 = D m := (D_closed m).ren _
      rw [s] at g
      cases us with
      | nil =>
        obtain ⟨_,a⟩ := D_short m
        exact (no_lam_eqv (a.eqv.symm.trans g)).elim
      | cons u us =>
        cases us with
        | nil =>
          have z := (D_full m (u.sub σ)).eqv.symm.trans g
          rw [← spine_snoc] at z
          have w := neutral_arity z
          omega
        | cons => exact .inl ⟨_,e.red,.block (by simp)⟩
    have s : σ i = .var (i+(m+1)) := by simp [σ,atD,r]
    rw [s, ← spine_append] at g
    obtain ⟨d,l⟩ := neutral_arity g
    simp only [List.length_append,List.length_map,vec_length] at l
    obtain rfl : i = 0 := by omega
    obtain rfl : us = [] := List.length_eq_zero_iff.mp (by omega)
    exact .inl ⟨_,e.red,.var⟩
  · exact .inr ⟨_,e.red⟩

def eta : T := .lam (.var 1 ⬝ x)

inductive Form (m : Nat) (f : T) : T → Prop
  | fixed : Form m f f
  | bare : f = D m → Form m f x
  | wrap : f = D m → Form m f eta
  | extra (b : T) : f = D m → Form m f (.lam (.var 1 ⬝ .lam b))

theorem invert_one (e : Red t (lams j (spine (.var (0+j)) [u])))
    (g : Red (lams j (D m ⬝ u.sub (atD (0+j) m))) (lams n (spine (.var i) vs)))
    (l : (n = i+1 ∧ vs.length = i) ∨ (n = i+2 ∧ vs = dArgs i)) :
    ∃ a, To 0 t a ∧ Form m (lams n (spine (.var i) vs)) a := by
  obtain ⟨r,rfl,d⟩ := compare_one g
  rcases l with ⟨s,k⟩ | ⟨s,rfl⟩
  · have z := pw_length d
    simp only [oneArgs,List.length_append,vec_length,List.length_singleton] at z
    omega
  obtain rfl : j = 1 := by omega
  subst n
  have h := eta_test (t := u) (m := m) (last_eqv d)
  rw [show lams (m+2) (spine (.var m) (dArgs m)) = D m from (D_eq m).symm]
  rcases h with f | ⟨b,f⟩
  · exact ⟨eta, ((To.refl 1 (.var 1)).app f).lam.pre e, .wrap rfl⟩
  · exact ⟨_,⟨_,e.trans ((f.right (.var 1)).lam),.refl ..⟩,.extra b rfl⟩

theorem invert_letter (h : Red (t.sub (atD 0 m)) a) (r : Move p a q) :
    ∃ b, To 0 t b ∧ Form m a b := by
  obtain ⟨n,i,vs,rfl,s,l⟩ := letter_form r
  rcases expose h with ⟨us,e,g⟩ | ⟨j,us,k,e,g⟩
  · refine ⟨_, (To.lams ((To.refl _ _).spine ?_)).pre e, .fixed⟩
    clear e h r l
    induction g with
    | nil => exact .nil
    | cons d _ ih =>
      exact .cons ((s _ (by simp)).to d) (ih (fun _ h => s _ (by simp [h])))
  cases us with
  | nil =>
    obtain ⟨d,rfl⟩ := compare_bare (m := m) (j := j) g
    rcases l with ⟨s,_⟩ | ⟨s,rfl⟩
    · omega
    obtain rfl : j = 0 := by omega
    subst n
    exact ⟨_,⟨_,e,.var⟩,.bare (D_eq m).symm⟩
  | cons u us =>
    cases us with
    | nil => exact invert_one e g l
    | cons => exact ⟨_,over e (by simp) k,.fixed⟩

end EHKP.Inversion
