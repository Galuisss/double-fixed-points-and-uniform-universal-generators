import EHKP.InversionPatch

/-!
# Recovering a head before specializing the observer

At binder depth `k`, the environment `atD k m` specializes index `k`
and leaves the other indices unchanged.
-/

namespace EHKP.Inversion
open Statman Statman.Hole

variable {a b c t u v w : T} {i j k m n p q : Nat} {ts us vs : List T}

def atD (k m i : Nat) : T := if i = k then D m else .var i

@[simp] theorem atD_self (k m : Nat) : atD k m k = D m := by simp [atD]

theorem atD_up (k m : Nat) : up (atD k m) = atD (k+1) m := by
  funext i
  cases i with
  | zero => simp [atD]
  | succ i =>
    by_cases e : i = k <;> simp [atD,e,(D_closed m).ren]

theorem atD_plug (sc : t.Scoped 1) (m : Nat) : t.sub (atD 0 m) = plug t (D m) := by
  apply sc.sub_congr
  intro i hi
  obtain rfl : i = 0 := by omega
  rfl

theorem lams_add (n p : Nat) (b : T) : lams (n+p) b = lams n (lams p b) := by
  induction n with
  | zero => simp [lams]
  | succ n ih => rw [Nat.succ_add, lams, ih]; rfl

theorem lams_neutral (h : Red (lams n (spine (.var i) us)) (lams p (spine (.var j) vs))) :
    n = p ∧ i = j ∧ Pairwise Red us vs := by
  induction n generalizing p with
  | zero =>
    obtain ⟨ws,e,g⟩ := neutral_red_inv (i := i) (us := us) h
    cases p with
    | zero =>
      obtain ⟨rfl,rfl⟩ := neutral_inj (i := j) (us := vs) e
      exact ⟨rfl,rfl,g⟩
    | succ => exact (neutral_not_lam _ _ _ e.symm).elim
  | succ n ih =>
    obtain ⟨_,e,g⟩ := Red.lam_inv h
    cases p with
    | zero => exact (neutral_not_lam _ _ _ e).elim
    | succ p =>
      cases T.lam.inj e
      obtain ⟨rfl,d,f⟩ := ih g
      exact ⟨rfl,d,f⟩

theorem compare_heads (h : lams n (spine (.var i) us) ≋ lams p (spine (.var j) vs)) :
    n = p ∧ i = j ∧ Pairwise BEqv us vs := by
  obtain ⟨_,e,f⟩ := h
  obtain ⟨_,rfl,g⟩ := lams_red_inv e
  obtain ⟨ws,rfl,d⟩ := neutral_red_inv g
  obtain ⟨rfl,rfl,z⟩ := lams_neutral f
  clear f e g
  induction d generalizing vs with
  | nil =>
    cases z
    exact ⟨rfl,rfl,.nil⟩
  | cons h _ ih =>
    cases z with
    | cons l r =>
      exact ⟨rfl,rfl,.cons ⟨_,h,l⟩ (ih r).2.2⟩

def Stopped (t : T) := ¬ ∃ u, H t u

theorem stop (σ : Nat → T) (as : List T) (h : Hs (spine (t.sub σ) as) u) (e : Stopped u) :
    ∃ v, Hs t v ∧ Stopped v := by
  generalize hs : spine (t.sub σ) as = a at h
  induction h generalizing t with
  | refl =>
    exact ⟨_,.refl,by
      rintro ⟨v,f⟩
      exact e ⟨_,hs ▸ (f.sub σ).spine as⟩⟩
  | step f _ ih =>
    by_cases g : ∃ v, H t v
    · obtain ⟨v,g⟩ := g
      have d := (g.sub σ).spine as
      rw [hs] at d
      obtain ⟨_,a,b⟩ := ih e (d.det f)
      exact ⟨_,.step g a,b⟩
    · exact ⟨_,.refl,g⟩

theorem stop_lams (h : Red (t.sub (atD k m)) (lams n (spine (.var i) vs))) :
    ∃ v, Hs t v ∧ Stopped v ∧ Red (v.sub (atD k m)) (lams n (spine (.var i) vs)) := by
  have f : ∃ u, Hs (t.sub (atD k m)) u ∧ Stopped u := by
    cases n with
    | zero =>
      obtain ⟨_,e,_⟩ := Red.head_neutral (i := i) (us := vs) h
      exact ⟨_, e, by rintro ⟨_,g⟩; exact neutral_not_head _ _ _ g⟩
    | succ =>
      obtain ⟨_,e,_⟩ := Red.head_lam h
      exact ⟨_,e,by rintro ⟨_,g⟩; cases g⟩
  obtain ⟨_,e,g⟩ := f
  obtain ⟨v,d,b⟩ := stop (t := t) (atD k m) [] e g
  refine ⟨v,d,b,?_⟩
  clear e g b
  induction d with
  | refl => exact h
  | step f _ ih =>
    apply ih
    rcases h.project (f.sub (atD k m)) with r | ⟨_,a,_⟩
    · exact r
    · cases n with
      | zero => exact (neutral_not_head i vs _ a).elim
      | succ => cases a

/-- A specialized head is exposed either at the same depth, with the
same head variable, or by using the free observer no deeper than this. -/
theorem expose (h : Red (t.sub (atD k m)) (lams n (spine (.var i) vs))) :
    (∃ us, Red t (lams n (spine (.var i) us)) ∧
      Pairwise (fun a b => Red (a.sub (atD (k+n) m)) b) us vs) ∨
    (∃ j us, j ≤ n ∧ Red t (lams j (spine (.var (k+j)) us)) ∧
      Red (lams j (spine (D m) (us.map (T.sub (atD (k+j) m))))) (lams n (spine (.var i) vs))) := by
  induction n generalizing k t with
  | zero =>
    obtain ⟨v,d,e,f⟩ := stop_lams h
    rcases h_or_var_or_lam v with g | ⟨j,us,rfl⟩ | ⟨b,rfl⟩
    · exact (e g).elim
    · rw [spine_sub, T.sub_var] at f
      by_cases r : j = k
      · subst j
        rw [atD_self] at f
        exact .inr ⟨0,us,by simp,d.red,f⟩
      rw [atD, ite_eq_right r] at f
      obtain ⟨_,rfl,z⟩ := lams_neutral (n := 0) (p := 0) (i := j) (j := i)
        (us := us.map (T.sub (atD k m))) (vs := vs) f
      refine .inl ⟨us,d.red,?_⟩
      clear f h d e
      induction us generalizing vs with
      | nil => cases z; exact .nil
      | cons _ _ ih =>
        cases z with | cons a b => exact .cons a (ih b)
    · obtain ⟨_,g,_⟩ := Red.lam_inv f
      exact (neutral_not_lam _ _ _ g).elim
  | succ n ih =>
    obtain ⟨v,d,e,f⟩ := stop_lams h
    rcases h_or_var_or_lam v with g | ⟨j,us,rfl⟩ | ⟨b,rfl⟩
    · exact (e g).elim
    · rw [spine_sub, T.sub_var] at f
      by_cases r : j = k
      · subst j
        rw [atD_self] at f
        exact .inr ⟨0,us,by simp,d.red,f⟩
      rw [atD, ite_eq_right r] at f
      obtain ⟨_,g,_⟩ := f.neutral_inv
      exact (neutral_not_lam _ _ _ g.symm).elim
    · rw [T.sub_lam, atD_up] at f
      obtain ⟨_,g,r⟩ := Red.lam_inv f
      cases T.lam.inj g
      rcases ih r with ⟨us,l,a⟩ | ⟨j,us,jle,l,a⟩
      · rw [Nat.add_right_comm k 1] at a
        exact .inl ⟨us,d.red.trans l.lam,a⟩
      · rw [Nat.add_right_comm k 1] at l a
        exact .inr ⟨j+1,us,by omega,d.red.trans l.lam,a.lam⟩

theorem no_lam (h : Obs (.lam b)) : False := by
  obtain ⟨_,_,e⟩ := h.app_src
  cases e

theorem lams_short (n : Nat) (t : T) (h : us.length < n) :
    ∃ b, Hs (spine (lams n t) us) (.lam b) := by
  obtain ⟨k,e⟩ : ∃ k, n = us.length + (k+1) := ⟨n-us.length-1, by omega⟩
  rw [e,lams_add]
  exact ⟨_, lams_hs ..⟩

theorem vec_succ (m : Nat) : vec 0 (m+1) = .var m :: vec 0 m := by
  rw [vec, Nat.zero_add]

theorem D_eq (m : Nat) : D m =
    lams (m+2) (spine (.var m) (vec 0 m ++ [spine (.var (m+1)) (vec 0 (m+1))])) := by
  unfold D comb
  rw [Nat.zero_add, vec, List.nil_append, spine_snoc, vec_succ]
  rfl

theorem down_lams (s : Nat → T) (n : Nat) (b : T) :
    ∃ r : Nat → T, (lams n b).sub s = lams n (b.sub r) ∧
      (∀ i, i < n → r i = .var i) ∧ (∀ i, r (i+n) = (s i).ren (· + n)) := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl,by simp,fun i => (s i).ren_id.symm⟩
  | succ n ih =>
    obtain ⟨r,e,l,g⟩ := ih (up s)
    refine ⟨r, by rw [lams,T.sub_lam,e]; rfl, ?_, ?_⟩
    · intro i hi
      by_cases u : i < n
      · exact l _ u
      obtain rfl : i = n := by omega
      simpa using g 0
    · intro i
      rw [← Nat.add_assoc, Nat.add_right_comm, g, up_succ,T.ren_ren]
      congr 1
      funext j
      omega

theorem vec_fix {s : Nat → T} (e : ∀ i, i < n → s i = .var i) :
    (vec 0 n).map (T.sub s) = vec 0 n := by
  apply List.map_congr_left (g := id) (l := vec 0 n) _ |>.trans (List.map_id _)
  intro a h
  obtain ⟨i,rfl,g⟩ := mem_vec h
  exact e _ (by omega)

/-- The single-argument reduct of the specializer, in head normal form. -/
theorem D_one (m : Nat) (t : T) : Red (D m ⬝ t)
    (lams (m+1) (spine (.var m)
      (vec 0 m ++ [spine (t.ren (· + (m+1))) (vec 0 (m+1))]))) := by
  rw [D_eq, lams, spine_snoc]
  apply (Red.beta _ t).trans
  obtain ⟨s,h,lo,hi⟩ := down_lams (ext t T.var) (m+1)
    (spine (.var m) (vec 0 m) ⬝ spine (.var (m+1)) (vec 0 (m+1)))
  have g : s (m+1) = t.ren (· + (m+1)) := by simpa using hi 0
  have l : (vec 0 m).map (T.sub s) = vec 0 m :=
    vec_fix (fun i e => lo _ (by omega))
  unfold T.inst
  rw [h, T.sub_app, spine_sub, spine_sub, T.sub_var, T.sub_var, lo m (by omega),
    l, g, vec_fix lo, spine_snoc]
  exact .refl

end EHKP.Inversion
