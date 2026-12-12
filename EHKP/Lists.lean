import EHKP.Tree

namespace EHKP
open Statman Statman.Hole

variable {as bs cs ds us vs ws xs ys : List T} {a b t u v : T} {i j k m n p q r : Nat}
  {R : T → T → Prop}

theorem pw_len (h : Pairwise R us vs) : us.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem pw_rfl (h : ∀ a ∈ us, R a a) : Pairwise R us us := by
  induction us with
  | nil => exact .nil
  | cons a us ih => exact .cons (h _ (by simp)) (ih fun b e => h b (by simp [e]))

theorem pw_cat (f : Pairwise R as bs) (g : Pairwise R us vs) :
    Pairwise R (as ++ us) (bs ++ vs) := by
  induction f with
  | nil => exact g
  | cons e _ ih => exact .cons e ih

theorem pw_split_right (f : Pairwise R as (bs ++ cs)) :
    ∃ us vs, as = us ++ vs ∧ Pairwise R us bs ∧ Pairwise R vs cs := by
  induction bs generalizing as with
  | nil => exact ⟨[],_,rfl,.nil,f⟩
  | cons b bs ih =>
    cases f with
    | cons e f =>
      obtain ⟨us,vs,rfl,h,g⟩ := ih f
      exact ⟨_ :: us,vs,rfl,.cons e h,g⟩

theorem pw_split_left (f : Pairwise R (as ++ bs) cs) :
    ∃ us vs, cs = us ++ vs ∧ Pairwise R as us ∧ Pairwise R bs vs := by
  induction as generalizing cs with
  | nil => exact ⟨[],_,rfl,.nil,f⟩
  | cons a as ih =>
    cases f with
    | cons e f =>
      obtain ⟨us,vs,rfl,h,g⟩ := ih f
      exact ⟨_ :: us,vs,rfl,.cons e h,g⟩

theorem pw_decat (f : Pairwise R (as ++ bs) (us ++ vs)) (len : bs.length = vs.length) :
    Pairwise R as us ∧ Pairwise R bs vs := by
  obtain ⟨xs,ys,e,h,g⟩ := pw_split_left f
  have eq := List.append_inj e (by
    have := congrArg List.length e
    have := pw_len g
    simp only [List.length_append] at *
    omega)
  rw [eq.1,eq.2]
  exact ⟨h,g⟩

theorem pw_spine_eqv (f : Pairwise BEqv as bs) (e : t ≋ u) : spine t as ≋ spine u bs := by
  induction f generalizing t u with
  | nil => exact e
  | cons g _ ih => exact ih (e.app g)

theorem pw_normal_eq (f : Pairwise BEqv as bs) (s : ∀ a ∈ as, Normal a)
    (d : ∀ a ∈ bs, Normal a) : as = bs := by
  induction f with
  | nil => rfl
  | @cons a b as bs e _ ih =>
    have z : b = a := (s a (by simp)).red ((d b (by simp)).pull e)
    rw [z, ih (fun a h => s _ (by simp [h])) (fun a h => d _ (by simp [h]))]

theorem pw_sub (f : Pairwise R (us.map (T.sub (ext a T.var))) vs) :
    Pairwise (fun t u => R (plug t a) u) us vs := by
  induction us generalizing vs with
  | nil => cases f; exact .nil
  | cons b bs ih => cases f with | cons g f => exact .cons g (ih f)

/-- Actual closed arguments matched against the normal letters of a path. -/
def Supply (us vs : List T) : Prop := Pairwise (fun a b => a.Closed ∧ a ≋ b) us vs

theorem Supply.literal (c : ∀ a ∈ as, a.Closed) : Supply as as :=
  pw_rfl (fun _ e => ⟨c _ e, .refl _⟩)

theorem Supply.nil : Supply [] [] := Pairwise.nil

theorem Supply.cons (a : t.Closed ∧ t ≋ u) (h : Supply us vs) :
    Supply (t :: us) (u :: vs) := Pairwise.cons a h

theorem Supply.append (f : Supply as bs) (g : Supply us vs) :
    Supply (as ++ us) (bs ++ vs) := pw_cat f g

theorem Supply.length (f : Supply us vs) : us.length = vs.length := pw_len f

theorem Supply.closed (h : Supply us vs) : ∀ t ∈ us, t.Closed := by
  unfold Supply at h
  induction h with
  | nil => simp
  | cons e _ ih =>
    intro t g
    rcases List.mem_cons.mp g with rfl | h
    · exact e.1
    · exact ih _ h

theorem Supply.eqv (h : Supply us vs) : Pairwise BEqv us vs :=
  Pairwise.imp h (fun e => e.2)

theorem Supply.normalize (h : Supply us vs) (t : T) : spine t us ≋ spine t vs :=
  pw_spine_eqv h.eqv (.refl _)

theorem Supply.split (f : Supply us (as ++ bs)) :
    ∃ xs ys, us = xs ++ ys ∧ Supply xs as ∧ Supply ys bs := pw_split_right f

theorem Supply.inv (f : Supply us (a :: as)) :
    ∃ b bs, us = b :: bs ∧ (b.Closed ∧ b ≋ a) ∧ Supply bs as := by
  cases f with
  | cons e f => exact ⟨_,_,rfl,e,f⟩

theorem Supply.weak (f : Supply us vs) (l : Word vs) (h : Weak a) : Weak (spine a us) :=
  (l.weak h).eqv (f.normalize _).symm (closed_spine h.closed f.closed)

theorem Supply.tree (f : Supply us vs) (l : Path p vs q) (h : Tree p a) :
    Tree q (spine a us) :=
  (h.path l).eqv (f.normalize _).symm (closed_spine h.1 f.closed)

/-- Agreement of event records preserves a suffix, including its β-classes. -/
theorem agr_split (h : Agr (spine t us) u) :
    ∃ v vs, u = spine v vs ∧ Agr t v ∧ Pairwise BEqv us vs := by
  induction us using bySnoc generalizing u with
  | nil => exact ⟨_,[],rfl,h,.nil⟩
  | snoc us a ih =>
    rw [spine_snoc] at h
    cases h with
    | @app _ _ _ b e f =>
      obtain ⟨v,vs,rfl,g,d⟩ := ih e
      exact ⟨v,vs ++ [b],(spine_snoc ..).symm,g,pw_cat d (.cons f .nil)⟩

theorem supply_transport (h : Agr (spine t us) u) (cl : u.Closed) (d : Supply us as) :
    ∃ v vs, u = spine v vs ∧ Agr t v ∧ v.Closed ∧ Supply vs as := by
  obtain ⟨v,vs,rfl,g,f⟩ := agr_split h
  obtain ⟨cv,cs⟩ := sub_spine_closed cl
  refine ⟨v,vs,rfl,g,cv,?_⟩
  have eqv := f.sync d.eqv (U := BEqv) (fun a b => a.symm.trans b)
  clear f d h g cl cv
  induction eqv with
  | nil => exact .nil
  | cons e _ ih => exact .cons ⟨cs _ (by simp),e⟩ (ih (fun _ g => cs _ (by simp [g])))

theorem head_split (h : HeadRed t (spine u us)) :
    ∃ v vs, t = spine v vs ∧ HeadRed v u ∧ Pairwise Red vs us := by
  induction us using bySnoc generalizing t with
  | nil => exact ⟨_,[],rfl,h,.nil⟩
  | snoc us a ih =>
    rw [spine_snoc] at h
    cases h with
    | @app _ _ b _ e f =>
      obtain ⟨v,vs,rfl,g,d⟩ := ih e
      exact ⟨v,vs ++ [b],(spine_snoc ..).symm,g,pw_cat d (.cons f .nil)⟩

theorem comb_result (e : comb p m = comb q n) (z : p+m = q+n) : p = q ∧ m = n := by
  have inj : ∀ {t u : T} {k}, lams k t = lams k u → t = u := by
    intro t u k h
    induction k with
    | zero => exact h
    | succ _ ih => exact ih (T.lam.inj h)
  unfold comb at e
  rw [show p + (m+2) = q + (n+2) by omega] at e
  have h := (neutral_inj (T.app.inj (inj e)).2).1
  omega

theorem I_ne_comb (p m : Nat) : I ≠ comb p m := by
  intro e
  cases e

theorem Move.reverse (h : Move p a r) (g : Move q a r) : p = q := by
  generalize eq : a = b at g
  generalize er : r = s at g
  cases h <;> cases g
  · exact (comb_result eq er).1
  · exact (I_ne_comb _ _ eq.symm).elim
  · exact (I_ne_comb _ _ eq).elim
  · omega

theorem Path.reverse (h : Path p as r) (g : Path q as r) : p = q := by
  induction h generalizing q with
  | nil => cases g; rfl
  | cons a _ ih =>
    cases g with
    | cons b g =>
      cases ih g
      exact a.reverse b

end EHKP
