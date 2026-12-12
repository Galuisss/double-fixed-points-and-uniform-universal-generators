import EHKP.InversionCore

/-!
# Single erasures

A nontrivial patch permits erasing one position of its target. On a
neutral spine of variables, such an erasure either destroys the head
or replaces a single argument by Ω.
-/

namespace EHKP.Inversion
open Statman Statman.Hole

variable {a b c t u v w z : T} {i k n : Nat} {as bs es ts us vs : List T}

inductive Erase : T → T → Prop
  | root {t : T} : Erase t omega
  | lam {u v : T} : Erase u v → Erase (.lam u) (.lam v)
  | left {t u v : T} : Erase t u → Erase (t ⬝ v) (u ⬝ v)
  | right {t u v : T} : Erase u v → Erase (t ⬝ u) (t ⬝ v)

theorem Erase.restore (h : Erase a b) (i : Nat) : Patch i b a := by
  induction h generalizing i with
  | root => exact .loop
  | lam _ ih => exact .lam (ih _)
  | left _ ih => exact .app (ih _) (.refl ..)
  | right _ ih => exact .app (.refl ..) (ih _)

theorem Patch.erase (h : Patch k t u) : t = u ∨ ∃ v, Erase u v ∧ Patch k t v := by
  induction h with
  | var => exact .inl rfl
  | lam _ ih =>
    rcases ih with rfl | ⟨_,d,g⟩
    · exact .inl rfl
    · exact .inr ⟨_,d.lam,g.lam⟩
  | app l r ih ig =>
    rcases ih with rfl | ⟨_,d,g⟩
    · rcases ig with rfl | ⟨_,d,g⟩
      · exact .inl rfl
      · exact .inr ⟨_,d.right,.app l g⟩
    · exact .inr ⟨_,d.left,.app g r⟩
  | block e => exact .inr ⟨_,.root,.block e⟩
  | loop => exact .inr ⟨_,.root,.loop⟩

theorem erase_list (h : Pairwise (To 0) es ts) :
    Pairwise Red es ts ∨ ∃ as a b bs, ts = as ++ a :: bs ∧ Erase a b ∧
      Pairwise (To 0) es (as ++ b :: bs) := by
  induction h with
  | nil => exact .inl .nil
  | @cons u v es ts e f ih =>
    rcases ih with g | ⟨as,a,b,bs,rfl,d,r⟩
    · obtain ⟨_,l,y⟩ := e
      rcases y.erase with rfl | ⟨_,d,r⟩
      · exact .inl (.cons l g)
      · exact .inr ⟨[],_,_,_,rfl,d,.cons ⟨_,l,r⟩ f⟩
    · exact .inr ⟨v :: as,a,b,bs,rfl,d,.cons e r⟩

theorem omega_spine (us : List T) : ¬ Emits (n+1) (spine omega us) :=
  fun h => h.no_loop (omega_head.spine us)

theorem Erase.lams_inv (h : Erase (lams n t) u) :
    (∃ v, u = lams n v ∧ Erase t v) ∨ ∃ j, j ≤ n ∧ u = lams j omega := by
  induction n generalizing u with
  | zero => exact .inl ⟨_,rfl,h⟩
  | succ n ih =>
    cases h with
    | root => exact .inr ⟨0,by omega,rfl⟩
    | lam e =>
      rcases ih e with ⟨_,rfl,g⟩ | ⟨j,l,rfl⟩
      · exact .inl ⟨_,rfl,g⟩
      · exact .inr ⟨j+1,by omega,rfl⟩

theorem Erase.supply (h : Erase (lams as.length t) u) (o : Emits (n+1) (spine u (as ++ bs))) :
    ∃ v, Erase t v ∧ Emits (n+1) (spine (v.sub (bind as)) bs) := by
  rcases h.lams_inv with ⟨v,rfl,g⟩ | ⟨j,l,rfl⟩
  · rw [spine_append] at o
    exact ⟨v,g,o.hs ((lams_hs v as).spine _)⟩
  · have z : j ≤ (as ++ bs).length := by simp; omega
    have d := (lams_hs omega ((as ++ bs).take j)).spine ((as ++ bs).drop j)
    rw [List.length_take, Nat.min_eq_left z, ← spine_append,List.take_append_drop,
      omega_closed.sub] at d
    exact (omega_spine _ (o.hs d)).elim

def Missing (us vs : List T) :=
  ∃ as a bs, us = as ++ a :: bs ∧ vs = as ++ omega :: bs

theorem Missing.append (h : Missing us vs) (as bs : List T) :
    Missing (as ++ us ++ bs) (as ++ vs ++ bs) := by
  obtain ⟨ts,a,rs,rfl,rfl⟩ := h
  exact ⟨as ++ ts,a,rs ++ bs,by simp,by simp⟩

def Damage (t : T) (us : List T) (b : T) :=
    (∃ vs, b = spine omega vs) ∨ ∃ vs, Missing us vs ∧ b = spine t vs

theorem Damage.snoc (h : Damage t us b) (a : T) : Damage t (us ++ [a]) (b ⬝ a) := by
  rcases h with ⟨vs,rfl⟩ | ⟨vs,r,rfl⟩
  · exact .inl ⟨vs ++ [a],(spine_snoc ..).symm⟩
  · exact .inr ⟨vs ++ [a],r.append [] [a],(spine_snoc ..).symm⟩

theorem Erase.neutral (h : Erase (spine (.var i) us) b)
    (vars : ∀ a ∈ us, ∃ j, a = .var j) (s : Nat → T) :
    Damage (s i) (us.map (T.sub s)) (b.sub s) := by
  induction us using bySnoc generalizing b with
  | nil =>
    cases h
    rw [omega_closed.sub]
    exact .inl ⟨[],rfl⟩
  | snoc us u ih =>
    rw [spine_snoc] at h
    rw [List.map_append,List.map_singleton]
    cases h with
    | root =>
      rw [omega_closed.sub]
      exact .inl ⟨[],rfl⟩
    | left g =>
      exact (ih g (fun _ h => vars _ (by simp [h]))).snoc _
    | right g =>
      obtain ⟨j,l,rfl⟩ := vars u (by simp)
      cases g
      rw [T.sub_app,omega_closed.sub,spine_sub,T.sub_var]
      exact .inr ⟨_ ++ [omega],⟨_,_,[],rfl,rfl⟩,(spine_snoc ..).symm⟩

theorem Erase.chain (h : Erase (EHKP.chain us) b)
    (ne : us ≠ []) (vars : ∀ a ∈ us, ∃ j, a = .var j) (s : Nat → T) :
    (∃ vs, b.sub s = spine omega vs) ∨
      ∃ vs, Missing (us.map (T.sub s)) vs ∧ b.sub s = EHKP.chain vs := by
  obtain ⟨u,us,rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨j,l,rfl⟩ := vars u (by simp)
  rw [chain_cons] at h
  rcases h.neutral (fun _ g => vars _ (by simp [g])) s with l | ⟨vs,g,d⟩
  · exact .inl l
  · rw [List.map_cons,T.sub_var]
    exact .inr ⟨s j :: vs,by simpa using g.append [s j] [],d⟩

end EHKP.Inversion
