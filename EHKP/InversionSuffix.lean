import EHKP.InversionLetter
import EHKP.Pass

/-!
# Reading the last letter from a generic observation

The pending stack always contains the current arity. A fixed letter
passes control to the next letter. An occurrence of the observer can
emit a unary head only at the very end.
-/

namespace EHKP.Inversion
open Statman Statman.Hole

variable {a b c t u v w : T} {i j k m n p q r : Nat} {ts us vs es fs : List T}

theorem obs_var (o : Obs (spine (.var i) us)) : i = 0 ∧ ∃ v, us = [v] ∧ Obs v := by
  obtain ⟨v,e,h⟩ := o.head
  obtain ⟨rfl,rfl⟩ := neutral_inj (j := 0) (vs := [v]) (neutral_hs_inv e)
  exact ⟨rfl,v,rfl,h⟩

theorem obs_arity (o : Obs (spine (.var i) us)) : us.length = 1 := by
  obtain ⟨_,v,rfl,_⟩ := obs_var o
  rfl

theorem obs_lams (o : Obs (spine (lams n t) us)) :
    n ≤ us.length ∧ Obs (spine (t.sub (bind (us.take n))) (us.drop n)) := by
  by_cases e : n ≤ us.length
  · refine ⟨e,?_⟩
    have d := lams_hs t (us.take n)
    rw [List.length_take, Nat.min_eq_left e] at d
    have f := d.spine (us.drop n)
    rw [← spine_append, List.take_append_drop] at f
    exact o.hs f
  · obtain ⟨_,d⟩ := lams_short n t (Nat.lt_of_not_le e)
    exact (no_lam (o.hs d)).elim

theorem observer_arity (o : Obs (spine (lams j (spine (.var (0+j)) us)) es)) :
    us.length + (es.length - j) = 1 := by
  obtain ⟨l,d⟩ := obs_lams o
  have a := bind_high [] (es.take j) 0
  simp only [List.nil_append,List.length_take,Nat.min_eq_left l,Nat.add_zero,
    bind_nil] at a
  rw [spine_sub,T.sub_var,Nat.zero_add,a,← spine_append] at d
  simpa using obs_arity d

theorem core (o : Obs (spine c es)) (ne : es ≠ [])
    (h : Layer p (c.sub (atD 0 m))) :
    ∃ b u, Red c (lams (p+1) b) ∧ To (0+(p+1)) b (chain (vec 0 (p+1)) ⬝ u) := by
  obtain ⟨r,h⟩ := h
  rw [vec_succ,chain_cons,← spine_snoc] at h
  rcases expose h with ⟨us,e,d⟩ | ⟨j,us,_,e,d⟩
  · obtain ⟨vs,ws,rfl,g,f⟩ := pw_split d
    cases f with
    | @cons u _ _ _ _ g' =>
      cases g'
      refine ⟨_,u,e,?_⟩
      rw [vec_succ,chain_cons,spine_snoc]
      apply To.app _ (.refl ..)
      apply (To.refl _ _).spine
      have z : ∀ a ∈ vec 0 p, ∃ i, a = .var i := by
        intro a h
        obtain ⟨_,rfl,_⟩ := mem_vec h
        exact ⟨_,rfl⟩
      clear e d h
      generalize vec 0 p = bs at g z
      induction g with
      | nil => exact .nil
      | @cons _ a _ _ d _ ih =>
        obtain ⟨_,rfl⟩ := z a (by simp)
        exact .cons (var_to d) (ih (fun _ r => z _ (by simp [r])))
  · have l := observer_arity (o.red (e.spine es))
    have n := List.length_pos_iff.mpr ne
    cases us with
    | nil =>
      obtain ⟨a,b⟩ := compare_bare (m := m) (j := j) d
      omega
    | cons u us =>
      cases us with
      | nil =>
        obtain ⟨a,b,_⟩ := compare_one (m := m) (j := j) (t := u.sub (atD (0+j) m)) d
        simp only [List.length_cons,List.length_nil] at l
        omega
      | cons =>
        simp only [List.length_cons] at l
        omega

theorem dispatch_of_layer (o : Obs (spine (lams (p+1) (chain (vec 0 (p+1)) ⬝ u)) ts)) :
    p+1 ≤ ts.length ∧ ∃ t, Obs (dispatch p ts t) := by
  obtain ⟨e,f⟩ := obs_lams o
  have s := vec_bind (ts.take (p+1))
  rw [List.length_take, Nat.min_eq_left e] at s
  rw [T.sub_app,chain_sub (vec_ne_nil 0 p),s] at f
  exact ⟨e,_,by rw [dispatch_eq e]; exact f⟩

theorem invert_list (h : Pairwise (fun e f => e.sub (atD 0 m) ≋ f) es fs)
    (l : Path p fs r) :
    ∃ ts, Pairwise (To 0) es ts ∧ Pairwise (fun b f => Form m f b) ts fs := by
  induction l generalizing es with
  | nil => cases h; exact ⟨[],.nil,.nil⟩
  | cons a _ ih =>
    cases h with
    | cons e f =>
      obtain ⟨t,g,d⟩ := invert_letter (a.normal.pull e) a
      obtain ⟨ts,r,k⟩ := ih f
      exact ⟨t :: ts,.cons g r,.cons d k⟩

def Last (z : T) := z = x ∨ z = eta

theorem eta_h (u : T) : H (eta ⬝ u) (x ⬝ u) := .root

theorem call_arity (o : Obs (spine (.lam (.var 1 ⬝ b)) (u :: us))) :
    us = [] ∧ Obs (b.inst u) := by
  have d := o.hs ((H.root (b := .var 1 ⬝ b) (u := u)).hs.spine us)
  change Obs (spine (.var 0) (b.inst u :: us)) at d
  obtain ⟨_,_,e,g⟩ := obs_var d
  cases e
  exact ⟨rfl,g⟩

theorem call_len (o : Obs (spine (.lam (.var 1 ⬝ b)) us)) :
    ∃ u, us = [u] ∧ Obs (b.inst u) := by
  cases us with
  | nil => exact (no_lam o).elim
  | cons =>
    obtain ⟨rfl,e⟩ := call_arity o
    exact ⟨_,rfl,e⟩

theorem stack_len (us : List T) (t : T) (p : Nat) :
    (us.take p ++ t :: us.drop p).length = us.length + 1 := by
  simp
  omega

theorem pass_bound (h : Move p a q) (l : p+1 ≤ (a :: us).length)
    (o : Obs (dispatch p (a :: us) t)) : q+1 ≤ us.length := by
  cases h with
  | pop => simpa using l
  | give p m =>
    rw [dispatch_cons,comb] at o
    have f := (obs_lams o).1
    rw [stack_len] at f
    omega

theorem last_dispatch (h : Pairwise (fun b f => Form m f b) ts fs) (l : Path p fs r)
    (e : p+1 ≤ ts.length) (o : Obs (dispatch p ts t)) :
    ∃ ws z, fs = ws ++ [D m] ∧ Path p ws 0 ∧ Last z ∧ ts = ws ++ [z] := by
  induction l generalizing ts t with
  | nil => cases h; contradiction
  | @cons p q r a fs g l ih =>
    cases h with
    | @cons b _ us _ d f =>
      have finish : a = D m → Last b → (us.take p ++ t :: us.drop p).length = 1 →
          ∃ ws z, a :: fs = ws ++ [D m] ∧ Path p ws 0 ∧ Last z ∧ b :: us = ws ++ [z] := by
        intro eq y z
        rw [stack_len] at z
        simp only [List.length_cons] at e
        obtain rfl : p = 0 := by omega
        obtain rfl : us = [] := List.length_eq_zero_iff.mp (by omega)
        cases f
        exact ⟨[],b,by rw [eq]; rfl,.nil _,y,rfl⟩
      cases d with
      | fixed =>
        have k := pass_bound g e o
        obtain ⟨ws,z,rfl,r,y,rfl⟩ := ih f k (o.hs (g.pass k t))
        exact ⟨a :: ws,z,rfl,.cons g r,y,rfl⟩
      | bare eq =>
        rw [dispatch_cons] at o
        exact finish eq (.inl rfl) (obs_arity o)
      | wrap eq =>
        rw [dispatch_cons] at o
        obtain ⟨_,k,_⟩ := call_len (b := x) o
        exact finish eq (.inr rfl) (by rw [k]; rfl)
      | extra b eq =>
        rw [dispatch_cons] at o
        obtain ⟨_,_,g⟩ := call_len (b := .lam b) o
        exact (no_lam g).elim

theorem scoped_parts (s : (spine t us).Scoped n) :
    t.Scoped n ∧ ∀ a ∈ us, a.Scoped n := by
  induction us generalizing t with
  | nil => exact ⟨s,by simp⟩
  | cons a us ih =>
    obtain ⟨e,g⟩ := ih (t := t ⬝ a) s
    exact ⟨e.1,by intro b h; rcases List.mem_cons.mp h with rfl | h; exact e.2; exact g _ h⟩

theorem temporary (sc : (spine c es).Scoped 1) (o : Obs (spine c es)) (ne : es ≠ [])
    (h : Layer p (plug c (D m))) (a : Pairwise (fun e f => plug e (D m) ≋ f) es fs)
    (l : Path p fs r) :
    (∃ b, Red c (lams (p+1) b)) ∧
    ∃ ws z, fs = ws ++ [D m] ∧ Path p ws 0 ∧ Last z ∧ Pairwise (To 0) es (ws ++ [z]) := by
  obtain ⟨s,g⟩ := scoped_parts sc
  rw [← atD_plug s] at h
  obtain ⟨b,u,e,d⟩ := core o ne h
  have f : Pairwise (fun e f => e.sub (atD 0 m) ≋ f) es fs := by
    clear l o ne sc
    induction a with
    | nil => exact .nil
    | cons k _ ih =>
      exact .cons (by rw [atD_plug (g _ (by simp))]; exact k) (ih (fun _ h => g _ (by simp [h])))
  obtain ⟨ts,w,k⟩ := invert_list f l
  have v := ((To.lams d).spine w).obs (o.red (e.spine es))
  obtain ⟨r,_,y⟩ := dispatch_of_layer v
  obtain ⟨ws,z,rfl,mv,mz,rfl⟩ := last_dispatch k l r y
  exact ⟨⟨_,e⟩,ws,z,rfl,mv,mz,w⟩

end EHKP.Inversion

namespace EHKP
open Statman Statman.Hole

/-- A nonempty path read after specialization ends at that specializer,
and the preceding path ends at state zero. -/
theorem suffix_inversion {c : T} {es fs : List T} {p r m : Nat}
    (sc : (spine c es).Scoped 1) (o : Obs (spine c es)) (ne : es ≠ [])
    (h : Layer p (plug c (D m))) (a : Pairwise (fun e f => plug e (D m) ≋ f) es fs)
    (l : Path p fs r) : ∃ ws, fs = ws ++ [D m] ∧ Path p ws 0 := by
  obtain ⟨_,ws,_,e,k,_⟩ := Inversion.temporary sc o ne h a l
  exact ⟨ws,e,k⟩

end EHKP
