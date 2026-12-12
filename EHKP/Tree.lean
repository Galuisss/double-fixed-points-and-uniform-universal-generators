import EHKP.Pass

namespace EHKP
open Statman Statman.Hole

variable {as bs xs us vs ws : List T} {a b t u v c d g : T} {i j k m n p q r : Nat}

/-- At state p, every complete supply of p + 1 arguments repeats as a block
on all finite observations. -/
def Tree (p : Nat) (t : T) : Prop :=
  t.Closed ∧ ∀ xs : List T, xs.length = p+1 → ∀ n, ∃ u,
    Red (spine t xs) (pref (chain xs) n u)

theorem weak_tree (h : Weak t) : Tree 0 t := by
  refine ⟨h.closed, ?_⟩
  intro xs len n
  obtain ⟨u,e⟩ := h.obs n
  rcases List.length_eq_one_iff.mp len with ⟨a,rfl⟩
  have r := e.sub (ext a T.var)
  rw [T.sub_app,h.closed.sub,pref_sub] at r
  exact ⟨_,r⟩

theorem Tree.weak (h : Tree 0 t) : Weak t :=
  ⟨h.1, h.2 [x] rfl⟩

private theorem red_chain_pref (e : Red (pref (chain (vec 0 (p+1))) n t) u) :
    ∃ v, u = pref (chain (vec 0 (p+1))) n v := by
  induction n generalizing u with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    rw [pref, vec, chain_cons, ← spine_snoc] at e
    obtain ⟨xs,h,f⟩ := neutral_red_inv e
    have norm : ∀ a ∈ vec 0 p, Normal a := by
      intro a g
      obtain ⟨_,rfl,_⟩ := mem_vec g
      exact .var
    have last : ∀ {as bs : List T} {c : T},
        (∀ a ∈ as, Normal a) → Pairwise Red (as ++ [c]) bs →
        ∃ d, bs = as ++ [d] ∧ Red c d := by
      intro as bs c h g
      induction as generalizing bs with
      | nil =>
        cases g with
        | cons e g =>
          cases g
          exact ⟨_,rfl,e⟩
      | cons a as ii =>
        cases g with
        | cons e g =>
          obtain ⟨d,rfl,hd⟩ := ii (fun a h' => h a (by simp [h'])) g
          rw [(h a (by simp)).red e]
          exact ⟨_,rfl,hd⟩
    obtain ⟨d,rfl,r⟩ := last norm f
    obtain ⟨v,rfl⟩ := ih r
    exact ⟨v,by rw [h,spine_snoc]; rfl⟩

theorem Tree.eqv (h : Tree p t) (e : t ≋ u) (c : u.Closed) : Tree p u := by
  refine ⟨c,?_⟩
  intro xs len n
  obtain ⟨v, f⟩ := h.2 (vec 0 (p+1)) (by simp) n
  obtain ⟨w, g, k⟩ := (e.symm.spine _).trans f.eqv
  obtain ⟨b, rfl⟩ := red_chain_pref k
  have z := g.sub (bind xs)
  have hv : (vec 0 (p+1)).map (T.sub (bind xs)) = xs := by
    simpa only [len] using vec_bind xs
  rw [spine_sub, c.sub, hv, pref_sub, chain_sub (vec_ne_nil _ _), hv] at z
  exact ⟨_,z⟩

theorem Move.iter (h : Move p a q) (l : xs.length = q+1) (n : Nat) (t : T) :
    Red (spine (pref (chain (a :: xs.take p)) n t) (xs.drop p))
      (pref (chain xs) n (spine t (xs.drop p))) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pref,pref,chain_cons,← spine_snoc, ← spine_append,List.append_assoc,List.singleton_append]
    have e := h.pass (us := xs) (Nat.le_of_eq l.symm) (pref (spine a (xs.take p)) n t)
    rw [dispatch_cons, dispatch_eq (Nat.le_of_eq l.symm), List.take_of_length_le
      (Nat.le_of_eq l), List.drop_eq_nil_of_le (Nat.le_of_eq l), spine] at e
    exact e.red.trans (ih.right _)

theorem Tree.move (h : Tree p t) (f : Move p a q) : Tree q (t ⬝ a) := by
  refine ⟨h.1.app f.closed, ?_⟩
  intro xs len n
  have hu : (a :: xs.take p).length = p+1 := by
    have := f.lower
    simp only [List.length_cons,List.length_take]
    omega
  obtain ⟨u,e⟩ := h.2 (a :: xs.take p) hu n
  exact ⟨_, by
    have g := (e.spine (xs.drop p)).trans (f.iter len n u)
    rw [← spine_append,List.cons_append,List.take_append_drop] at g
    exact g⟩

theorem Tree.path (h : Tree p t) (f : Path p as q) : Tree q (spine t as) := by
  induction f generalizing t with
  | nil => exact h
  | cons m _ ih => exact ih (h.move m)

theorem Word.weak (h : Word as) (w : Weak t) : Weak (spine t as) :=
  ((weak_tree w).path h).weak

theorem Move.first (m : Nat) : Move 0 (D m) m := by
  simpa [D] using Move.give 0 m

private theorem red_right (e : Red (t ⬝ x) u) :
    (∃ v, Red t (.lam v) ∧ Red (v.inst x) u) ∨ ∃ t', u = t' ⬝ x := by
  generalize eq : t ⬝ x = w at e
  induction e generalizing t with
  | refl => exact .inr ⟨_, eq.symm⟩
  | step h red ih =>
    rw [← eq] at h
    cases h with
    | app f a =>
      cases a
      rcases ih rfl with ⟨v,g,r⟩|g
      · exact .inl ⟨_,.step f g,r⟩
      · exact .inr g
    | beta f a =>
      cases a
      exact .inl ⟨_, f.red.lam,red⟩

private theorem fresh_inst (b : T) : (b.ren (upRen Nat.succ)).inst x = b := by
  rw [T.inst,T.sub_ren]
  have e : (fun i => ext x T.var (upRen Nat.succ i)) = T.var := by
    funext i
    cases i <;> rfl
  rw [e,T.sub_id]

/-- Remove fresh tests from the right. The last result is an abstraction or
has a final argument distinct from the fresh variable. -/
theorem close_tests (cl : c.Closed) (e : Red (spine c (vec 0 n)) t)
    (nt : ∀ u, t ≠ u ⬝ x) : Red c (lams n t) := by
  induction n generalizing t with
  | zero => exact e
  | succ n ih =>
    rw [vec_snoc,spine_snoc,← vec_shift Nat.succ 0 n (j := 1) (by intros; omega)] at e
    have v : spine c ((vec 0 n).map (T.ren Nat.succ)) = (spine c (vec 0 n)).ren Nat.succ := by
      rw [spine_ren, cl.ren]
    rw [v] at e
    rcases red_right e with ⟨u,f,g⟩ | ⟨_,k⟩
    · obtain ⟨w, fw, kw⟩ := red_lift f
      cases w with
      | app | var => cases kw
      | lam b =>
        rw [T.ren_lam] at kw
        rw [T.lam.inj kw, fresh_inst] at g
        rw [lams_snoc]
        exact ih (fw.trans g.lam) (by intro u h; cases h)
    · exact (nt _ k).elim

theorem Tree.layer (h : Tree p c) : Layer p c := by
  obtain ⟨v, e⟩ := h.2 (vec 0 (p+1)) (by simp) 2
  refine ⟨chain (vec 0 (p+1)) ⬝ v, close_tests h.1 e ?_⟩
  intro u he
  cases he

theorem tree_plug (o : Obs g) (sc : g.Scoped 1) (cl : d.Closed) (e : d ≋ D m) :
    Tree m (plug g d) := by
  have w : Weak (.lam g) := ⟨sc, o.expand (by simpa only [sc.inst_x] using Red.beta g x)⟩
  have c : (plug g d).Closed := by
    apply sc.sub
    intro i hi
    obtain rfl : i = 0 := by omega
    exact cl
  exact ((weak_tree w).move (Move.first m)).eqv
    ((e.symm.right _).trans (Red.beta g d).eqv) c

theorem weak_layer (w : Weak t) : Layer 0 t := (weak_tree w).layer

theorem Word.fixed (h : Word as) (cl : t.Closed) (e : t ⬝ x ≋ x ⬝ (t ⬝ x)) :
    spine t as ⬝ x ≋ x ⬝ (spine t as ⬝ x) := by
  cases as with
  | nil => exact e
  | cons a as =>
    have g := e.sub (ext a T.var)
    simp only [T.sub_app,cl.sub,x,T.sub_var,ext_zero] at g
    exact ((g.spine as).left x).trans (Path.release h (t ⬝ a) x).eqv

theorem Word.nil : Word [] := Path.nil _
theorem Word.delta : Word [δ] := .cons (.give 0 0) (.nil _)

theorem Word.last_delta (h : Word as) : Word (as ++ [δ]) := h.append .delta

end EHKP
