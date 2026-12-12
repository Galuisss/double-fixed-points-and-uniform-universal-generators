import EHKP.Basic

namespace EHKP
open Statman Statman.Hole

variable {as bs cs us vs ws : List T} {a b t u v : T} {i j k m n p q r : Nat}

@[simp] theorem chain_cons (a : T) (as : List T) : chain (a :: as) = spine a as := rfl

theorem chain_append (ne : as ≠ []) (bs : List T) :
    chain (as ++ bs) = spine (chain as) bs := by
  cases as with
  | nil => contradiction
  | cons => exact spine_append ..

theorem chain_sub (ne : as ≠ []) (s : Nat → T) :
    (chain as).sub s = chain (as.map (T.sub s)) := by
  cases as with
  | nil => contradiction
  | cons => exact spine_sub ..

theorem chain_ren (ne : as ≠ []) (f : Nat → Nat) :
    (chain as).ren f = chain (as.map (T.ren f)) := by
  cases as with
  | nil => contradiction
  | cons => exact spine_ren ..

theorem scoped_spine (h : t.Scoped n) (s : ∀ a ∈ as, a.Scoped n) :
    (spine t as).Scoped n := by
  induction as generalizing t with
  | nil => exact h
  | cons a as ih =>
    exact ih (t := t ⬝ a) ⟨h, s a (by simp)⟩ (fun _ f => s _ (by simp [f]))

theorem scoped_chain (ne : as ≠ []) (s : ∀ a ∈ as, a.Scoped n) : (chain as).Scoped n := by
  cases as with
  | nil => contradiction
  | cons a as => exact scoped_spine (s a (by simp)) (fun _ f => s _ (by simp [f]))

theorem closed_spine (h : t.Closed) (s : ∀ a ∈ as, a.Closed) : (spine t as).Closed :=
  scoped_spine h s

theorem sub_closed_list (s : ∀ a ∈ as, a.Closed) (σ : Nat → T) :
    as.map (T.sub σ) = as :=
  (List.map_congr_left (l := as) (g := id) (fun u h => (s u h).sub σ)).trans (List.map_id _)

theorem closed_spine_sub (t : T) (s : ∀ a ∈ as, a.Closed) (σ : Nat → T) :
    (spine t as).sub σ = spine (t.sub σ) as := by
  rw [spine_sub, sub_closed_list s]

@[simp] theorem vec_length (k n : Nat) : (vec k n).length = n := by
  induction n <;> simp_all [vec]

@[simp] theorem vec_ne_nil (k n : Nat) : vec k (n+1) ≠ [] := by simp [vec]

theorem mem_vec (h : a ∈ vec k n) : ∃ i, a = .var (k+i) ∧ i < n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | g
    · exact ⟨_, rfl, Nat.lt_succ_self _⟩
    obtain ⟨i, e, hi⟩ := ih g
    exact ⟨_, e, by omega⟩

theorem vec_scoped (h : a ∈ vec k n) (le : k+n ≤ m) : a.Scoped m := by
  obtain ⟨i, rfl, hi⟩ := mem_vec h
  change k+i < m
  omega

theorem vec_shift (f : Nat → Nat) (k n : Nat)
    (h : ∀ i, i < n → f (k+i) = j+i) :
    (vec k n).map (T.ren f) = vec j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vec, vec, List.map_cons, T.ren_var, h n (by omega)]
    exact congrArg _ (ih (fun i hi => h i (by omega)))

theorem vec_snoc (k n : Nat) : vec k (n+1) = vec (k+1) n ++ [.var k] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vec, ih, vec.eq_2 (k+1) n, List.cons_append]
    congr 2
    omega

theorem vec_split (k n m : Nat) : vec k (n+m) = vec (k+m) n ++ vec k m := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    rw [Nat.succ_add, vec, ih, vec.eq_2 (k+m) n, List.cons_append]
    congr 2
    omega

theorem lams_snoc (n : Nat) (t : T) : lams (n+1) t = lams n (.lam t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lams, ih]; rfl

theorem lams_closed (h : t.Scoped n) : (lams n t).Closed := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => rw [lams_snoc]; exact ih (t := .lam t) h

theorem lams_normal (h : Normal t) (n : Nat) : Normal (lams n t) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .lam ih

theorem lams_reads (h : Reads t) (n : Nat) : Reads (lams n t) := by
  induction n with
  | zero => exact h
  | succ n ih => exact Reads.lam ih

theorem lams_red (h : Red t u) (n : Nat) : Red (lams n t) (lams n u) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.lam

theorem lams_red_inv (h : Red (lams n t) u) : ∃ v, u = lams n v ∧ Red t v := by
  induction n generalizing u with
  | zero => exact ⟨_, rfl, h⟩
  | succ n ih =>
    obtain ⟨b, rfl, e⟩ := Red.lam_inv h
    obtain ⟨v, rfl, f⟩ := ih e
    exact ⟨v, rfl, f⟩

/-- Simultaneous environment obtained by supplying arguments in order. -/
def bind (as : List T) : Nat → T :=
  as.foldl (fun s a => ext a s) T.var

@[simp] theorem bind_nil : bind [] = T.var := rfl

@[simp] theorem bind_snoc (as : List T) (a : T) : bind (as ++ [a]) = ext a (bind as) := by
  simp [bind]

theorem bind_high (us vs : List T) (i : Nat) :
    bind (us ++ vs) (vs.length+i) = bind us i := by
  induction vs using bySnoc with
  | nil => simp
  | snoc vs v ih =>
    rw [← List.append_assoc, bind_snoc, List.length_append, List.length_singleton,
      Nat.succ_add, ext_succ, ih]

theorem bind_low (us : List T) (h : i < vs.length) :
    bind (us ++ vs) i = bind vs i := by
  induction vs using bySnoc generalizing i with
  | nil => contradiction
  | snoc vs v ih =>
    rw [← List.append_assoc, bind_snoc, bind_snoc]
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

theorem vec_bind (as : List T) : (vec 0 as.length).map (T.sub (bind as)) = as := by
  induction as using bySnoc with
  | nil => rfl
  | snoc as a ih =>
    rw [List.length_append, List.length_singleton, vec_snoc, List.map_append, bind_snoc]
    have e : (vec 1 as.length).map (T.sub (ext a (bind as))) =
        (vec 0 as.length).map (T.sub (bind as)) := by
      rw [← vec_shift Nat.succ 0 as.length (j := 1) (by intros; omega), List.map_map]
      apply List.map_congr_left
      intro u _
      simp [T.sub_ren]
    rw [e, ih]
    rfl

theorem vec_bind_high (us vs : List T) :
    (vec vs.length us.length).map (T.sub (bind (us ++ vs))) = us := by
  have e : (vec vs.length us.length).map (T.sub (bind (us ++ vs))) =
      (vec 0 us.length).map (T.sub (bind us)) := by
    rw [← vec_shift (vs.length + ·) 0 us.length (j := vs.length) (by intros; omega),
      List.map_map]
    apply List.map_congr_left
    intro a h
    obtain ⟨i,rfl,_⟩ := mem_vec h
    exact bind_high ..
  rw [e, vec_bind]

theorem vec_bind_low (us vs : List T) :
    (vec 0 vs.length).map (T.sub (bind (us ++ vs))) = vs := by
  have e : (vec 0 vs.length).map (T.sub (bind (us ++ vs))) =
      (vec 0 vs.length).map (T.sub (bind vs)) := by
    apply List.map_congr_left
    intro a h
    obtain ⟨i,rfl,hi⟩ := mem_vec h
    exact bind_low _ (by omega)
  rw [e, vec_bind]

theorem sub_up_inst (t u : T) (s : Nat → T) :
    (t.sub (up s)).inst u = t.sub (ext u s) := by
  rw [T.inst, T.sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((s i).ren Nat.succ).inst u = _
    rw [T.inst_ren_succ]
    rfl

theorem lams_hs (b : T) (us : List T) :
    Hs (spine (lams us.length b) us) (b.sub (bind us)) := by
  induction us using bySnoc generalizing b with
  | nil => rw [bind_nil, T.sub_id]; exact .refl
  | snoc us u ih =>
    rw [List.length_append, List.length_singleton, lams_snoc, spine_snoc, bind_snoc]
    refine ((ih (.lam b)).left u).trans ?_
    rw [T.sub_lam, ← sub_up_inst]
    exact H.root.hs


theorem comb_closed (p m : Nat) : (comb p m).Closed := by
  apply lams_closed
  constructor
  · apply scoped_chain (by simp)
    intro a h
    rcases List.mem_append.mp h with e | e <;> exact vec_scoped e (by omega)
  · exact scoped_spine (by change m+1 < _; omega) (fun _ e => vec_scoped e (by omega))

private theorem normal_vars (h : a ∈ vec k n) : Normal a := by
  obtain ⟨i,rfl,_⟩ := mem_vec h
  exact .var

private theorem reads_vars (h : a ∈ vec k n) : Reads a := by
  obtain ⟨i,rfl,_⟩ := mem_vec h
  exact Reads.var _

private theorem comb_args (p m : Nat) :
    ∃ i us, vec (m+2) p ++ vec 0 (m+1) = .var i :: us := by
  cases p with
  | zero => exact ⟨_,_,rfl⟩
  | succ => exact ⟨_,_,rfl⟩

theorem comb_normal (p m : Nat) : Normal (comb p m) := by
  obtain ⟨i,us,e⟩ := comb_args p m
  unfold comb
  rw [e, chain_cons]
  apply lams_normal
  apply Normal.app _ (neutral_not_lam _ _) (Normal.neut _ _ (fun _ h => normal_vars h))
  apply Normal.neut
  intro a h
  have ha := List.mem_cons_of_mem (.var i) h
  rw [← e] at ha
  rcases List.mem_append.mp ha with f | f <;> exact normal_vars f

theorem comb_reads (p m : Nat) : Reads (comb p m) := by
  obtain ⟨i,us,e⟩ := comb_args p m
  unfold comb
  rw [e, chain_cons, ← spine_snoc]
  apply lams_reads
  apply Reads.neut
  intro a h
  rcases List.mem_append.mp h with h | h
  · have ha := List.mem_cons_of_mem (.var i) h
    rw [← e] at ha
    rcases List.mem_append.mp ha with f | f <;> exact reads_vars f
  · rw [List.mem_singleton.mp h]
    exact Reads.neut _ _ (fun _ g => reads_vars g)

theorem D_closed (m : Nat) : (D m).Closed := comb_closed ..
theorem D_normal (m : Nat) : Normal (D m) := comb_normal ..
theorem I_closed : I.Closed := Nat.zero_lt_succ _
theorem I_normal : Normal I := .lam .var
theorem delta_eq : δ = D 0 := rfl

theorem Move.closed (h : Move p a q) : a.Closed := by
  cases h
  · exact comb_closed ..
  · exact I_closed

theorem Move.normal (h : Move p a q) : Normal a := by
  cases h
  · exact comb_normal ..
  · exact I_normal

theorem Move.reads (h : Move p a q) : Reads a := by
  cases h
  · exact comb_reads _ _
  · exact (Reads.var 0).lam

theorem Move.start (h : Move 0 a q) : a = D q := by
  cases h with
  | give => simp [D]

theorem Move.lower (h : Move p a q) : p ≤ q+1 := by cases h <;> omega

theorem Move.lam (h : Move p a q) : ∃ b, a = .lam b := by
  cases h
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem Path.bound (h : Path p as q) : p ≤ as.length + q := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    have := a.lower
    simp only [List.length_cons]
    omega

theorem Path.mem (h : Path p as q) (e : a ∈ as) : ∃ i j, Move i a j := by
  induction h with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp e with rfl | e
    · exact ⟨_,_,h⟩
    · exact ih e

theorem Path.closed (h : Path p as q) (a : T) (e : a ∈ as) : a.Closed := by
  obtain ⟨_,_,m⟩ := h.mem e
  exact m.closed

theorem Path.normal (h : Path p as q) (a : T) (e : a ∈ as) : Normal a := by
  obtain ⟨_,_,m⟩ := h.mem e
  exact m.normal

theorem Path.reads (h : Path p as q) (a : T) (e : a ∈ as) : Reads a := by
  obtain ⟨_,_,m⟩ := h.mem e
  exact m.reads

theorem Path.append (h : Path p as q) (e : Path q bs r) : Path p (as ++ bs) r := by
  induction h with
  | nil => exact e
  | cons h _ ih => exact .cons h (ih e)

theorem Path.split (h : Path p (as ++ bs) r) : ∃ q, Path p as q ∧ Path q bs r := by
  induction as generalizing p with
  | nil => exact ⟨_, .nil _, h⟩
  | cons _ _ ih =>
    cases h with
    | cons e h =>
      obtain ⟨q,l,r⟩ := ih h
      exact ⟨_, .cons e l, r⟩

theorem Path.tail (h : Path p (a :: as) r) : ∃ q, Move p a q ∧ Path q as r := by
  cases h with
  | cons e f => exact ⟨_,e,f⟩

theorem Path.start (h : Path 0 (a :: as) r) : ∃ m, a = D m ∧ Path m as r := by
  obtain ⟨m,f,g⟩ := h.tail
  exact ⟨_,f.start,g⟩

theorem Path.snoc (h : Path p as q) (e : Move q a r) : Path p (as ++ [a]) r :=
  h.append (.cons e (.nil _))

theorem Word.append (h : Word as) (e : Word bs) : Word (as ++ bs) := Path.append h e

theorem Word.closed (h : Word as) : ∀ a ∈ as, a.Closed := Path.closed h

theorem Word.start (h : Word (a :: as)) : ∃ m, a = D m ∧ Path m as 0 := Path.start h

theorem comb_bind (hu : us.length = p) (hv : vs.length = m+1) (t : T) :
    (chain (vec (m+2) p ++ vec 0 (m+1)) ⬝ spine (.var (m+1)) (vec 0 (m+1))).sub
      (bind (us ++ t :: vs)) = chain (us ++ vs) ⬝ spine t vs := by
  have l₁ : (vec (m+2) p).map (T.sub (bind (us ++ t :: vs))) = us := by
    simpa only [List.length_cons,hu,hv] using vec_bind_high us (t :: vs)
  have l₂ : (vec 0 (m+1)).map (T.sub (bind (us ++ t :: vs))) = vs := by
    simpa only [List.append_assoc, List.singleton_append, hv] using vec_bind_low (us ++ [t]) vs
  have l₃ : bind (us ++ t :: vs) (m+1) = t := by
    simpa only [List.append_assoc, List.singleton_append,hv,Nat.add_zero, bind_snoc, ext_zero]
      using bind_high (us ++ [t]) vs 0
  rw [T.sub_app, chain_sub (by simp), List.map_append, l₁, l₂, spine_sub, T.sub_var, l₃, l₂]

/-- Saturating `comb p m` passes through the first p arguments and appends
the last m + 1 arguments to the suspended recursive call. -/
theorem comb_hs (hu : us.length = p) (hv : vs.length = m+1) (t : T) :
    Hs (spine (comb p m) (us ++ t :: vs))
      (chain (us ++ vs) ⬝ spine t vs) := by
  have h : (us ++ t :: vs).length = p + (m+2) := by simp [hu,hv]
  unfold comb
  rw [← h]
  have e := lams_hs (chain (vec (m+2) p ++ vec 0 (m+1)) ⬝ spine (.var (m+1)) (vec 0 (m+1)))
    (us ++ t :: vs)
  rw [comb_bind hu hv] at e
  exact e

theorem I_h (t : T) : H (I ⬝ t) t := .root

end EHKP
