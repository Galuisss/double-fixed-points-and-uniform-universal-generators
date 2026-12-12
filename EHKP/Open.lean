import EHKP.Lists

/-!
# Open observations

The final query of slot 1 puts a bound on the length of any word
that was visible before the frozen call was released.
-/

namespace EHKP
open Statman Statman.Hole

variable {as bs cs ds us vs ws xs ys : List T} {a b t u v C A g s : T} {i j k m n p q r : Nat}

def query (i : Nat) (us : List T) (p : Nat) := pref x p (spine (.var i) us ⬝ x)

theorem query_normal (w : Path q us 0) (i p : Nat) : Normal (query i us p) := by
  induction p with
  | zero =>
    exact .app (.neut _ _ w.normal) (neutral_not_lam _ _) .var
  | succ p ih => exact .app .var (by intro; simp [x]) ih

theorem query_reads (w : Path q us 0) (i p : Nat) : Reads (query i us p) := by
  induction p with
  | zero =>
    unfold query
    rw [pref,← spine_snoc]
    apply Reads.neut
    intro a h
    rcases List.mem_append.mp h with e | e
    · exact w.reads _ e
    · rw [List.mem_singleton.mp e]; exact Reads.var _
  | succ p ih =>
    exact Reads.neut 0 [query i us p] (by simpa using ih)

private theorem spine_preimage (c : ∀ t ∈ us, t.Closed)
    (e : t.ren merge = spine (.var 1) us) :
    t = spine (.var 1) us ∨ t = spine (.var 2) us := by
  induction us using bySnoc generalizing t with
  | nil => exact preimage_last e
  | snoc us u ih =>
    rw [spine_snoc] at e
    rw [spine_snoc,spine_snoc]
    cases t with
    | var | lam => cases e
    | app f g =>
      obtain ⟨ef,eg⟩ := T.app.inj e
      rw [ren_closed_inv (n := 0) eg (c u (by simp)) (by intros; omega)]
      rcases ih (fun a h => c a (by simp [h])) ef with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl

private theorem query_preimage (c : ∀ t ∈ us, t.Closed) (e : t.ren merge = query 1 us p) :
    t = query 1 us p ∨ t = query 2 us p := by
  induction p generalizing t with
  | zero =>
    cases t with
    | var | lam => cases e
    | app f g =>
      obtain ⟨ef,eg⟩ := T.app.inj e
      rw [preimage_x eg]
      rcases spine_preimage c ef with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
  | succ p ih =>
    cases t with
    | var | lam => cases e
    | app f g =>
      obtain ⟨ef,eg⟩ := T.app.inj e
      rw [preimage_x ef]
      rcases ih eg with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl

theorem query_sub (c : ∀ t ∈ us, t.Closed) (p : Nat) (σ : Nat → T)
    (h : σ 0 = x) (e : σ i = .var j) : (query i us p).sub σ = query j us p := by
  unfold query
  rw [pref_sub,T.sub_app,closed_spine_sub _ c,T.sub_var,e, show x.sub σ = x from h]

/-- Give disjoint names to holes in the kernel and in the actual arguments.
Only one of the names can reach the final query. -/
theorem split_query (A : T) (c : ∀ t ∈ vs, t.Closed) (sc : (spine t us).Scoped 2)
    (e : Red (spine t us ⬝ x) (query 1 vs p)) :
    Red (spine t (us.map (T.sub (fill A))) ⬝ x) (query 1 vs p) ∨
    Red (spine (t.sub (fill A)) us ⬝ x) (query 1 vs p) := by
  rw [← erase_color sc] at e
  obtain ⟨w,g,r⟩ := red_lift e
  rcases query_preimage c r.symm with rfl|rfl
  · have z := g.sub (fillC A)
    rw [fillC_color A sc, query_sub (i := 1) (j := 1) c _ (fillC A) rfl rfl] at z
    exact .inl z
  · have z := g.sub (fillE A)
    rw [fillE_color A sc, query_sub (i := 2) (j := 1) c _ (fillE A) rfl rfl] at z
    exact .inr z

def probe (a : T) : Nat → T
  | 2 => a
  | i => .var i

private theorem probe_kernel (h : C.Scoped 2) (a : T) : C.sub (probe a) = C :=
  (sub2 (σ := probe a) (τ := T.var) h rfl rfl).trans C.sub_id

private theorem query_not_emit (e : x ⬝ t ≋ query 1 vs 0) : False := by
  have h := neutral_arity (i := 0) (j := 1) (us := [t]) (vs := vs ++ [x]) (by
    rw [spine_snoc]; exact e)
  exact Nat.zero_ne_one h.1

private theorem final_arity (e : spine (spine (.var 1) us) as ⬝ x ≋ query 1 vs p)
    (l : us ≠ []) : as.length + 1 ≤ vs.length := by
  rw [← spine_append,← spine_snoc] at e
  cases p with
  | zero =>
    unfold query at e
    rw [pref,← spine_snoc] at e
    have h := (neutral_arity e).2
    cases us with
    | nil => contradiction
    | cons => simp at h; omega
  | succ p =>
    have h := neutral_arity (j := 0) (i := 1) (vs := [query 1 vs p]) e
    exact (Nat.one_ne_zero h.1).elim

private theorem visible_arity (w : Word (a :: as)) (ca : A.Closed) (o : Obs (g.sub (see A)))
    (e : spine (g.sub (probe a)) as ⬝ x ≋ query 1 vs p) : as.length+1 ≤ vs.length := by
  have step : ∀ {g p}, Obs (T.sub (see A) g) →
      spine (g.sub (probe a)) as ⬝ x ≋ query 1 vs p →
      (∃ g' : T, Obs (g'.sub (see A)) ∧
        x ⬝ (spine (g'.sub (probe a)) as ⬝ x) ≋ query 1 vs p) ∨ as.length+1 ≤ vs.length := by
    intro g p o e
    rcases visible ca o with ⟨g',h,o'⟩ | ⟨l,h,hl⟩
    · have b := ((h.sub (probe a)).red.spine as).left x
      have f := Path.release w (g'.sub (probe a)) x
      exact .inl ⟨g',o', (Red.eqv (b.trans f.red)).symm.trans e⟩
    · have b := ((h.sub (probe a)).red.spine as).left x
      rw [spine_sub] at b
      exact .inr (final_arity (us := l.map (T.sub (probe a))) (b.eqv.symm.trans e) (by simpa))
  induction p generalizing g with
  | zero =>
    rcases step o e with ⟨_,_,f⟩|k
    · exact (query_not_emit f).elim
    · exact k
  | succ p ih =>
    rcases step o e with ⟨g',o',f⟩|k
    · exact ih o' (BEqv.x_inv f)
    · exact k

theorem kernel_bound (l : Word as) (ca : A.Closed) (sc : C.Scoped 2)
    (w : Weak (C.sub (fill A))) (e : spine C as ⬝ x ≋ query 1 vs p) :
    as.length ≤ vs.length := by
  cases as with
  | nil => exact Nat.zero_le _
  | cons a as =>
    apply visible_arity (g := C ⬝ .var 2) (p := p) l ca
    · rw [T.sub_app,see_kernel sc ca w.closed]; exact w.obs
    · rw [T.sub_app,probe_kernel sc]; exact e

theorem no_cut_obs (l : Word as) (n : Nat) : ¬ Obs (spine (cut n) as ⬝ x) := by
  induction n with
  | zero =>
    intro o
    cases as with
    | nil => exact no_obs_loop omega_head (o.red (cut_empty x))
    | cons a as =>
      exact no_obs_loop (H.left (omega_head.spine as))
        (o.red (((cut_empty a).spine as).left x))
  | succ n ih =>
    intro o
    apply ih
    cases as with
    | nil => exact (o.red (cut_step n x)).out
    | cons a as =>
      exact (o.red ((((cut_step n a).spine as).left x).trans
        (Path.release l (cut n ⬝ a) x).red)).out

theorem external_hole (w : Weak C) (l : Word as) (path : Path q vs 0)
    (d : Supply (us.map (T.sub (fill A))) as)
    (e : Red (spine C us ⬝ x) (query 1 vs p)) : False := by
  have e' : Red (spine C (us ++ [x])) (query 1 vs p) := by
    rw [spine_snoc]; exact e
  obtain ⟨n,r⟩ := finite_cut w (query_normal path _ _) (query_reads path _ _) e'
  rw [spine_snoc] at r
  have r' := r.sub (fill A)
  have e'' := e.sub (fill A)
  rw [T.sub_app,spine_sub,(cut_closed n).sub] at r'
  rw [T.sub_app,spine_sub,w.closed.sub] at e''
  have o := (d.weak l w).obs.red e''
  exact no_cut_obs l n ((o.expand r').eqv ((d.normalize _).left _))

theorem open_bound (ca : A.Closed) (sc : s.Scoped 2) (hh : ∃ u, H s u)
    (path : Path q vs 0) (ho : s ≋ query 1 vs p)
    (w : Weak C) (d : Supply us as) (l : Word as)
    (e : s.sub (fill A) = spine C us ⬝ x) : as.length ≤ vs.length := by
  by_cases ne : us = []
  · rw [← d.length, ne]; exact Nat.zero_le _
  obtain ⟨c,ys,rfl,rfl,rfl⟩ := recover_spine ca sc hh e ne
  have g := (query_normal path _ _).pull ho
  rcases split_query A path.closed sc.1 g with r|r
  · exact kernel_bound l ca (spine_scoped sc.1).1 w (((d.normalize _).symm.left x).trans r.eqv)
  · exact (external_hole w l path d r).elim

end EHKP
