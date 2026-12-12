import Statman.HoleSyntax

namespace Statman.Hole

variable {m n i j : Nat} {u v t p q a b : T} {us vs : List T}

theorem par_lift {f : Nat → Nat} (h : Par (t.ren f) u) :
    ∃ v, Par t v ∧ u = v.ren f := by
  induction t generalizing u f with
  | var => cases h; exact ⟨_, .var, rfl⟩
  | lam _ ih =>
    cases h with
    | lam h =>
      obtain ⟨b,e,rfl⟩ := ih h
      exact ⟨_, .lam e, rfl⟩
  | app p q ip iq =>
    rw [T.ren_app] at h
    generalize e : p.ren f = y at h
    cases h with
    | app l r =>
      rw [← e] at l
      obtain ⟨p',hp,rfl⟩ := ip l
      obtain ⟨q',hq,rfl⟩ := iq r
      exact ⟨_, .app hp hq, rfl⟩
    | beta l r =>
      cases p with
      | var | app => cases e
      | lam p =>
        rw [T.ren_lam] at e
        cases e
        obtain ⟨v,hv,g⟩ := ip (Par.lam l)
        obtain ⟨q',hq,rfl⟩ := iq r
        cases hv with
        | lam hp =>
          rw [T.ren_lam] at g
          cases g
          exact ⟨_, .beta hp hq, (T.ren_inst ..).symm⟩

theorem red_lift {f : Nat → Nat} (h : Red (t.ren f) u) :
    ∃ v, Red t v ∧ u = v.ren f := by
  generalize e : t.ren f = y at h
  induction h generalizing t with
  | refl => exact ⟨_,.refl,e.symm⟩
  | step s _ ih =>
    rw [← e] at s
    obtain ⟨b,w,k⟩ := par_lift s
    obtain ⟨v,g,q⟩ := ih k.symm
    exact ⟨v,.step w g,q⟩

def split : Nat → Nat | 1 => 2 | i => i
def merge : Nat → Nat | 2 => 1 | i => i

def fill (A : T) : Nat → T := ext x (ext A T.var)

def fillC (A : T) : Nat → T := ext x (ext (.var 1) (ext A T.var))
def fillE (A : T) : Nat → T := ext x (ext A (ext (.var 1) T.var))

theorem ren_closed_inv {f : Nat → Nat} (e : t.ren f = u) (c : u.Scoped n)
    (h : ∀ i, f i < n → f i = i) : t = u := by
  induction t generalizing n u f with
  | var i =>
    subst u
    exact congrArg T.var (h i c).symm
  | lam b ih =>
    subst u
    exact congrArg T.lam (ih (n := n+1) (f := upRen f) rfl c (by
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact congrArg Nat.succ (h i (Nat.lt_of_succ_lt_succ hi))))
  | app p q ip iq =>
    subst u
    rw [T.ren_app]
    exact congr (congrArg T.app (ip rfl c.1 h)) (iq rfl c.2 h)

theorem preimage_delta (e : t.ren merge = δ) : t = δ := by
  apply ren_closed_inv (n:=0) e delta_closed
  intro i hi; exact (Nat.not_lt_zero _ hi).elim

theorem preimage_x (e : t.ren merge = x) : t = x := by
  cases t with
  | var i =>
    have h : merge i = 0 := T.var.inj e
    cases i with
    | zero => rfl
    | succ i => simp [merge] at h; split at h <;> omega
  | app | lam => cases e

theorem preimage_last (e : t.ren merge = .var 1) :
    t = .var 1 ∨ t = .var 2 := by
  cases t with
  | var i =>
    have h : merge i = 1 := T.var.inj e
    by_cases hi : i = 2
    · exact .inr (by rw [hi])
    · have he : merge i = i := by unfold merge; split <;> simp_all
      exact .inl (by rw [← he, h])
  | app | lam => cases e

theorem preimage_rights (e : t.ren merge = rights (.var 1) n) :
    t = rights (.var 1) n ∨ t = rights (.var 2) n := by
  induction n generalizing t with
  | zero => exact preimage_last e
  | succ n ih =>
    simp only [rights,List.replicate_succ',spine_append,spine] at e ⊢
    cases t with
    | app t u =>
      have ⟨a,b⟩ := T.app.inj e
      rw [preimage_delta b]
      rcases ih a with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | var | lam => cases e

theorem preimage_goal (e : t.ren merge = goal (.var 1) n m) :
    t = goal (.var 1) n m ∨ t = goal (.var 2) n m := by
  induction m generalizing t with
  | zero =>
    cases t with
    | app t u =>
      have ⟨a,b⟩ := T.app.inj e
      rw [preimage_x b]
      rcases preimage_rights a with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | lam | var => cases e
  | succ m ih =>
    cases t with
    | app t u =>
      have ⟨a,b⟩ := T.app.inj e
      rw [preimage_x a]
      rcases ih b with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | lam | var => cases e

theorem goal_sub (z : T) (q p : Nat) (σ : Nat → T) (e : σ 0 = x) :
    (goal z q p).sub σ = goal (z.sub σ) q p := by
  simp [goal, pref_sub, rights, spine_sub, delta_closed.sub, show x.sub σ = x from e]

theorem spine_scoped (h : (spine p us).Scoped n) :
    p.Scoped n ∧ ∀ u ∈ us, u.Scoped n := by
  induction us generalizing p with
  | nil => exact ⟨h, by simp⟩
  | cons a as ih =>
    obtain ⟨e,f⟩ := ih (p := p ⬝ a) h
    refine ⟨e.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|k
    · exact e.2
    · exact f y k

theorem ren2 {f : Nat → Nat} (h : t.Scoped 2) (f0 : f 0 = 0) (f1 : f 1 = 1) :
    t.ren f = t := by
  refine (h.ren_congr (g := id) ?_).trans t.ren_id
  intro i hi
  rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl <;> assumption

theorem sub2 {σ τ : Nat → T} (h : t.Scoped 2) (f0 : σ 0 = τ 0) (f1 : σ 1 = τ 1) :
    t.sub σ = t.sub τ := by
  apply h.sub_congr
  intro i hi
  rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl <;> assumption

def color (c : T) (l : List T) := spine c (l.map (T.ren split)) ⬝ x

theorem erase_color (h : (spine p us).Scoped 2) :
    (color p us).ren merge = spine p us ⬝ x := by
  obtain ⟨cp,cl⟩ := spine_scoped h
  have hh : (us.map (T.ren split)).map (T.ren merge) = us := by
    rw [List.map_map]
    exact List.map_congr_left (l := us) (g := id) (by
      intro a ha
      change (a.ren split).ren merge = a
      rw [T.ren_ren]
      exact ren2 (cl a ha) rfl rfl) |>.trans (List.map_id us)
  unfold color
  rw [T.ren_app,spine_ren,ren2 cp (f:=merge) rfl rfl,hh]; rfl

theorem fillC_color (A : T) (h : (spine p us).Scoped 2) :
    (color p us).sub (fillC A) = spine p (us.map (T.sub (fill A))) ⬝ x := by
  obtain ⟨cp,cl⟩ := spine_scoped h
  have hh : (us.map (T.ren split)).map (T.sub (fillC A)) = us.map (T.sub (fill A)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    change (a.ren split).sub (fillC A) = _
    rw [T.sub_ren]; exact sub2 (cl _ ha) rfl rfl
  unfold color
  rw [T.sub_app,spine_sub,sub2 (σ:=fillC A) (τ:=T.var) cp rfl rfl,T.sub_id,hh]
  rfl

theorem fillE_color (A : T) (h : (spine p us).Scoped 2) :
    (color p us).sub (fillE A) = spine (p.sub (fill A)) us ⬝ x := by
  obtain ⟨cp,cl⟩ := spine_scoped h
  have hh : (us.map (T.ren split)).map (T.sub (fillE A)) = us := by
    rw [List.map_map]
    exact List.map_congr_left (l := us) (g := id) (by
      intro a ha
      change (a.ren split).sub (fillE A) = a
      rw [T.sub_ren]
      exact (sub2 (σ:=fun i => fillE A (split i)) (τ:=T.var) (cl _ ha) rfl rfl).trans a.sub_id) |>.trans (List.map_id us)
  unfold color
  rw [T.sub_app,spine_sub,sub2 (σ:=fillE A) (τ:=fill A) cp rfl rfl,hh]
  rfl

/-- A reduction to a single surviving name uses a hole in one side of the spine. -/
theorem split_goal (A : T) (h : (spine p us).Scoped 2)
    (e : Red (spine p us ⬝ x) (goal (.var 1) n m)) :
    Red (spine p (us.map (T.sub (fill A))) ⬝ x) (goal (.var 1) n m) ∨
    Red (spine (p.sub (fill A)) us ⬝ x) (goal (.var 1) n m) := by
  rw [← erase_color h] at e
  obtain ⟨w,g,r⟩ := red_lift e
  rcases preimage_goal r.symm with rfl|rfl
  · have r := g.sub (fillC A)
    rw [fillC_color A h,goal_sub _ _ _ (fillC A) rfl] at r
    exact .inl r
  · have r := g.sub (fillE A)
    rw [fillE_color A h,goal_sub _ _ _ (fillE A) rfl] at r
    exact .inr r

end Statman.Hole
