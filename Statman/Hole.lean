import Statman.HoleRead

namespace Statman

namespace Hole
variable {k q p : Nat} {s A C u : T} {us : List T}

theorem preimage_end (ca : A.Closed) (ss : s.Scoped 2) (e : s.sub (fill A) = x) :
    s = x := by
  cases s with
  | lam | app => cases e
  | var i =>
    change i < 2 at ss
    rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl
    · rfl
    · change A = x at e
      subst A
      exact (Nat.lt_irrefl 0 ca).elim

/-- A generic head step means that no occurrence of the hole crosses a spine boundary. -/
theorem recover_spine (ca : A.Closed) (hs : s.Scoped 2) (hh : ∃ u, H s u)
    (h : s.sub (fill A) = spine C us ⬝ x) (ne : us ≠ []) :
    ∃ c l, s = spine c l ⬝ x ∧ c.sub (fill A) = C ∧ l.map (T.sub (fill A)) = us := by
  obtain ⟨_,h'⟩ := hh
  cases h' with
  | root =>
    cases us using bySnoc with
    | nil => exact (ne rfl).elim
    | snoc =>
      rw [spine_snoc] at h
      cases (T.app.inj h).1
  | left g =>
    obtain ⟨r,t⟩ := T.app.inj h
    obtain ⟨c,l,b,w,z⟩ := spine_retract r ⟨_,g⟩
    exact ⟨c,l,congr (congrArg T.app b) (preimage_end ca hs.2 t),w,z⟩

theorem truncate_external (w : Weak C) (d : Ds (us.map (T.sub (fill A))))
    (e : Red (spine C us ⬝ x) (goal (.var 1) q p)) : False := by
  have e' : Red (spine C (us ++ [x])) (goal (.var 1) q p) := by
    rw [spine_snoc]; exact e
  obtain ⟨n,r⟩ := finite_cut w (goal_normal 1 q p) (goal_reads 1 q p) e'
  rw [spine_snoc] at r
  have r' := r.sub (fill A)
  have e'' := e.sub (fill A)
  rw [T.sub_app,spine_sub,(cut_closed n).sub] at r'
  rw [T.sub_app,spine_sub,w.closed.sub] at e''
  have o := (w.rights _).obs.eqv ((d.normalize C).symm.left x)
  exact cut_incompatible d (o.red e'') r'

end Hole

open Hole in
/-- If the open term still has a head redex, filling slot 1 with a closed term
    cannot expose a cut longer than the right stack at its unique surviving query. -/
theorem hole_bound_exact {s A : T} {k q p : Nat} (hc : A.Closed) (hsc : s.Scoped 2)
    (hh : ∃ u, H s u) (ho : s ≋ pref x p (rights (.var 1) q ⬝ x))
    (hk : Cut (s.sub (ext x (ext A T.var))) k) : k ≤ q := by
  obtain ⟨C,l,w,d,rfl,h⟩ := hk
  by_cases ne : l = []
  · simp [ne]
  obtain ⟨c,us,rfl,rfl,rfl⟩ := recover_spine hc hsc hh h ne
  have g := (goal_normal 1 q p).pull ho
  rcases split_goal A hsc.1 g with r | r
  · exact kernel_arity hc (spine_scoped hsc.1).1 w (((d.normalize _).symm.left x).trans r.eqv)
  · exact (truncate_external w d r).elim

end Statman
