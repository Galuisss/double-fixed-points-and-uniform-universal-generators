import Statman.Stacks
import Statman.Hole
import Statman.HoleSyntax

namespace Statman

namespace Frozen

variable {l u v D : L} {a b c y : T} {as : Stack} {ts : List T}
variable {n i j k p q r : Nat}

/-- The observer is slot 0. Slot 1 stands for the entire next weak program. -/
private def restore (v : L) := L.ext (.var 0 0) (L.ext v (L.var 0))
private def fill (a : T) := ext x (ext a T.var)

private theorem erase_restore (u v : L) :
    (u.sub (restore v)).erase = u.erase.sub (fill v.erase) := by
  rw [L.erase_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

private theorem restore_frame (hd : D.erase.Closed) (ds : Ds (args as)) :
    (frame i j (.app r D (.var 0 1)) as).sub (restore v) =
      frame i j (.app r D v) as := by
  rw [frame, L.sub_app, sub_stack_fixed _ _ ds, L.sub_app, L.sub_fixed hd]
  simp only [frame, restore, L.sub_var, L.ext_zero, L.ext_succ, L.bump_zero]
  simp [L.bump]

private theorem scoped_spine (d : Ds ts) (h : a.Scoped 2) : (spine a ts).Scoped 2 := by
  induction ts generalizing a with
  | nil => exact h
  | cons b ts ih =>
    exact ih (fun t g => d t (List.mem_cons_of_mem b g))
      (a := a ⬝ b) ⟨h, (d b (by simp)).1.scoped _⟩

private theorem scoped_frame (hd : D.erase.Closed) (ds : Ds (args as)) :
    (frame i j (.app r D (.var 0 1)) as).erase.Scoped 2 := by
  rw [erase_frame]
  exact ⟨scoped_spine ds (a := D.erase ⬝ .var 1) ⟨hd.scoped _, by simp [T.Scoped]⟩, by simp [T.Scoped, x]⟩

private theorem release (a : T) (q : Nat) :
    rights (δ ⬝ a) q ⬝ x ≋ x ⬝ (rights a q ⬝ x) := by
  induction q generalizing a with
  | zero => exact (Hs.delta a x).eqv
  | succ q ih =>
    simp only [rights, List.replicate_succ, spine]
    exact (((Hs.delta a δ).eqv.spine _).left x).trans (ih (a ⬝ δ))

private theorem frame_goal (hd : D.erase ≋ δ) (ds : Ds (args as)) :
    (frame i j (.app r D (.var 0 1)) as).erase ≋ x ⬝ (rights (.var 1) as.length ⬝ x) := by
  rw [erase_frame]
  have h := (ds.normalize (δ ⬝ .var 1)).left x
  rw [args_len] at h
  exact (((hd.left (.var 1)).spine _).left x).trans (h.trans (release _ _))

/-- During these two segments every head step has a witness with the
    payload still frozen. The cut bound applies before each contraction. -/
private theorem replay (hv : Weak v.erase) (hs : Hs a b)
    (e : u.erase = a) (sc : a.Scoped 2)
    (g : b ≋ pref x p (rights (.var 1) q ⬝ x))
    (seen : Seen l n (q+1) (u.sub (restore v))) :
    ∃ w : L, w.erase = b ∧ Seen l n (q+1) (w.sub (restore v)) := by
  induction hs generalizing u with
  | refl => exact ⟨_, e, seen⟩
  | step h steps ih =>
    subst_vars
    obtain ⟨r, u', he, ev⟩ := h.label
    have bound : Fits (q+1) (u.sub (restore v)).erase := by
      intro d cut
      rw [erase_restore] at cut
      exact Nat.le.step (hole_bound_exact hv.closed sc ⟨_, h⟩ ((h.eqv.trans (Hs.eqv steps)).trans g) cut)
    exact ih ev (h.scoped sc) g (seen.head (he.sub _) bound)

private theorem head_rights (h : HeadRed a (rights (.var 1) q)) :
    ∃ ts, a = spine (.var 1) ts ∧ ts.length = q ∧ ∀ t ∈ ts, Red t δ := by
  induction q generalizing a with
  | zero =>
    change HeadRed a (.var 1) at h
    cases h
    exact ⟨[], rfl, rfl, by simp⟩
  | succ q ih =>
    rw [rights_succ] at h
    cases h with
    | @app _ _ b _ h g =>
      obtain ⟨ts, rfl, len, vals⟩ := ih h
      refine ⟨ts ++ [b], (spine_snoc ..).symm, by simp [len], ?_⟩
      intro t ht
      rcases List.mem_append.mp ht with y | y
      · exact vals t y
      · simp at y; subst t; exact g

private def placed (v : L) (as : Stack) : Stack :=
  as.map fun z => (z.1, z.2.sub (restore v))

private theorem stack_sub (u v : L) (as : Stack) :
    (stack u as).sub (restore v) = stack (u.sub (restore v)) (placed v as) := by
  induction as generalizing u with
  | nil => rfl
  | cons z as ih => exact ih (.app z.1 u z.2)

private theorem placed_args (v : L) (as : Stack) :
    args (placed v as) = (args as).map (T.sub (fill v.erase)) := by
  simp only [args, placed, List.map_map, Function.comp_def, erase_restore]

private theorem weak_head (h : Weak a) (ts : List T) (b : T) :
    ∃ w, H (spine a ts ⬝ b) w := by
  obtain ⟨w, d⟩ := h.obs.closed_app_head h.closed
  have give : ∀ c, H (a ⬝ c) (plug w c) := by
    intro c
    simpa [plug, h.closed.sub, x] using d.sub (ext c T.var)
  cases ts with
  | nil => exact ⟨_, give _⟩
  | cons z zs => exact ⟨_, .left ((give z).spine zs)⟩

private theorem read_back
    (pos : Positive l.erase) (hv : Weak v.erase)
    (e : u.erase = spine (.var 1) ts ⬝ y)
    (len : ts.length = q) (vals : ∀ t ∈ ts, Red t δ)
    (seen : Seen l n (q + 1) (u.sub (restore v))) :
    ∃ k i j, ∃ bs : Stack, bs.length = q ∧ Ds (args bs) ∧
      Seen l n (bs.length+1) (frame i j (v.bump k) bs) := by
  obtain ⟨i, f, last, rfl, ef, _⟩ := L.app_parts e
  obtain ⟨z, as, rfl, ez, rfl⟩ := split_stack ef
  obtain ⟨k, rfl⟩ := L.var_parts ez
  rw [L.sub_app, stack_sub] at seen
  let bs := placed v as
  let final := last.sub (restore v)
  change Seen l n (q+1) (.app i (stack (v.bump k) bs) final) at seen
  have eq : bs.length = q := by simpa [bs, placed] using len
  have tr := seen.trace.erase
  rw [L.erase, erase_stack, L.erase_bump] at tr
  obtain ⟨w, step⟩ := weak_head hv (args bs) final.erase
  obtain ⟨p, ep, cp⟩ := pos tr step
  obtain ⟨ef, ey⟩ := T.app.inj ep
  obtain ⟨j, ej⟩ := L.var_parts ey
  refine ⟨k, i, j, bs, eq, ?_, ?_⟩
  · intro t ht
    refine ⟨(sub_spine_closed (ef.symm ▸ cp)).2 _ ht, ?_⟩
    rw [show bs = placed v as from rfl, placed_args] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    simpa only [delta_closed.sub] using (vals u hu).eqv.sub (fill v.erase)
  · rw [eq, frame, ← ej]
    exact seen

end Frozen

open Frozen in
/-- Freeze the next weak program. Run to the output and then to the first
    query of the frozen slot. Reinstating it changes only its root rank. -/
theorem frozen_path {l v : L} {n i j r : Nat} {as : Stack} {D : L}
    (pos : Positive l.erase) (hv : Weak v.erase)
    (hd : D.erase.Closed ∧ D.erase ≋ δ) (ds : Ds (args as))
    (tr : Seen l n (as.length+1) (frame i j (.app r D v) as)) :
    ∃ k i' j', ∃ bs : Stack, bs.length = as.length ∧ Ds (args bs) ∧
      Seen l (n+1) (bs.length+1) (frame i' j' (v.bump k) bs) := by
  let raw := frame i j (.app r D (.var 0 1)) as
  have sc : raw.erase.Scoped 2 := scoped_frame hd.1 ds
  have ht : Seen l n (as.length+1) (raw.sub (restore v)) := by
    rw [show raw = _ from rfl, restore_frame hd.1 ds]
    exact tr
  have h : Red raw.erase (x ⬝ (rights (.var 1) as.length ⬝ x)) :=
    (Hole.goal_normal 1 as.length 1).pull (frame_goal hd.2 ds)
  obtain ⟨u, hs, ru⟩ := h.head_x
  obtain ⟨_, e, first⟩ := replay (p := 1) hv hs rfl sc (ru.right x).eqv ht
  obtain ⟨p, f, w, rfl, ef, ew⟩ := L.app_parts e
  obtain ⟨a, rfl⟩ := L.var_parts ef
  have tail : Seen l (n+1) (as.length+1) (w.sub (restore v)) := by
    have obs : (L.var a 0).sub (restore v) = .var a 0 := by
      simp [restore, L.bump]
    rw [L.sub_app, obs] at first
    exact first.emit
  obtain ⟨m, hm, split⟩ := ru.factor
  obtain ⟨_, last, path⟩ := replay (p := 0) hv hm ew (hs.scoped sc).2 split.red.eqv tail
  cases split with
  | app h _ =>
    obtain ⟨_, rfl, len, vals⟩ := head_rights h
    exact read_back pos hv last len vals path

end Statman
