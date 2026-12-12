import EHKP.Slots

namespace EHKP
open Statman Statman.Hole

variable {s : Insertion} {l u v d : L} {as bs : Stack}
  {a b t y z : T} {ts : List T} {i j k m n p q r : Nat}

theorem frozen_query (hd : d.erase ≋ a) (ds : Supply (args as) ts) (h : Word (a :: ts)) :
    (frame i j (.app r d (.var 0 1)) as).erase ≋ query 1 ts 1 := by
  rw [erase_frame]
  exact ((pw_spine_eqv ds.eqv (hd.left (.var 1))).left x).trans
    (Path.release h (.var 1) x).eqv

/-- Replay a finite part of the open head path. Every event on this
part admits the same final query, so the previous cut bound still holds. -/
private theorem replay (cv : v.erase.Closed) (hs : Hs a b) (e : u.erase = a)
    (sc : a.Scoped 2) (path : Path q ts 0) (lt : ts.length < (s.row k).length)
    (g : b ≋ query 1 ts p)
    (seen : s.History l n k (u.sub (restore v))) :
    ∃ w : L, w.erase = b ∧ s.History l n k (w.sub (restore v)) := by
  induction hs generalizing u with
  | refl => exact ⟨_,e,seen⟩
  | step h steps ih =>
    subst_vars
    obtain ⟨r,u',he,ev⟩ := h.label
    have bound : s.Bounded k (u.sub (restore v)).erase := by
      intro i cut
      rw [erase_restore] at cut
      exact s.row_compare (Nat.le_trans (cut.bound cv sc ⟨_,h⟩ path
        ((h.eqv.trans (Hs.eqv steps)).trans g)) (Nat.le_of_lt lt))
    exact ih ev (h.scoped sc) g (seen.head (he.sub _) bound)

private theorem read_query (pos : Positive l.erase) (hv : ∃ u, H v.erase u)
    (e : u.erase = spine (.var 1) ts ⬝ y)
    {fs : List T} (vals : Pairwise Red ts fs) (cl : ∀ a ∈ fs, a.Closed)
    (seen : s.History l n k (u.sub (restore v))) :
    ∃ m i j, ∃ bs : Stack, Supply (args bs) fs ∧
      s.History l n k (frame i j (v.bump m) bs) := by
  obtain ⟨i,f,last,rfl,ef,_⟩ := L.app_parts e
  obtain ⟨z,as,rfl,ez,rfl⟩ := split_stack ef
  obtain ⟨k',rfl⟩ := L.var_parts ez
  rw [L.sub_app,stack_restore] at seen
  let bs := placed v as
  let final := last.sub (restore v)
  change s.History l n k (.app i (stack (v.bump k') bs) final) at seen
  obtain ⟨j,jv⟩ := hv
  have st : ∃ u, H (v.bump k').erase u := by simpa using (show ∃ u, H v.erase u from ⟨j,jv⟩)
  obtain ⟨⟨j,ej⟩,c⟩ := frame_from_trace pos seen.trace st
  refine ⟨k',i,j,bs,?_,by rw [frame,← ej]; exact seen⟩
  rw [show bs = _ from rfl,placed_args] at c ⊢
  clear seen st ef e
  generalize args as = us at *
  induction vals with
  | nil => exact Supply.nil
  | @cons a b us fs g _ ih =>
    refine Supply.cons ⟨c _ (by simp),?_⟩
      (ih (fun _ h => cl _ (by simp [h])) (fun _ h => c _ (by simp [h])))
    simpa only [(cl b (by simp)).sub] using g.eqv.sub (fill v.erase)

/-- Freeze the recursive argument. The first segment produces the observer,
and the second reaches the frozen variable. Restoring that variable changes
only the root label of the recursive argument. -/
theorem frozen_path (pos : Positive l.erase)
    (cv : v.erase.Closed) (hv : ∃ u, H v.erase u)
    (row : s.row (k+1) = a :: ts)
    (hd : d.erase.Closed ∧ d.erase ≋ a) (ds : Supply (args as) ts)
    (tr : s.History l n (k+1) (frame i j (.app r d v) as)) :
    ∃ m i' j', ∃ bs : Stack, Supply (args bs) ts ∧
      s.History l (n+1) (k+1) (frame i' j' (v.bump m) bs) := by
  have w := s.row_word (k+1)
  rw [row] at w
  obtain ⟨q,_,path⟩ := w.start
  have lt : ts.length < (s.row (k+1)).length := by simp [row]
  let raw := frame i j (.app r d (.var 0 1)) as
  have sc : raw.erase.Scoped 2 := scoped_frame hd.1 ds.closed
  have ht : s.History l n (k+1) (raw.sub (restore v)) := by
    rw [show raw = _ from rfl,restore_frame hd.1 ds.closed]
    exact tr
  have h : Red raw.erase (x ⬝ (spine (.var 1) ts ⬝ x)) :=
    (query_normal path 1 1).pull (frozen_query hd.2 ds w)
  obtain ⟨u,hs,ru⟩ := h.head_x
  obtain ⟨_,e,first⟩ := replay (p := 1) cv hs rfl sc path lt (ru.right x).eqv ht
  obtain ⟨p,f,w,rfl,ef,ew⟩ := L.app_parts e
  obtain ⟨a,rfl⟩ := L.var_parts ef
  have tail : s.History l (n+1) (k+1) (w.sub (restore v)) := by
    rw [L.sub_app,slot_zero] at first
    exact first.emit
  obtain ⟨m,hm,split⟩ := ru.factor
  obtain ⟨_,last,result⟩ := replay (p := 0) cv hm ew (hs.scoped sc).2 path lt split.red.eqv tail
  cases split with
  | app h _ =>
    obtain ⟨z,us,rfl,hz,vals⟩ := head_split h
    cases hz
    exact read_query pos hv last vals path.closed result

end EHKP
