import EHKP.Freeze

namespace EHKP
open Statman

/-- A generic observer specialized to an actual argument with normal letter a. -/
def Live (a t : T) : Prop :=
  ∃ g d, Obs g ∧ g.Scoped 1 ∧ d.Closed ∧ d ≋ a ∧ t = plug g d

variable {a b c t d : T} {m u v : L} {as bs : Stack} {ts us : List T}
  {i j n k N p q r : Nat}

theorem Live.start (w : Weak t) (e : d.Closed ∧ d ≋ a) : Live a (t ⬝ d) :=
  ⟨_,d,w.obs,⟨w.closed.scoped _,by simp [x,T.Scoped]⟩,e.1,e.2,
    by rw [plug_app,w.closed.plug,plug_x]⟩

theorem Live.tree (h : Live a t) (f : Move 0 a p) : Tree p t := by
  obtain ⟨g,d,o,s,c,e,rfl⟩ := h
  rw [f.start] at e
  exact tree_plug o s c e

theorem Live.step (h : Live a t) : ∃ u, H t u := by
  obtain ⟨g,d,o,s,c,_,rfl⟩ := h
  exact plug_step o s c

theorem Live.view (h : Live a m.erase) :
    (∃ r b, LH r m b ∧ Live a b.erase) ∨
    (∃ r d b, m = .app r d b ∧ d.erase.Closed ∧ d.erase ≋ a ∧ Live a b.erase) := by
  obtain ⟨g,d,h,s,c,e,f⟩ := h
  rcases h.source with ⟨g',step⟩|⟨g',rfl⟩
  · have st : H m.erase (plug g' d) := f.symm ▸ (show H (plug g d) _ from step.sub _)
    obtain ⟨r,b,hb,eb⟩ := st.label
    exact .inl ⟨_,_,hb,_,_,h.step step,step.scoped s,c,e,eb⟩
  · obtain ⟨r,D,b,rfl,hD,hb⟩ := L.app_parts (p := d) (q := plug g' d) f
    exact .inr ⟨_,_,_,rfl,hD.symm ▸ c,hD.symm ▸ e,g',d,h.out,s.2,c,e,hb⟩

theorem split_left (h : spine m.erase (args as) = spine c us)
    (hk : as.length < us.length) :
    ∃ u bs, m = stack u bs ∧ bs ≠ [] ∧ u.erase = c ∧ args (bs ++ as) = us := by
  let n := us.length - as.length
  have aux : spine m.erase (args as) = spine (spine c (us.take n)) (us.drop n) := by
    rw [← spine_append,List.take_append_drop]
    exact h
  have len : (args as).length = (us.drop n).length := by
    simp only [args_len,List.length_drop,n]
    omega
  obtain ⟨left,right⟩ := spine_injective _ _ aux len
  obtain ⟨u,bs,hs,eu,eb⟩ := split_stack left
  refine ⟨u,bs,hs,?_,eu,?_⟩
  · intro hb
    subst bs
    have el := congrArg List.length eb
    simp only [args_nil,List.length_nil,List.length_take,n] at el
    omega
  · rw [args_append,eb,right,List.take_append_drop]

namespace Insertion

variable {s : Insertion} {l : L}

def Focus (s : Insertion) (l m : L) : Prop :=
  ∃ k a ts n i j as, s.row (k+1) = a :: ts ∧ Live a m.erase ∧
    Supply (args as) ts ∧ s.History l n (k+1) (frame i j m as)

def Below (s : Insertion) (l m : L) : Prop := ∃ u as, m = stack u as ∧ s.Focus l u

theorem Focus.below (h : s.Focus l m) : s.Below l m := ⟨m,[],rfl,h⟩

theorem below_left (f : s.Focus l u) (h : as ≠ []) :
    ∃ v, Drop N (stack u as) v ∧ s.Below l v := by
  induction as using bySnoc with
  | nil => contradiction
  | snoc bs b =>
    obtain ⟨p,w⟩ := b
    rw [stack_snoc]
    exact ⟨_, Drop.left (k := 0),u,bs,L.bump_zero _,f⟩

/-- At each generic step the first copy of D has a weak image, giving a cut
one copy shorter than the current row. -/
theorem focus_cut (e : s.row (k+1) = a :: ts) (h : Live a m.erase)
    (d : Supply (args as) ts) : s.HasCut (frame i j m as).erase k := by
  rw [s.row_succ] at e
  obtain ⟨b,bs,hs⟩ := List.exists_cons_of_ne_nil s.nonempty
  rw [hs,List.cons_append] at e
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  have wd := s.word
  rw [hs] at wd
  obtain ⟨q,mv,path⟩ := Path.tail wd
  obtain ⟨us,vs,eq,sd,sv⟩ := d.split
  exact ⟨_,_,(sd.tree path (h.tree mv)).weak,sv,by rw [erase_frame,eq,spine_append]⟩

/-- A deeper cut starts at a strict left subterm of the present focus. -/
theorem change_focus (row : s.row (k+1) = a :: ts) (d : Supply (args as) ts)
    (tr : s.History l n (k+1) (frame i j m as))
    (cut : s.HasCut (frame i j m as).erase p) (gt : k+1 < p) :
    ∃ v, Drop N m v ∧ s.Below l v := by
  obtain ⟨c,es,wc,de,he⟩ := cut
  rw [erase_frame] at he
  cases p with
  | zero => contradiction
  | succ p =>
    obtain ⟨b,bs,e⟩ := List.exists_cons_of_ne_nil (s.row_ne (p+1))
    rw [e] at de
    obtain ⟨z,zs,rfl,cz,dz⟩ := de.inv
    have lt := s.row_increasing gt
    rw [row,e,List.length_cons,List.length_cons,← d.length,args_len,← dz.length] at lt
    obtain ⟨u,us,rfl,ne,eu,es⟩ := split_left (c := c ⬝ z) (us := zs)
      (T.app.inj he).1 (by omega)
    have hu : s.Focus l u := by
      refine ⟨p,b,bs,n,i,j,us ++ as,e,eu.symm ▸ Live.start wc cz,es.symm ▸ dz,?_⟩
      unfold frame
      rw [stack_append]
      exact tr.mono (Nat.le_of_lt gt)
    exact below_left hu ne

theorem focus_head (row : s.row (k+1) = a :: ts) (h : Live a m.erase)
    (d : Supply (args as) ts) (tr : s.History l n (k+1) (frame i j m as))
    (he : ¬ s.Peak l N) (step : LH r m u) (f : Live a u.erase) :
    ∃ v, Drop N m v ∧ s.Below l v := by
  by_cases fit : s.Bounded (k+1) (frame i j m as).erase
  · have g : LH r (frame i j m as) (frame i j u as) := (step.stack as).left
    have low : r < N := Nat.lt_of_not_ge (fun hr =>
      he ⟨_,_,_,_,_,tr,g,hr,focus_cut row h d,fit⟩)
    have live : s.Focus l u := ⟨_,_,_,_,_,_,_,row,f,d,tr.head g fit⟩
    exact ⟨_,Drop.head step low,live.below⟩
  · apply Classical.byContradiction
    intro bad
    apply fit
    intro p hc
    exact Nat.le_of_not_gt (fun gt => bad (change_focus row d tr hc gt))

theorem focus_progress (pos : Positive l.erase) (he : ¬ s.Peak l N) (h : s.Focus l m) :
    ∃ v, Drop N m v ∧ s.Below l v := by
  obtain ⟨k,a,ts,n,i,j,as,row,h,d,tr⟩ := h
  rcases h.view with ⟨r,u,e,f⟩|⟨r,D,v,rfl,c,g,f⟩
  · exact focus_head row h d tr he e f
  · have wr := s.row_word (k+1)
    rw [row] at wr
    obtain ⟨q,mv,_⟩ := Path.tail wr
    obtain ⟨m,i',j',bs,ds',tr'⟩ :=
      frozen_path pos (f.tree mv).1 f.step row ⟨c,g⟩ d tr
    have live : s.Focus l (v.bump m) := ⟨_,_,_,_,_,_,_,row,by simpa using f,ds',tr'⟩
    exact ⟨_,.right,live.below⟩

theorem below_progress (pos : Positive l.erase) (he : ¬ s.Peak l N) (h : s.Below l m) :
    ∃ v, Drop N m v ∧ s.Below l v := by
  obtain ⟨u,as,rfl,f⟩ := h
  cases as with
  | nil => exact focus_progress pos he f
  | cons => exact below_left f (by simp)

theorem initial_focus (s : Insertion) (h : l.erase = s.test t 1) (w : Weak t) :
    s.Below l l := by
  obtain ⟨a,ts,row⟩ := List.exists_cons_of_ne_nil (s.row_ne 1)
  rw [test,row] at h
  obtain ⟨i,f,b,rfl,ef,eb⟩ := L.app_parts h
  obtain ⟨j,rfl⟩ := L.var_parts eb
  obtain ⟨m,as,rfl,em,es⟩ := split_stack (p := t ⬝ a) (ts := ts) ef
  have wr := s.row_word 1
  rw [row] at wr
  have z : Live a m.erase := em.symm ▸ Live.start w ⟨wr.closed _ (by simp),.refl _⟩
  refine ⟨m,as ++ [(i,.var j 0)],(stack_snoc ..).symm,
    0,a,ts,0,i,j,as,row,z,?_,.init,.init⟩
  rw [es]
  exact Supply.literal (fun _ e => wr.closed _ (by simp [e]))

theorem near_peak (s : Insertion) (h : l.erase = s.test t 1) (w : Weak t) (N : Nat) :
    s.Peak l N := by
  have pos : Positive l.erase := h.symm ▸ s.positive w 1
  apply Classical.byContradiction
  intro he
  have stop : ∀ m, ¬ s.Below l m := by
    refine safe_induction (N := N) (P := fun m => ¬ s.Below l m) ?_
    intro m ih f
    obtain ⟨u,e,b⟩ := below_progress pos he f
    exact ih u e b
  exact stop l (s.initial_focus h w)

end Insertion
end EHKP
