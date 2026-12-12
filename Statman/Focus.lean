import Statman.Stacks

namespace Statman

variable {l m u v : L} {as : Stack} {g d p : T} {i j n k N : Nat}

/-- A term of tree g^ω instantiated at an argument convertible to δ. -/
def Stream (t : T) : Prop :=
  ∃ g d, Obs g ∧ g.Scoped 1 ∧ d.Closed ∧ d ≋ δ ∧ t = plug g d

theorem Stream.start (w : Weak p) (c : d.Closed) (h : d ≋ δ) :
    Stream (p ⬝ d) :=
  ⟨_, d, w.obs, ⟨w.closed.scoped _, Nat.zero_lt_succ _⟩, c, h,
    by rw [plug_app, w.closed.plug, plug_x]⟩

theorem Stream.weak (h : Stream p) : Weak p := by
  obtain ⟨g,d,o,s,c,h,rfl⟩ := h
  exact o.plug_weak s c h

/-- Stop at the generic variable even when its specialization is itself reducible. -/
theorem Stream.view (h : Stream m.erase) :
    (∃ r b, LH r m b ∧ Stream b.erase) ∨
    (∃ r D a, m = .app r D a ∧ D.erase.Closed ∧ D.erase ≋ δ ∧ Stream a.erase) := by
  obtain ⟨g,d,h,s,c,e,f⟩ := h
  rcases h.source with ⟨g', step⟩ | ⟨g', rfl⟩
  · have st : H m.erase (plug g' d) := f.symm ▸ (show H (plug g d) _ from step.sub _)
    obtain ⟨r,b,hb,eb⟩ := st.label
    exact .inl ⟨_,_,hb,_,_,h.step step,step.scoped s,c,e,eb⟩
  · obtain ⟨r,D,a,rfl,hD,ha⟩ := L.app_parts (p := d) (q := plug g' d) f
    exact .inr ⟨_,_,_,rfl,hD.symm ▸ c,hD.symm ▸ e,g',d,h.out,s.2,c,e,ha⟩

def Focus (l m : L) : Prop :=
  Stream m.erase ∧ ∃ n i j as, Ds (args as) ∧
    Seen l n (as.length+1) (frame i j m as)

def Below (l m : L) : Prop := ∃ u as, m = stack u as ∧ Focus l u

theorem Focus.below (h : Focus l m) : Below l m := ⟨m, [], rfl, h⟩

theorem below_left (f : Focus l u) (h : as ≠ []) :
    ∃ v, Drop N (stack u as) v ∧ Below l v := by
  induction as using bySnoc with
  | nil => contradiction
  | snoc bs b =>
    obtain ⟨p,w⟩ := b
    rw [stack_snoc]
    exact ⟨_, Drop.left (k := 0), u, bs, L.bump_zero _, f⟩

/-- A longer cut starts strictly inside the current focus. -/
theorem split_deeper (hc : Cut (frame i j m as).erase k) (hk : as.length+1 < k) :
    ∃ u bs, m = stack u bs ∧ bs ≠ [] ∧ Stream u.erase ∧ Ds (args (bs ++ as)) := by
  obtain ⟨c, es, wc, ds, rfl, he⟩ := hc
  rw [erase_frame] at he
  have eq := (T.app.inj he).1
  cases es with
  | nil => simp at hk
  | cons d es =>
    have hd := ds d (List.mem_cons_self ..)
    have hds : Ds es := fun _ e => ds _ (List.mem_cons_of_mem _ e)
    simp only [List.length_cons] at hk
    let n := es.length - as.length
    have aux : spine m.erase (args as) =
        spine (spine (c ⬝ d) (es.take n)) (es.drop n) := by
      rw [← spine_append, List.take_append_drop]
      exact eq
    have len : (args as).length = (es.drop n).length := by
      simp only [args_len, List.length_drop, n]; omega
    obtain ⟨left, right⟩ := spine_injective _ _ aux len
    obtain ⟨u, bs, hs, eu, eb⟩ := split_stack left
    refine ⟨u, bs, hs, ?_, eu.symm ▸ Stream.start wc hd.1 hd.2, ?_⟩
    · intro hb
      subst bs
      have el := congrArg List.length eb
      simp only [args_nil, List.length_nil, List.length_take, n] at el
      omega
    · rw [args_append, eb, right, List.take_append_drop]
      exact hds

theorem change_focus (h : Seen l n (as.length+1) (frame i j m as))
    (hc : Cut (frame i j m as).erase k) (hk : as.length+1 < k) :
    ∃ v, Drop N m v ∧ Below l v := by
  obtain ⟨u, bs, rfl, ne, stream, ds⟩ := split_deeper hc hk
  have hu : Focus l u := by
    refine ⟨stream, n, i, j, _, ds, ?_⟩
    unfold frame
    rw [stack_append]
    exact h.mono (by simp)
  exact below_left hu ne

theorem focus_head (st : Stream m.erase) (tr : Seen l n (as.length+1) (frame i j m as))
    (ds : Ds (args as)) (he : ¬ NearRecord l N) {r : Nat} (step : LH r m u)
    (s : Stream u.erase) : ∃ v, Drop N m v ∧ Below l v := by
  by_cases fits : Fits (as.length+1) (frame i j m as).erase
  · have ef : LH r (frame i j m as) (frame i j u as) := (step.stack as).left
    have low : r < N := Nat.lt_of_not_ge (fun hr =>
      he ⟨_, _, _, _, _, tr, ef, hr, frame_cut st.weak ds, fits⟩)
    have live : Focus l u := ⟨s, n, i, j, as, ds, tr.head ef fits⟩
    exact ⟨_, Drop.head step low, live.below⟩
  · apply Classical.byContradiction
    intro bad
    apply fits
    intro d hd
    exact Nat.le_of_not_gt (fun gt => bad (change_focus tr hd gt))

theorem initial_focus (h : l.erase = p ⬝ δ ⬝ x) (w : Weak p) : Below l l := by
  obtain ⟨i,u,a,rfl,f,e⟩ := L.app_parts h
  obtain ⟨j,rfl⟩ := L.var_parts e
  have st : Stream u.erase := f.symm ▸ Stream.start w delta_closed (.refl _)
  exact ⟨u, [(i, .var j 0)], rfl, st, 0, i, j, [], by simp [Ds], .init, .init⟩

end Statman
