import EHKP.Suffix

/-!
# Inserting a block before a common suffix

A cut for DᵏH in the shorter test yields a cut for Dᵏ⁺¹H in a replay
of the very same generic event. Two applications exceed the bound of
the selected near-peak event.
-/

namespace EHKP
open Statman Statman.Hole

variable {a b z t u v g d : T} {as bs ts ds us ws : List T} {k m n p q i r N : Nat}

private theorem supply_plug (sc : ∀ a ∈ us, a.Scoped 1) (cl : d.Closed)
    (f : Pairwise (fun e b => plug e d ≋ b) us bs) :
    Supply (us.map (T.sub (ext d T.var))) bs := by
  induction f with
  | nil => exact Supply.nil
  | cons g _ ih =>
    refine Supply.cons ⟨(sc _ (by simp)).sub ?_,g⟩ (ih fun _ h => sc _ (by simp [h]))
    intro i hi
    obtain rfl : i = 0 := by omega
    exact cl

namespace Insertion

variable {s : Insertion}

theorem reinsert (sh : s.suffix = a :: ts) (sd : s.ds = d :: ds)
    (sc : g.Scoped 1) (o : Obs g) (hh : H g t)
    (cut : s.HasCut (spine (plug g a) ts ⬝ x) k) :
    s.HasCut (spine (plug g d) (ds ++ s.suffix) ⬝ x) (k+1) := by
  have wh := s.suffix_word
  have wd := s.word
  rw [sh] at wh
  rw [sd] at wd
  obtain ⟨m,rfl,ph⟩ := wh.start
  obtain ⟨n,rfl,pd⟩ := wd.start
  obtain ⟨c,us,w,su,eq⟩ := cut
  have row : s.row k = (s.copies k ++ [D m]) ++ ts := by
    rw [row,sh,List.append_assoc,List.singleton_append]
  rw [row] at su
  obtain ⟨vs,xs,rfl,f,e⟩ := su.split
  rw [spine_append] at eq
  have hv := (spine_injective _ _ (T.app.inj eq).1 e.length.symm).1
  obtain ⟨c',es,eg,hc,he⟩ := spine_retract hv ⟨_,hh⟩
  rw [eg] at sc o
  rw [← hc] at w
  rw [← he] at f
  obtain ⟨wc,eqv⟩ := cut_inversion sc o w (pw_sub (a := D m) f.eqv) (s.copies_word k) n
  have new := supply_plug (spine_scoped sc).2 (D_closed n) eqv
  have rest := Supply.literal (as := ds ++ s.suffix) (by
    intro t h
    rcases List.mem_append.mp h with a | a
    · exact pd.closed _ a
    · exact s.suffix_word.closed _ a)
  have next : s.row (k+1) = (s.copies k ++ [D n]) ++ (ds ++ s.suffix) := by
    rw [Insertion.row,copies_add,sd,List.append_assoc,List.append_assoc,
      List.singleton_append,List.cons_append]
  refine ⟨_,_,wc,next.symm ▸ new.append rest,?_⟩
  rw [eg,plug,spine_sub,← spine_append]
  rfl

theorem not_transfer (sh : s.suffix = a :: ts) (h : Transit a ts t) (cut : s.HasCut t k) :
    False := by
  obtain ⟨_,u,b,cl,sc,hh,ho,rfl⟩ := h
  have wh := s.suffix_word
  rw [sh] at wh
  obtain ⟨q,_,path⟩ := wh.start
  have len := cut.bound cl sc hh path ho
  rw [row,sh,List.length_append,List.length_cons] at len
  omega

/-- A higher-ranked event has a strictly earlier copy with one extra D. -/
def Earlier (s : Insertion) (z : T) (N : Nat) :=
  ∀ {n y r v k}, LTrace (s.test z 1).zero n y → LH r y v → N ≤ r →
    s.HasCut y.erase k →
    ∃ i u q w, i < n ∧ LTrace (s.test z 1).zero i u ∧ LH q u w ∧
      r ≤ q+N ∧ s.HasCut u.erase (k+1)

theorem earlier (hw : Weak z) (hp : 0 < p)
    (h : s.test z 1 ≋ pref x p (s.test z 0)) : ∃ N, s.Earlier z N := by
  obtain ⟨N,matchEvent⟩ := rank_match h
  refine ⟨N,?_⟩
  intro n y r v k tr step big cut
  obtain ⟨u,v',q,same,f,le,ag⟩ := matchEvent tr step big
  obtain ⟨i,rfl,short⟩ := unpref_event same f
  have c : s.HasCut u.erase k := by
    have e := short.erase
    rw [T.erase_zero] at e
    obtain ⟨t,eq,cl⟩ := s.positive hw 0 e f.erase
    rw [eq] at ag ⊢
    exact cut.transport ag cl
  obtain ⟨a,ts,sh⟩ := List.exists_cons_of_ne_nil s.suffix_ne
  obtain ⟨d,ds,sd⟩ := List.exists_cons_of_ne_nil s.nonempty
  have wh := s.suffix_word
  rw [sh] at wh
  rw [test_zero,sh] at short
  rcases locate_event hw wh short f with byTransfer|⟨g,b,gtr,gstep,eg⟩
  · exact (not_transfer sh byTransfer c).elim
  rw [eg] at c
  have fresh := reinsert sh sd (trace_scoped gtr (scoped_observer hw.closed))
    (trace_obs gtr (weak_observer hw)) gstep.erase c
  have wd := s.word.append s.suffix_word
  rw [sd,List.cons_append] at wd
  obtain ⟨w,w',back,ne,ew⟩ := copy_event hw.closed wd gtr gstep
  rw [test_one,sd,List.cons_append]
  exact ⟨i,w,q,w',by omega,back,ne,le,ew.symm ▸ fresh⟩

theorem separation (hw : Weak z) (hp : 0 < p) :
    ¬ (s.test z 1 ≋ pref x p (s.test z 0)) := by
  intro h
  obtain ⟨N,back⟩ := earlier hw hp h
  obtain ⟨n,y,r,v,k,seen,e,hi,cut,_⟩ := s.near_peak (s.test z 1).erase_zero hw (N+N)
  obtain ⟨i,u,j,u',lt,tr,step,le,c⟩ := back seen.trace e (by omega) cut
  obtain ⟨m,w,q,w',lt',tr',step',_,c'⟩ := back tr step (by omega) c
  have impossible := seen.prior tr' step' c' (by omega)
  omega

end Insertion

/-- A positive number of left outputs cannot cancel a nonempty insertion
at a weak seed, even in the presence of a common suffix. -/
theorem word_separation (hw : Weak z) (d : Word ds) (nd : ds ≠ []) (w : Word ws)
    (hp : 0 < p) :
    ¬ (spine z (ds ++ ws) ⬝ x ≋ pref x p (spine z ws ⬝ x)) := by
  intro h
  let s : Insertion := ⟨ds,ws,d,nd,w⟩
  have g := h.wrap.trans (wrap_pref p _).eqv
  rw [wrap_closed_app ((d.append w).weak hw).closed,wrap_closed_app (w.weak hw).closed] at g
  apply Insertion.separation (s := s) hw hp
  rw [s.test_one,s.test_zero,Insertion.suffix,← List.append_assoc,spine_snoc,spine_snoc]
  exact g

end EHKP
