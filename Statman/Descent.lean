import Statman.Focus
import Statman.FrozenPath
import Statman.RankSN
import Statman.RankProjection

namespace Statman

variable {l m : L} {N : Nat}

theorem focus_progress (pos : Positive l.erase)
    (he : ¬ NearRecord l N) (h : Focus l m) : ∃ u, Drop N m u ∧ Below l u := by
  obtain ⟨s, n, i, j, as, ds, tr⟩ := h
  rcases s.view with ⟨r,b,e,sb⟩ | ⟨r,D,v,rfl,c,d,s⟩
  · exact focus_head s tr ds he e sb
  · obtain ⟨k,i',j',bs,_,ds',tr'⟩ := frozen_path pos s.weak ⟨c,d⟩ ds tr
    have live : Focus l (v.bump k) := ⟨by simpa using s, n+1, i', j', bs, ds', tr'⟩
    exact ⟨_, .right, live.below⟩

theorem below_progress (pos : Positive l.erase)
    (he : ¬ NearRecord l N) (h : Below l m) : ∃ u, Drop N m u ∧ Below l u := by
  obtain ⟨u,as,rfl,f⟩ := h
  cases as with
  | nil => exact focus_progress pos he f
  | cons a as => exact below_left f (by simp)

theorem no_below (pos : Positive l.erase)
    (he : ¬ NearRecord l N) (m : L) : ¬ Below l m := by
  refine safe_induction (N := N) (P := fun t => ¬ Below l t) ?_ m
  intro t ih h
  obtain ⟨u,e,b⟩ := below_progress pos he h
  exact ih u e b

/-- The selected events have unbounded rank for every initial labelling. -/
theorem nearRecord {w : T} (hw : Weak w) (e : l.erase = w ⬝ δ ⬝ x) (N : Nat) :
    NearRecord l N := by
  have pos : Positive l.erase := e.symm ▸ hw.positive
  exact Classical.byContradiction (fun h => no_below pos h l (initial_focus e hw))

theorem noCrossing {w : T} {r s : Nat}
    (hw : Weak w) (hr : 2 ≤ r) (hs : 1 ≤ s) :
    ¬ (rights (w ⬝ δ) r ⬝ x ≋ pref x s (w ⬝ δ ⬝ x)) := by
  rintro ⟨v,hv,hwv⟩
  obtain ⟨l,N,el,match_event⟩ := rank_projection hv hwv
  have earlier : Earlier l N := earlier_of_agree hw.delta.closed hw.positive hr hs el match_event
  have ew : l.erase = rights w r ⬝ δ ⬝ x := by
    rw [← rights_succ, el]
    rfl
  obtain ⟨_, _, _, _, _, h, step, rank, cut, _⟩ := nearRecord (hw.rights r) ew N
  exact Nat.not_lt_of_ge rank (h.low step earlier cut)

end Statman
