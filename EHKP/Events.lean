import EHKP.Travel
import EHKP.Peak

namespace EHKP
open Statman

variable {l u v d t w z y : L} {a b f g : T} {ts : List T} {i j k m n p q r N : Nat}

/-- Generic events are remembered with the same rank and at the same layer. -/
def Recorded (l : L) (a : T) (ts : List T) (n r : Nat) (u : T) : Prop :=
  ∃ y z, LTrace l n y ∧ LH r y z ∧ u = spine (plug y.erase a) ts ⬝ x

private theorem front (sc : l.erase.Scoped 1) (word : Word (a :: ts))
    (start : LTrace l i t) (h : Replay a ts t u)
    (path : Travel (fun _ => True) u n v) (step : LH r v w)
    (e : Hs t.erase (x ⬝ f)) :
    Transit a ts v.erase ∨ Recorded l a ts (i+n) r v.erase ∨
    ∃ m y z, n = m+1 ∧ LTrace l (i+1) y ∧ Replay a ts y z ∧
      Travel (fun _ => True) z m v := by
  generalize st : t.erase = s at e
  generalize en : x ⬝ f = b at e
  induction e generalizing t u with
  | refl =>
    obtain ⟨p,g,y,rfl,eg,_⟩ := L.app_parts (st.trans en.symm)
    obtain ⟨j,rfl⟩ := L.var_parts eg
    obtain ⟨z,segment,rep⟩ := h.emit (trace_scoped start sc).2 word
    rcases segment.locate path step with tr|⟨m,eq,g⟩
    · exact .inl tr
    · exact .inr (.inr ⟨_,_,_,by omega,start.emit,rep,g⟩)
  | step f _ ih =>
    rw [← st] at f
    obtain ⟨p,t',e',eq'⟩ := f.label
    obtain ⟨u',sp,re⟩ := h.head e'
    cases path with
    | init =>
      obtain ⟨rfl,_⟩ := sp.det step
      exact .inr (.inl ⟨_,_,start,e',h.erase⟩)
    | head g _ path =>
      cases (sp.det g).2
      exact ih (start.head e') re path eq' en
    | emit => exact sp.erase.not_x.elim

theorem Replay.backward (h : Replay a ts l u) (word : Word (a :: ts))
    (sc : l.erase.Scoped 1) (o : Obs l.erase) (e : LTrace u n v) (step : LH r v w) :
    Transit a ts v.erase ∨ Recorded l a ts n r v.erase := by
  suffices ∀ {i n t u}, LTrace l i t → Replay a ts t u →
      Travel (fun _ => True) u n v →
      Transit a ts v.erase ∨ Recorded l a ts (i+n) r v.erase by
    simpa using this (.init : LTrace l 0 l) h (travel_of_trace e)
  intro i n
  induction n generalizing i with
  | zero =>
    intro t u start rep path
    obtain ⟨f,hs,_⟩ := (trace_obs start o).head
    rcases front sc word start rep path step hs with tr|same|⟨m,_,_,eq,_⟩
    · exact .inl tr
    · exact .inr same
    · omega
  | succ n ih =>
    intro t u start rep path
    obtain ⟨f,hs,_⟩ := (trace_obs start o).head
    rcases front sc word start rep path step hs with tr|same|⟨m,_,_,eq,next,rep',path'⟩
    · exact .inl tr
    · exact .inr same
    · cases eq
      rw [show i+(n+1) = (i+1)+n by omega]
      exact ih next rep' path'

theorem scoped_observer (c : b.Closed) : (b ⬝ x).zero.erase.Scoped 1 := by
  rw [T.erase_zero]
  exact ⟨c.scoped _,Nat.zero_lt_succ _⟩

theorem weak_observer (h : Weak b) : Obs (b ⬝ x).zero.erase := by
  rw [T.erase_zero]
  exact h.obs

theorem copy_event (c : b.Closed) (word : Word (a :: ts))
    (tr : LTrace (b ⬝ x).zero n y) (step : LH r y z) :
    ∃ u v, LTrace (spine b (a :: ts) ⬝ x).zero n u ∧ LH r u v ∧
      u.erase = spine (plug y.erase a) ts ⬝ x := by
  obtain ⟨u,e,rep⟩ := (Replay.start c a ts).forward word (scoped_observer c) tr
  obtain ⟨v,g,_⟩ := rep.head step
  exact ⟨u,v,e,g,rep.erase⟩

theorem locate_event (c : Weak b) (word : Word (a :: ts))
    (tr : LTrace (spine b (a :: ts) ⬝ x).zero n u) (step : LH r u v) :
    Transit a ts u.erase ∨ Recorded (b ⬝ x).zero a ts n r u.erase :=
  (Replay.start c.closed a ts).backward word (scoped_observer c.closed) (weak_observer c) tr step

theorem high_event (o : Obs l.erase) (N : Nat) :
    ∃ n u r v, LTrace l n u ∧ LH r u v ∧ N ≤ r := by
  apply Classical.byContradiction
  intro hn
  have stop : ∀ t n, LTrace l n t → False := by
    refine safe_induction (N := N) (P := fun t => ∀ n, LTrace l n t → False) ?_
    intro t ih n tr
    rcases (trace_obs tr o).source with ⟨_,e⟩|⟨_,e⟩
    · obtain ⟨r,u,f,_⟩ := e.label
      have lt : r < N := Nat.lt_of_not_ge fun le => hn ⟨_,_,_,_,tr,f,le⟩
      exact ih _ (.head f lt) _ (tr.head f)
    · obtain ⟨p,g,y,rfl,eg,_⟩ := L.app_parts e
      obtain ⟨j,rfl⟩ := L.var_parts eg
      apply ih _ (Drop.right (k := 0)) (n+1)
      rw [L.bump_zero]
      exact tr.emit
  exact stop l 0 .init

theorem unpref_event (h : LTrace (pref x p a).zero n u) (e : LH r u v) :
    ∃ i, n = i+p ∧ LTrace a.zero i u := by
  induction p generalizing n with
  | zero => exact ⟨_,rfl,h⟩
  | succ p ih =>
    have g := travel_of_trace h
    change Travel _ (.app 0 (.var 0 0) (pref x p a).zero) _ _ at g
    cases g with
    | init => exact e.erase.not_x.elim
    | head f => exact f.erase.not_x.elim
    | @emit _ _ n _ _ g =>
      have t : LTrace (pref x p a).zero n u := by
        simpa using g.trace (.init : LTrace (pref x p a).zero 0 _)
      obtain ⟨i,rfl,f⟩ := ih t
      exact ⟨i,rfl,f⟩

end EHKP
