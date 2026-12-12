import Statman.Positive
import Statman.Rank

namespace Statman

variable {m n k : Nat} {p q t a b u v w : T} {ts : List T}

theorem bySnoc {α : Type} {M : List α → Prop} (as : List α)
    (nil : M []) (snoc : ∀ l a, M l → M (l ++ [a])) : M as := by
  suffices ∀ l : List α, M l.reverse from by simpa using this as.reverse
  intro l
  induction l with
  | nil => exact nil
  | cons a l ih => simpa using snoc l.reverse a ih

theorem spine_snoc (p : T) (l : List T) (a : T) :
    spine p (l ++ [a]) = spine p l ⬝ a := spine_append ..

theorem rights_succ (p : T) (n : Nat) : rights p (n+1) = rights p n ⬝ δ := by
  simp only [rights, List.replicate_succ', spine_snoc]

theorem Weak.rights (h : Weak w) (k : Nat) : Weak (Statman.rights w k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [rights_succ]; exact ih.delta

theorem Ds.append {l r : List T} (hl : Ds l) (hr : Ds r) : Ds (l ++ r) := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · exact hl t h
  · exact hr t h

theorem Ds.replicate (k : Nat) : Ds (List.replicate k δ) := by
  intro t h
  rw [(List.mem_replicate.mp h).2]
  exact ⟨delta_closed, .refl _⟩

theorem Ds.snoc {l : List T} (h : Ds l) (c : a.Closed) (e : a ≋ δ) : Ds (l ++ [a]) :=
  h.append (by intro t f; simp at f; subst t; exact ⟨c, e⟩)

theorem Ds.closed {l : List T} (h : Ds l) (c : a.Closed) : (spine a l).Closed := by
  induction l generalizing a with
  | nil => exact c
  | cons v l ih =>
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (c.app (h v (by simp)).1)

theorem Ds.normalize {l : List T} (h : Ds l) (a : T) :
    spine a l ≋ rights a l.length := by
  induction l generalizing a with
  | nil => exact .refl _
  | cons v l ih =>
    exact (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (a ⬝ v)).trans
      (((h v (by simp)).2.right a).spine (List.replicate l.length δ))

theorem Agr.transport {c u : T} (h : Agr (spine c ts) u) (o : Weak c)
    (d : Ds ts) (cu : u.Closed) : Cut (u ⬝ x) ts.length := by
  induction ts using bySnoc generalizing u with
  | nil =>
    exact ⟨u, [], o.eqv h.eqv cu, by simp [Ds], rfl, rfl⟩
  | snoc l a ih =>
    rw [spine_snoc] at h
    cases h with
    | @app _ g _ b e f =>
      obtain ⟨y, ys, wy, dy, len, he⟩ := ih e (fun v hv => d _ (by simp [hv])) cu.left
      have hb := f.symm.trans (d a (by simp)).2
      exact ⟨y, ys ++ [b], wy, dy.snoc cu.right hb,
        by simp [len], by rw [spine_snoc, (T.app.inj he).1]⟩

theorem Agr.cut (h : Agr a (u ⬝ x)) (c : u.Closed) (e : Cut a k) : Cut (u ⬝ x) k := by
  obtain ⟨p, l, w, d, rfl, rfl⟩ := e
  cases h with
  | app h _ => exact h.transport w d c

theorem Cut.more (h : Cut (t ⬝ x) m) (k : Nat) : Cut (rights t k ⬝ x) (m+k) := by
  obtain ⟨p, l, w, d, rfl, he⟩ := h
  exact ⟨p, l ++ List.replicate k δ, w, d.append (.replicate k), by simp,
    by rw [spine_append, (T.app.inj he).1]; rfl⟩

theorem Trace.more (h : Trace (t ⬝ x) n (a ⬝ x)) (ct : t.Closed) (ca : a.Closed)
    (k : Nat) : Trace (rights t k ⬝ x) n (rights a k ⬝ x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have c : ∀ {p : T}, p.Closed → (rights p k).Closed :=
      fun e => (Ds.replicate k).closed e
    simpa only [wrap_closed_app (c ct), wrap_closed_app (c ca), rights_succ] using ih.wrap

theorem H.more (h : H (t ⬝ x) a) (k : Nat) : ∃ b, H (rights t k ⬝ x) b := by
  by_cases e : ∃ u, H t u
  · obtain ⟨u, hu⟩ := e
    exact ⟨_, .left (hu.spine _)⟩
  cases h with
  | @root b =>
    cases k with
    | zero => exact ⟨_, .root⟩
    | succ k => exact ⟨_, .left (H.root.spine (List.replicate k δ))⟩
  | left g => exact (e ⟨_, g⟩).elim

theorem Trace.unemit (h : Trace (x ⬝ t) n a) :
    (n = 0 ∧ a = x ⬝ t) ∨ ∃ i, n = i+1 ∧ Trace t i a := by
  induction h with
  | init => exact .inl ⟨rfl, rfl⟩
  | head _ g ih =>
    rcases ih with ⟨_, rfl⟩ | ⟨i, rfl, h⟩
    · exact g.not_x.elim
    · exact .inr ⟨_, rfl, h.head g⟩
  | emit _ ih =>
    rcases ih with ⟨rfl, e⟩ | ⟨i, rfl, h⟩
    · cases e; exact .inr ⟨_, rfl, .init⟩
    · exact .inr ⟨_, rfl, h.emit⟩

theorem Trace.unpref (h : Trace (pref x m t) n a) (f : H a b) :
    ∃ i, n = i+m ∧ Trace t i a := by
  induction m generalizing n with
  | zero => exact ⟨_, rfl, h⟩
  | succ m ih =>
    rcases h.unemit with ⟨_, rfl⟩ | ⟨j, rfl, hj⟩
    · exact f.not_x.elim
    obtain ⟨i, rfl, hi⟩ := ih hj
    exact ⟨_, rfl, hi⟩

theorem Agr.head (h : Agr a b) (f : H a u) : ∃ v, H b v := by
  induction f generalizing b with
  | root =>
    cases h with
    | app g _ => cases g; exact ⟨_, .root⟩
  | left _ ih =>
    cases h with
    | app g _ =>
      obtain ⟨_, hv⟩ := ih g
      exact ⟨_, .left hv⟩

def Earlier (l : L) (N : Nat) : Prop :=
  ∀ {n a r b k}, LTrace l n a → LH r a b → N ≤ r → Cut a.erase k →
    ∃ i c u d, i < n ∧ Trace l.erase i c ∧ H c u ∧ Cut c d ∧ k+2 ≤ d

theorem earlier_of_agree {l : L} {N r s : Nat}
    (cl : t.Closed) (pos : Positive (t ⬝ x)) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (el : l.erase = rights t r ⬝ x)
    (h : ∀ {n a j b}, LTrace l n a → LH j a b → N ≤ j →
          ∃ c, Trace (pref x s (t ⬝ x)) n c ∧ Agr a.erase c) :
    Earlier l N := by
  intro n a j b k ha he hj hk
  obtain ⟨c, tr, agr⟩ := h ha he hj
  obtain ⟨_, hc⟩ := agr.head he.erase
  obtain ⟨i, rfl, tc⟩ := tr.unpref hc
  obtain ⟨u, rfl, cu⟩ := pos tc hc
  have ct := (agr.cut cu hk).more r
  obtain ⟨_, hu⟩ := hc.more r
  rw [el]
  exact ⟨i, _, _, _, by omega, tc.more cl cu r, hu, ct, by omega⟩

end Statman
