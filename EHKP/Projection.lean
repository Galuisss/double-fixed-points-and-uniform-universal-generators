import Statman

/-!
# Matching labelled head events under β-conversion

Lift both reductions to a common reduct, retaining the inherited labels on
each side. A parallel development preserves the ranks of surviving events
exactly. The two labellings of the common reduct differ by a fixed bound
which is preserved throughout the subsequent observation.
-/

namespace EHKP

open Statman

namespace Projection

variable {k n r : Nat} {t u v a b : L}

/-- A parallel development that contracts nothing along the head spine. -/
private inductive Front (k : Nat) : L → L → Prop where
  | var {p i} : Front k (.var p i) (.var p i)
  | lam {p b c} : LPar k b c → Front k (.lam p b) (.lam p c)
  | app {p f g a b} : Front k f g → LPar k a b → Front k (.app p f a) (.app p g b)

private theorem split (d : LPar k t u) :
    Front k t u ∨ ∃ v r, LH r t v ∧ r < k ∧ LPar k v u := by
  induction d with
  | var => exact .inl .var
  | lam h => exact .inl (.lam h)
  | app _ g ih _ =>
    rcases ih with h | ⟨_, _, e, small, h⟩
    · exact .inl (.app h g)
    · exact .inr ⟨_, _, .left e, small, .app h g⟩
  | beta small h g => exact .inr ⟨_, _, .root, small, h.fire g⟩

/-- Skip precisely the initial head contractions in the development.
    These have bounded rank, so the process terminates. -/
private theorem expose (d : LPar k t u) (path : LTrace a n t) :
    ∃ v, LTrace a n v ∧ Front k v u := by
  induction safe_all k t with
  | intro t _ ih =>
    rcases split d with h | ⟨_, _, e, small, h⟩
    · exact ⟨_, path, h⟩
    · exact ih _ (.head e small) h (path.head e)

private theorem Front.pull (h : Front k t u) (e : LH r u v) :
    ∃ w, LH r t w ∧ LPar k w v ∧ Agr u.erase t.erase := by
  induction h generalizing v with
  | var => cases e
  | lam => cases e
  | app f g ih =>
    cases e with
    | root =>
      cases f with
      | lam d => exact ⟨_, .root, d.fire g, .app (.lam d.erase.eqv.lam.symm) g.erase.eqv.symm⟩
    | left e =>
      obtain ⟨_, step, d, same⟩ := ih e
      exact ⟨_, .left step, .app d g, .app same g.erase.eqv.symm⟩

private theorem backward (d : LPar k t u) (path : LTrace u n b) :
    ∃ a, LTrace t n a ∧ Front k a b := by
  induction path with
  | init => exact expose d .init
  | head _ e ih =>
    obtain ⟨_, path, h⟩ := ih
    obtain ⟨_, step, g, _⟩ := h.pull e
    exact expose g (path.head step)
  | emit _ ih =>
    obtain ⟨_, path, h⟩ := ih
    cases h with
    | app f g =>
      cases f
      exact expose g path.emit

/-! ## Comparing labellings of the same term -/

/-- Each label on the left exceeds the corresponding one on the right by at most `k`. -/
private inductive Gap (k : Nat) : L → L → Prop where
  | var {p q i} : p ≤ q + k → Gap k (.var p i) (.var q i)
  | lam {p q b c} : p ≤ q + k → Gap k b c → Gap k (.lam p b) (.lam q c)
  | app {p q f g a b} : p ≤ q + k → Gap k f g → Gap k a b → Gap k (.app p f a) (.app q g b)

private theorem bounded (e : t.erase = u.erase) : ∃ m, ∀ k, m ≤ k → Gap k t u := by
  induction t generalizing u with
  | var p i =>
    cases u <;> cases e
    exact ⟨p, fun _ _ => .var (by omega)⟩
  | lam p b ih =>
    cases u <;> simp [L.erase] at e
    obtain ⟨m, h⟩ := ih e
    exact ⟨max p m, fun k _ => .lam (by omega) (h k (by omega))⟩
  | app p f a ih₁ ih₂ =>
    cases u <;> simp [L.erase] at e
    obtain ⟨m, h⟩ := ih₁ e.1
    obtain ⟨n, g⟩ := ih₂ e.2
    exact ⟨max p (max m n), fun k _ => .app (by omega) (h k (by omega)) (g k (by omega))⟩

private theorem Gap.eqv (d : Gap k t u) : t.erase ≋ u.erase := by
  induction d with
  | var => exact .refl _
  | lam _ _ ih => exact ih.lam
  | app _ _ _ ih₁ ih₂ => exact ih₁.app ih₂

private theorem Gap.ren (d : Gap k t u) (f : Nat → Nat) : Gap k (t.ren f) (u.ren f) := by
  induction d generalizing f with
  | var h => exact .var h
  | lam h _ ih => exact .lam h (ih _)
  | app h _ _ ih₁ ih₂ => exact .app h (ih₁ _) (ih₂ _)

variable {p q s : Nat}

private theorem Gap.bump (d : Gap k t u) (e : p ≤ q + k) : Gap k (t.bump p) (u.bump q) := by
  cases d with
  | var => exact .var (by omega)
  | lam _ h => exact .lam (by omega) h
  | app _ h g => exact .app (by omega) h g

private theorem Gap.sub (d : Gap k t u) {σ τ : Nat → L} (e : ∀ i, Gap k (σ i) (τ i)) :
    Gap k (t.sub σ) (u.sub τ) := by
  induction d generalizing σ τ with
  | var h => exact (e _).bump h
  | lam h _ ih =>
    refine .lam h (ih ?_)
    intro i
    cases i with
    | zero => exact .var (Nat.zero_le _)
    | succ i => exact (e i).ren Nat.succ
  | app h _ _ ih₁ ih₂ => exact .app h (ih₁ e) (ih₂ e)

private theorem Gap.fire (d : Gap k t u) (g : Gap k a b) (hp : p ≤ q + k) (hr : r ≤ s + k) :
    Gap k (L.fire p r t a) (L.fire q s u b) := by
  apply Gap.bump (p := max p (r+1)) (q := max q (s+1)) _ (by omega)
  apply d.sub (σ := L.ext (a.bump (r+1)) (L.var 0)) (τ := L.ext (b.bump (s+1)) (L.var 0))
  intro i
  cases i with
  | zero => exact g.bump (by omega)
  | succ => exact .var (Nat.zero_le _)

private theorem Gap.head (d : Gap k t u) (e : LH r t v) :
    ∃ s w, LH s u w ∧ r ≤ s + k ∧ Gap k v w ∧ Agr t.erase u.erase := by
  induction e generalizing u with
  | root =>
    cases d with
    | app hp f g =>
      cases f with
      | lam hr h => exact ⟨_, _, .root, hr, h.fire g hp hr, .app (.lam h.eqv.lam) g.eqv⟩
  | left e ih =>
    cases d with
    | app hp f g =>
      obtain ⟨_, _, step, le, d, same⟩ := ih f
      exact ⟨_, _, .left step, le, .app hp d g, .app same g.eqv⟩

private theorem Gap.trace (d : Gap k t u) (path : LTrace t n a) :
    ∃ b, LTrace u n b ∧ Gap k a b := by
  induction path with
  | init => exact ⟨_, .init, d⟩
  | head _ e ih =>
    obtain ⟨_, path, h⟩ := ih
    obtain ⟨_, _, step, _, g, _⟩ := h.head e
    exact ⟨_, path.head step, g⟩
  | emit _ ih =>
    obtain ⟨_, path, h⟩ := ih
    cases h with
    | app _ f g =>
      cases f
      exact ⟨_, path.emit, g⟩

/-! ## Composition along a conversion -/

private def Matches (t u : L) :=
  ∃ N : Nat, ∀ {n a r b}, LTrace t n a → LH r a b → N ≤ r →
    ∃ c d s, LTrace u n c ∧ LH s c d ∧ r ≤ s + N ∧ Agr a.erase c.erase

private theorem Matches.trans (h : Matches t u) (g : Matches u v) : Matches t v := by
  obtain ⟨k, h⟩ := h
  obtain ⟨m, g⟩ := g
  refine ⟨k + m, ?_⟩
  intro n a r b path e big
  obtain ⟨_, _, _, path', e', le, same⟩ := h path e (by omega)
  obtain ⟨_, _, _, path'', e'', le', same'⟩ := g path' e' (by omega)
  exact ⟨_, _, _, path'', e'', by omega, same.trans same'⟩

private theorem relabel (e : t.erase = u.erase) : Matches t u := by
  obtain ⟨k, h⟩ := bounded e
  refine ⟨k, ?_⟩
  intro n a r b path step _
  obtain ⟨_, path', d⟩ := (h k (Nat.le_refl _)).trace path
  obtain ⟨_, _, step', le, _, same⟩ := d.head step
  exact ⟨_, _, _, path', step', le, same⟩

private theorem parallel (d : LPar k t u) : Matches t u ∧ Matches u t := by
  refine ⟨⟨k, ?_⟩, ⟨0, ?_⟩⟩
  · intro n a r b path e big
    obtain ⟨_, path', g⟩ := d.forward path
    rcases g.strip e with ⟨small, _⟩ | ⟨_, step, _, same⟩
    · omega
    exact ⟨_, _, _, path', step, by omega, same⟩
  · intro n a r b path e _
    obtain ⟨_, path', g⟩ := backward d path
    obtain ⟨_, step, _, same⟩ := g.pull e
    exact ⟨_, _, _, path', step, Nat.le_refl _, same⟩

private theorem reduction {x y : T} (h : Red x y) (et : t.erase = x) (eu : u.erase = y) :
    Matches t u ∧ Matches u t := by
  induction h generalizing t with
  | refl =>
    have e := et.trans eu.symm
    exact ⟨relabel e, relabel e.symm⟩
  | step d _ ih =>
    obtain ⟨k, small⟩ := LPar.bounded t
    obtain ⟨_, g, ev⟩ := LPar.lift d et small
    obtain ⟨f, b⟩ := parallel g
    obtain ⟨f', b'⟩ := ih ev eu
    exact ⟨f.trans f', b'.trans b⟩

end Projection

/-- Every sufficiently high head event has a matching event in the same output
    layer of a β-convertible term, with bounded rank loss and agreeing spine. -/
theorem rank_match {t w : T} (h : t ≋ w) :
    ∃ N : Nat, ∀ {n a r b}, LTrace t.zero n a → LH r a b → N ≤ r →
      ∃ c d s, LTrace w.zero n c ∧ LH s c d ∧ r ≤ s + N ∧ Agr a.erase c.erase := by
  obtain ⟨z, ht, hw⟩ := h
  have f := Projection.reduction ht t.erase_zero z.erase_zero
  have g := Projection.reduction hw w.erase_zero z.erase_zero
  exact f.1.trans g.2

end EHKP
