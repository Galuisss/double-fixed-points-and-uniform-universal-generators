import Statman.RankSyntax
import Statman.Back

namespace Statman

/-- A development contracting only abstraction roots of rank below N. -/
inductive LPar (N : Nat) : L → L → Prop
  | var {r i} : LPar N (.var r i) (.var r i)
  | lam {r b b'} : LPar N b b' → LPar N (.lam r b) (.lam r b')
  | app {p f f' u u'} : LPar N f f' → LPar N u u' →
      LPar N (.app p f u) (.app p f' u')
  | beta {p r b b' u u'} : r < N → LPar N b b' → LPar N u u' →
      LPar N (.app p (.lam r b) u) (L.fire p r b' u')

namespace LPar

variable {N n p r : Nat} {t u v w a b b' u' : L}

theorem erase (d : LPar N t u) : Par t.erase u.erase := by
  induction d with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ hf ha => exact .app hf ha
  | beta _ _ _ hb hu => rw [L.erase_fire]; exact .beta hb hu

theorem ren (d : LPar N t u) (f : Nat → Nat) : LPar N (t.ren f) (u.ren f) := by
  induction d generalizing f with
  | var => exact .var
  | lam _ ih => exact .lam (ih _)
  | app _ _ hf ha => exact .app (hf _) (ha _)
  | beta h _ _ hb hu => rw [L.ren_fire]; exact .beta h (hb _) (hu _)

theorem bump (d : LPar N t u) (k : Nat) : LPar N (t.bump k) (u.bump k) := by
  cases d with
  | var => exact .var
  | lam h => exact .lam h
  | app h g => exact .app h g
  | beta h f g => rw [L.bump_fire]; exact .beta h f g

theorem sub₂ (d : LPar N t u) {s z : Nat → L} (e : ∀ i, LPar N (s i) (z i)) :
    LPar N (t.sub s) (u.sub z) := by
  have up : ∀ {s z : Nat → L}, (∀ i, LPar N (s i) (z i)) →
      ∀ i, LPar N (L.up s i) (L.up z i) := by
    intro s z h i
    cases i with
    | zero => exact .var
    | succ j => exact (h j).ren _
  induction d generalizing s z with
  | var => exact (e _).bump _
  | lam _ ih => exact .lam (ih (up e))
  | app _ _ hf ha => exact .app (hf e) (ha e)
  | beta h _ _ hb hu => rw [L.sub_fire]; exact .beta h (hb (up e)) (hu e)

theorem inst (d : LPar N b b') (e : LPar N u u') : LPar N (b.inst u) (b'.inst u') := by
  apply d.sub₂ (s := L.ext u (L.var 0)) (z := L.ext u' (L.var 0))
  intro i
  cases i
  · exact e
  · exact .var

theorem fire (d : LPar N b b') (e : LPar N u u') :
    LPar N (L.fire p r b u) (L.fire p r b' u') := (d.inst (e.bump _)).bump _

def Bound (N : Nat) : L → Prop
  | .var .. => True
  | .lam r b => r < N ∧ Bound N b
  | .app _ f a => Bound N f ∧ Bound N a

theorem Bound.mono {M : Nat} (d : Bound N t) (e : N ≤ M) : Bound M t := by
  induction t with
  | var => trivial
  | lam _ _ ih => exact ⟨Nat.lt_of_lt_of_le d.1 e, ih d.2⟩
  | app _ _ _ ih₁ ih₂ => exact ⟨ih₁ d.1, ih₂ d.2⟩

theorem bounded (t : L) : ∃ N, Bound N t := by
  induction t with
  | var => exact ⟨0, trivial⟩
  | lam r b ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨max (r+1) n, by exact ⟨by omega, h.mono (Nat.le_max_right ..)⟩⟩
  | app _ _ _ hf ha =>
    obtain ⟨n, h⟩ := hf
    obtain ⟨m, g⟩ := ha
    exact ⟨max n m, h.mono (Nat.le_max_left ..), g.mono (Nat.le_max_right ..)⟩

theorem lift {f g : T} (d : Par f g) (e : t.erase = f) (h : Bound N t) :
    ∃ u, LPar N t u ∧ u.erase = g := by
  induction d generalizing t with
  | var =>
    cases t <;> cases e
    exact ⟨_, .var, rfl⟩
  | lam _ ih =>
    cases t <;> cases e
    obtain ⟨b, d, rfl⟩ := ih rfl h.2
    exact ⟨_, .lam d, rfl⟩
  | app _ _ hf ha =>
    cases t <;> cases e
    obtain ⟨f, d, rfl⟩ := hf rfl h.1
    obtain ⟨a, q, rfl⟩ := ha rfl h.2
    exact ⟨_, .app d q, rfl⟩
  | beta _ _ hb hu =>
    cases t with
    | var => cases e
    | lam => cases e
    | app p f a =>
      cases f <;> cases e
      obtain ⟨b, d, rfl⟩ := hb rfl h.1.2
      obtain ⟨u, q, rfl⟩ := hu rfl h.2
      exact ⟨_, .beta h.1.1 d q, L.erase_fire ..⟩

/-- A head step either belongs to the development or survives at the
    same rank with its entire application spine matched. -/
theorem strip (d : LPar N t u) (g : LH r t v) :
    (r < N ∧ LPar N v u) ∨
    ∃ w, LH r u w ∧ LPar N v w ∧ Agr t.erase u.erase := by
  induction g generalizing u with
  | root =>
    cases d with
    | app h a =>
      cases h with
      | lam e => exact .inr ⟨_, .root, e.fire a, .app (.lam e.erase.red.lam.eqv) a.erase.red.eqv⟩
    | beta h e a => exact .inl ⟨h, e.fire a⟩
  | left g ih =>
    cases d with
    | app f a =>
      rcases ih f with ⟨h, e⟩ | ⟨w, h, e, q⟩
      · exact .inl ⟨h, .app e a⟩
      · exact .inr ⟨_, .left h, .app e a, .app q a.erase.red.eqv⟩
    | beta => cases g

theorem forward (d : LPar N t u) (h : LTrace t n a) :
    ∃ b, LTrace u n b ∧ LPar N a b := by
  induction h with
  | init => exact ⟨_, .init, d⟩
  | head _ g ih =>
    obtain ⟨_, z, e⟩ := ih
    rcases e.strip g with ⟨_, h⟩ | ⟨_, h, f, _⟩
    · exact ⟨_, z, h⟩
    · exact ⟨_, z.head h, f⟩
  | emit _ ih =>
    obtain ⟨_, z, e⟩ := ih
    cases e with
    | app f h =>
      cases f
      exact ⟨_, z.emit, h⟩

end LPar

private theorem head_agree {a b : T} (h : H a b) : Agr a a := by
  induction h with
  | root => exact .app (.lam (.refl _)) (.refl _)
  | left _ ih => exact .app ih (.refl _)

theorem rank_forward {t v : T} (hv : Red t v) {l : L} (e : l.erase = t) :
    ∃ N : Nat, ∀ {n a r b}, LTrace l n a → LH r a b → N ≤ r →
      ∃ c d, Trace v n c ∧ H c d ∧ Agr a.erase c := by
  induction hv generalizing l with
  | refl =>
    subst_vars
    exact ⟨0, fun h g _ => ⟨_, _, h.erase, g.erase, head_agree g.erase⟩⟩
  | step d _ ih =>
    obtain ⟨k, h⟩ := LPar.bounded l
    obtain ⟨_, q, f⟩ := LPar.lift d e h
    obtain ⟨m, p⟩ := ih f
    refine ⟨max k m, ?_⟩
    intro n a r b path step big
    obtain ⟨_, path', e'⟩ := q.forward path
    rcases e'.strip step with ⟨small, _⟩ | ⟨_, step', _, same⟩
    · omega
    obtain ⟨_, _, z, g, y⟩ := p path' step' (by omega)
    exact ⟨_, _, z, g, same.trans y⟩

theorem rank_projection {t v w : T} (hv : Red t v) (hw : Red w v) :
    ∃ (l : L) (N : Nat), l.erase = t ∧ ∀ {n a r b}, LTrace l n a → LH r a b → N ≤ r →
      ∃ c, Trace w n c ∧ Agr a.erase c := by
  obtain ⟨N, f⟩ := rank_forward hv t.erase_zero
  refine ⟨t.zero, N, t.erase_zero, ?_⟩
  intro n a r b h g big
  obtain ⟨_, _, path, step, e⟩ := f h g big
  obtain ⟨_, z, q⟩ := trace_back hw path step
  exact ⟨_, z, e.trans q⟩

end Statman
