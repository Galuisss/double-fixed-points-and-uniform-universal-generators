import Statman.Trace
import Statman.Core

namespace Statman

variable {a b c t u v w : T} {n : Nat}

theorem Agr.trans (h : Agr a b) (g : Agr b c) : Agr a c := by
  induction h generalizing c with
  | lam e => cases g with | lam f => exact .lam (e.trans f)
  | app _ e ih => cases g with | app g f => exact .app (ih g) (e.trans f)

theorem Agr.symm (h : Agr a b) : Agr b a := by
  induction h with
  | lam e => exact .lam e.symm
  | app _ e ih => exact .app ih e.symm

theorem Agr.eqv (h : Agr a b) : a ≋ b := by
  induction h with
  | lam e => exact e
  | app _ e ih => exact ih.app e

theorem Trace.hs (h : Trace t n a) (e : Hs a b) : Trace t n b := by
  induction e with
  | refl => exact h
  | step e _ ih => exact ih (h.head e)

theorem HeadRed.back_agree (h : HeadRed c a) (e : H a b) : Agr a c := by
  induction e generalizing c with
  | root =>
    cases h with
    | app h f =>
      cases h with
      | lam g => exact .app (.lam g.lam.eqv.symm) f.eqv.symm
  | left _ ih =>
    cases h with
    | app h f => exact .app (ih h) f.eqv.symm

theorem Trace.pull (h : Trace v n a) (e : Red w v) : ∃ c, Trace w n c ∧ Red c a := by
  induction h with
  | init => exact ⟨_, .init, e⟩
  | head _ g ih =>
    obtain ⟨_, h, r⟩ := ih
    obtain ⟨_, s, u⟩ := r.factor
    obtain ⟨_, j, k⟩ := u.pull g
    exact ⟨_, (h.hs s).head j, k⟩
  | emit _ ih =>
    obtain ⟨_, h, r⟩ := ih
    obtain ⟨_, s, u⟩ := r.head_x
    exact ⟨_, (h.hs s).emit, u⟩

theorem trace_back (hw : Red w v) (ta : Trace v n a) (ha : H a b) :
    ∃ c, Trace w n c ∧ Agr a c := by
  obtain ⟨_, h, r⟩ := ta.pull hw
  obtain ⟨_, s, u⟩ := r.factor
  exact ⟨_, h.hs s, u.back_agree ha⟩

end Statman
