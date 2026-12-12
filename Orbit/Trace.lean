import Orbit.Words
import EHKP.FibresSeparate
import Uniform.Interleave

/-! Trace languages of a recurrent uniform generator. We alternate
a faithful encoding of all closed inputs with the chosen outputs on B.
The two parts of the range are disjoint even modulo β. -/

namespace Orbit
open Statman Statman.T EHKP
open Uniform (num num_closed
  imageProgram imageProgram_red interleave one exactReducts)
open Uniform.Cycle (one_count one_closed recurrent_one)
open Uniform.Enumeration (enumerate)

def Emits (m a : T) : Prop := Steps Beta m (.lam m ⬝ a)

def Fpc (a : T) : Prop := a.Closed ∧ Conv (a ⬝ x) (x ⬝ (a ⬝ x))

def Programmed (w : Nat → List Op) : Prop :=
  ∃ p : T, p.Closed ∧ ∀ n, Steps Beta (p ⬝ num n) (word (w n))

/-- The marker template has one parameter slot. -/
def mark : T := lam (Z x)

private theorem mark_closed : mark.Closed := by
  simp [mark, Z, Fibres.body, Fibres.marker, Fibres.eta, Fibres.code,
    I, x, Closed, Scoped]

private theorem mark_red (p : T) : Red (mark ⬝ p) (Z p) := H.root.red

def markerCtx : Uniform.Ctx :=
  .lam (.left (.right (Fibres.code ⬝ Fibres.code)
    (.right (x ⬝ I ⬝ I ⬝ I ⬝ lam I) .hole)) (Fibres.eta x))

def outputCtx (m : T) : Uniform.Ctx := .right (lam m) markerCtx

theorem markerCtx_plug {p : T} (hp : p.Closed) : markerCtx.plug p = Z p := by
  rw [Z, hp.ren]
  rfl

theorem outputCtx_plug (m : T) {p : T} (hp : p.Closed) :
    (outputCtx m).plug p = lam m ⬝ Z p := by
  change lam m ⬝ markerCtx.plug p = _
  rw [markerCtx_plug hp]

theorem run_fixed (us : List Op) :
    run B us ⬝ x ≋ x ⬝ (run B us ⬝ x) := by
  obtain ⟨as,w,e⟩ := Fibres.run_word B us
  exact ((e.eqv.left x).trans (w.fixed B_closed B_fixed)).trans ((e.eqv.left x).right x).symm

structure Trace (m : T) (w : Nat → List Op) : Prop where
  closed : m.Closed
  single : Uniform.redexes m = 1
  returns : ∀ q, Steps Beta m q → Steps Beta q m
  emitsSeed : ∀ p : T, p.Closed → Emits m (Z p)
  fixed : ∀ a, Emits m a → Fpc a
  spectrum : ∀ u, Emits m (run B u) ↔ ∃ n, w n = u
  covers : ∀ a, Emits m a →
    (∃ p : T, p.Closed ∧ Z p ≋ a) ∨ ∃ n, run B (w n) ≋ a

/-- The β-classes of the outputs form a disjoint union of the seed classes
and the selected orbit classes. -/
theorem Trace.output_classes {m : T} {w : Nat → List Op} (h : Trace m w) (a : T) :
    let seeds := ∃ p : T, p.Closed ∧ Z p ≋ a
    let orbit := ∃ n, run B (w n) ≋ a
    ((∃ b, Emits m b ∧ b ≋ a) ↔ seeds ∨ orbit) ∧ ¬ (seeds ∧ orbit) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨b, hb, e⟩
    rcases h.covers b hb with ⟨p, hp, r⟩ | ⟨n, r⟩
    · exact .inl ⟨p, hp, r.trans e⟩
    · exact .inr ⟨n, r.trans e⟩
  · rintro (⟨p, hp, r⟩ | ⟨n, r⟩)
    · exact ⟨_, h.emitsSeed p hp, r⟩
    · exact ⟨_, (h.spectrum _).mpr ⟨n, rfl⟩, r⟩
  · rintro ⟨⟨p, _, r⟩, ⟨n, e⟩⟩
    exact Z_ne_run_B p (w n) (r.trans e.symm)

theorem Trace.generator {m : T} {w : Nat → List Op} (h : Trace m w) :
    outputCtx m ≠ .hole ∧
      ∀ p : T, p.Closed → Steps Beta m ((outputCtx m).plug p) ∧ Beta ((outputCtx m).plug p) m := by
  refine ⟨(by intro e; cases e), ?_⟩
  intro p hp
  rw [outputCtx_plug m hp]
  exact ⟨h.emitsSeed _ hp, Uniform.outputContext_return h.closed _⟩

theorem assemble (free : ∀ u v, run B u ≋ run B v → u = v)
    {w : Nat → List Op} (pw : Programmed w) : ∃ m, Trace m w := by
  obtain ⟨p,hp,hw⟩ := pw
  obtain ⟨e,ev,od⟩ := interleave (imageProgram mark).term (reader p)
    (Uniform.SK.term_closed _) (reader_closed hp)
  let q n := Uniform.Enumeration.program.term ⬝ num n
  have se (n : Nat) : Red (e.term ⬝ num (2*n)) (Z (q n)) :=
    ((ev n).trans (imageProgram_red mark_closed n)).trans (mark_red _)
  have so (n : Nat) : Red (e.term ⬝ num (2*n+1)) (run B (w n)) :=
    (od n).trans (reader_red hp (red_iff_betaSteps.mpr (hw n)))
  have introOut {n : Nat} {a : T} (h : Red (e.term ⬝ num n) a) : Emits (one e) a :=
    red_iff_betaSteps.mp ((exactReducts e .refl .refl a).mpr ⟨n,h⟩)
  have casesOut {a : T} (h : Emits (one e) a) :
      a.Closed ∧ ((∃ n, Z (q n) ≋ a) ∨ (∃ n, run B (w n) ≋ a)) := by
    obtain ⟨i,r⟩ := (exactReducts e .refl .refl a).mp (red_iff_betaSteps.mpr h)
    refine ⟨r.closed (e.term_closed.app (num_closed i)),?_⟩
    rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with hi|hi
    · rw [hi] at r
      exact .inl ⟨_, (se _).eqv.symm.trans r.eqv⟩
    · rw [hi] at r
      exact .inr ⟨_, (so _).eqv.symm.trans r.eqv⟩
  refine ⟨one e, one_closed _, one_count _,
    fun q h => red_iff_betaSteps.mp (recurrent_one e (red_iff_betaSteps.mpr h)),?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨n,r⟩ := enumerate ha
    have rz : Red (Z (q n)) (Z a) := by
      have d := r.ren Nat.succ
      exact (((d.right _).right _).left _).lam
    exact introOut ((se n).trans rz)
  · intro a ha
    obtain ⟨ca,h⟩ := casesOut ha
    refine ⟨ca, ?_⟩
    rcases h with ⟨n,r⟩|⟨n,r⟩
    · exact (((r.symm.left x).trans (Z_fixed _)).trans ((r.left x).right x)).conv
    · exact (((r.symm.left x).trans (run_fixed _)).trans ((r.left x).right x)).conv
  · intro u
    constructor
    · intro h
      rcases (casesOut h).2 with ⟨n,r⟩|⟨n,r⟩
      · exact (Z_ne_run_B _ _ r).elim
      · exact ⟨n, free _ _ r⟩
    · rintro ⟨n,rfl⟩
      exact introOut (so n)
  · intro a ha
    rcases (casesOut ha).2 with ⟨n, r⟩ | h
    · exact .inl ⟨q n, Uniform.Enumeration.program.term_closed.app (num_closed n), r⟩
    · exact .inr h

end Orbit
