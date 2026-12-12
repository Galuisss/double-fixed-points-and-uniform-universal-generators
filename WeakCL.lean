import WeakCL.FiniteControl

/-!
# No uniform universal generator in weak combinatory logic

`Steps false` is weak SK-reduction and `Steps true` adds the rule for I.
The source and the fixed part of the context may contain free variables.
Even the closed SK terms `marker i = K K (payload i)` are inaccessible
for all sufficiently large i. The final statements also allow any positive
number of occurrences of a common hole.
-/

namespace WeakCL

/-- A uniform cutoff for one fixed source and one fixed hole position. -/
theorem markerBound (M : T) (C : Ctx) :
    ∃ N, ∀ (identity : Bool) (i : Nat), Steps identity M (C.plug (marker i)) → i < N := by
  obtain ⟨B, h⟩ := Good.cover M
  obtain ⟨D, g⟩ := C.cover
  obtain ⟨N, f⟩ := finiteControlUpTo (B ++ D) C.depth
  exact ⟨N, fun flag i e => f flag M C i (h.mono (List.subset_append_left ..))
    (g.mono (List.subset_append_right ..)) (Nat.le_refl _) e⟩

/-- TLCA 10, combinatory logic part, and RTA 54. This includes the empty
    context and imposes no closedness restriction on M or C. -/
theorem noUniformGenerator (identity : Bool) :
    ¬ ∃ (M : T) (C : Ctx), ∀ N : T, N.Closed identity → Steps identity M (C.plug N) := by
  rintro ⟨M, C, h⟩
  obtain ⟨i, f⟩ := markerBound M C
  exact Nat.lt_irrefl i (f identity i (h _ (marker_closed identity i)))

theorem noSK :
    ¬ ∃ (M : T) (C : Ctx), ∀ N : T, N.Closed false → Steps false M (C.plug N) :=
  noUniformGenerator false

theorem noSKI :
    ¬ ∃ (M : T) (C : Ctx), ∀ N : T, N.Closed true → Steps true M (C.plug N) :=
  noUniformGenerator true

/-- A fixed expression with any number of occurrences of the same hole. -/
inductive Pattern where
  | fixed (t : T)
  | hole
  | app (f a : Pattern)

def Pattern.usesHole : Pattern → Prop
  | .fixed _ => False
  | .hole => True
  | .app f a => f.usesHole ∨ a.usesHole

def Pattern.fill : Pattern → T → T
  | .fixed t, _ => t
  | .hole, n => n
  | .app f a, n => f.fill n ⬝ a.fill n

theorem Pattern.reduce (p : Pattern) {t u : T} (e : Red t u) : Red (p.fill t) (p.fill u) := by
  induction p with
  | fixed => exact .refl
  | hole => exact e
  | app _ _ f a => exact f.app a

/-- Contract all occurrences of the marker except one to K. -/
theorem Pattern.single {p : Pattern} (h : p.usesHole) :
    ∃ C : Ctx, ∀ i, Red (p.fill (marker i)) (C.plug (marker i)) := by
  induction p with
  | fixed => exact False.elim h
  | hole => exact ⟨.hole, fun _ => .refl⟩
  | app f a ihf iha =>
    rcases h with g | g
    · obtain ⟨C, e⟩ := ihf g
      exact ⟨.left C (a.fill T.K), fun i => (e i).app (a.reduce (.single .k))⟩
    · obtain ⟨C, e⟩ := iha g
      exact ⟨.right (f.fill T.K) C, fun i => (f.reduce (.single .k)).app (e i)⟩

theorem multiMarkerBound (M : T) {p : Pattern} (h : p.usesHole) :
    ∃ N, ∀ (identity : Bool) (i : Nat), Steps identity M (p.fill (marker i)) → i < N := by
  obtain ⟨C, e⟩ := Pattern.single h
  obtain ⟨N, f⟩ := markerBound M C
  exact ⟨N, fun _ i g => f true i (g.full.trans (e i))⟩

theorem noMultiGenerator (identity : Bool) :
    ¬ ∃ (M : T) (p : Pattern), p.usesHole ∧
      ∀ N : T, N.Closed identity → Steps identity M (p.fill N) := by
  rintro ⟨M, _, h, g⟩
  obtain ⟨i, f⟩ := multiMarkerBound M h
  exact Nat.lt_irrefl i (f identity i (g _ (marker_closed identity i)))

end WeakCL
