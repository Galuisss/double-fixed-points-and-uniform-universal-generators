import WeakCL.Comparison

/-!
# The finite control theorem

Use one path to fix the count by controlled conversion. Choose a second
path after fixing an early event. The second path loses that event before
a common later stopping event. This contradicts determinism of the count.
-/

namespace WeakCL

open T

/-- An observation with a common source M and a common representative r
    for the states obtained after contracting the marker. -/
private def Sample (B : List T) (d k : Nat) (M r : T) (i : Nat) :=
  ∃ u v, Red M u ∧ Red u v ∧ Focus (Tag B d i) k u ∧ Bridge B v r

variable {B D : List T} {d k i : Nat} {M r : T}

private theorem sample (p : Visible B d i M) (le : B ⊆ D)
    (f : ∀ t, Good B t → ∀ u ∈ B, Conv t u → Bridge D t u) :
    ∃ a ∈ centers B d, Sample D d a.1 M a.2 i := by
  obtain ⟨_, g, h⟩ := p
  obtain ⟨c, rfl, e, rfl⟩ := h.ctx
  obtain ⟨a, ha, eq, b⟩ := Ctx.center e f
  exact ⟨a, ha, _, _, g, (show Red (marker i) K from .single .k).plug c,
    eq.symm ▸ Ctx.focus (e.mono le) (Nat.le_refl _) i, b⟩

private theorem sampleBridge (p : Sample B d k M r i) : ∃ D, B ⊆ D ∧ Bridge D M r := by
  obtain ⟨_, _, g, h, _, b⟩ := p
  obtain ⟨D, e⟩ := Red.cover (g.trans h)
  exact ⟨B ++ D, List.subset_append_left ..,
    (e.bridge.mono (List.subset_append_right ..)).trans (b.mono (List.subset_append_left ..))⟩

private theorem contradiction (h : Lower d) (many : Large (Sample B d k M r)) : False := by
  have events : Large (fun i => Occurs (Hit (Tag B d i) k) M) := by
    apply h.events
    apply many.mono
    rintro i ⟨_, _, g, _, e, _⟩
    exact Occurs.focus ⟨_, .refl, e⟩ g (Tag.pull ..)

  -- The first path and its control D are fixed before choosing j.
  obtain ⟨_, _, first⟩ := many 0
  obtain ⟨D, le, base⟩ := sampleBridge first
  obtain ⟨J, rareJ⟩ := h.rare D
  obtain ⟨j, hj, ej⟩ := events J
  have hitJ : Occurs (Hit (Tag D d j) k) M :=
    ej.mono fun _ e => e.mono fun _ tag => tag.mono le
  obtain ⟨N, later⟩ := h.early B hitJ

  -- The second path goes through u. Its endpoint v is connected to M
  -- by a D-controlled conversion via the first path and r.
  obtain ⟨i, hi, u, v, g, f, focus, b⟩ := many N
  have same := base.trans (b.mono le).symm
  obtain ⟨E, a⟩ := g.cover
  obtain ⟨F, c⟩ := f.cover
  let L := D ++ (E ++ F)
  have dl : D ⊆ L := List.subset_append_left ..
  have el : E ⊆ L := List.subset_append_of_subset_right _ (List.subset_append_left ..)
  have fl : F ⊆ L := List.subset_append_of_subset_right _ (List.subset_append_right ..)

  -- Choose z last, so that it survives both paths and occurs after j.
  obtain ⟨Z, rareZ⟩ := h.rare L
  obtain ⟨W, early⟩ := later i hi L
  obtain ⟨z, hz, ez⟩ := events (max Z W)
  have hitZ : Occurs (Hit (Tag L d z) k) M :=
    ez.mono fun _ e => e.mono fun _ tag => tag.mono (le.trans dl)
  have stableZ := (rareZ z (by omega)).stable
  obtain ⟨n, count⟩ := Count.exists_of (Tag D d j) hitZ
  have fixed : Count k (Tag D d j) (Tag L d z) v n :=
    (Count.bridge same (Tag.pull ..) (Tag.pull ..)
      (rareJ j hj).stable (stableZ.shrink dl)).mp count
  obtain ⟨m, less, lt⟩ := (early z (by omega)).drop count (a.mono el) (c.mono fl) focus
    (Tag.pull ..) (Tag.pull ..) (Tag.pull ..) stableZ
  exact Nat.ne_of_lt lt (less.det fixed)

theorem finitePossible (B : List T) (d : Nat) : Bdd (Possible B d) := by
  induction d using Nat.strongRecOn generalizing B with
  | ind d ih =>
    have h : Lower d := ih
    apply Bdd.of_not_large
    intro many
    obtain ⟨D, M, p⟩ := h.fixSource many
    obtain ⟨E, le, f⟩ := representative D
    have l : Large (fun i => ∃ a ∈ centers D d, Sample E d a.1 M a.2 i) :=
      p.mono fun _ e => sample e le f
    obtain ⟨_, _, s⟩ := Large.pick (p := fun a : Nat × T => Sample E d a.1 M a.2) l
    exact contradiction h s

/-- At any fixed depth, a single bound works for all controlled sources
    and all controlled one-hole contexts. Terms may have free variables. -/
theorem finiteControl (B : List T) (d : Nat) :
    ∃ N, ∀ (M : T) (C : Ctx) (i : Nat), Good B M → Ctx.Good B C → C.depth = d →
      Red M (C.plug (marker i)) → i < N := by
  obtain ⟨N, f⟩ := finitePossible B d
  refine ⟨N, ?_⟩
  rintro M C i g h rfl e
  exact f i ⟨M, g, _, e, Ctx.spot h i⟩

/-- The bound can cover both bases and every depth up to d at once. -/
theorem finiteControlUpTo (B : List T) (d : Nat) :
    ∃ N, ∀ (identity : Bool) (M : T) (C : Ctx) (i : Nat),
      Good B M → Ctx.Good B C → C.depth ≤ d →
      Steps identity M (C.plug (marker i)) → i < N := by
  obtain ⟨N, f⟩ := Bdd.list (l := List.range (d + 1)) (p := Possible B)
    (fun n _ => finitePossible B n)
  exact ⟨N, fun _ M C i g h le e => f i
    ⟨C.depth, List.mem_range.mpr (Nat.lt_succ_of_le le), M, g, _, e.full, Ctx.spot h i⟩⟩

end WeakCL
