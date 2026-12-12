import WeakCL.Markers
import WeakCL.Replacement

/-!
# Finite exceptions

The induction hypothesis bounds every shallower observation. It bounds
the exceptions uniformly over all controlled terms, and bounds the tags
of each individual term, including terms outside the control.
-/

namespace WeakCL

def Bdd (P : Nat → Prop) := ∃ n, ∀ i, P i → i < n
def Large (P : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ P i

variable {P Q : Nat → Prop} {B D : List T} {d : Nat}

theorem Bdd.mono (h : Bdd P) (f : ∀ i, Q i → P i) : Bdd Q := by
  obtain ⟨n, g⟩ := h
  exact ⟨n, fun i e => g i (f i e)⟩

theorem Bdd.union (h : Bdd P) (e : Bdd Q) : Bdd (fun i => P i ∨ Q i) := by
  obtain ⟨n, p⟩ := h
  obtain ⟨m, q⟩ := e
  exact ⟨max n m, fun i g => g.elim (fun r => Nat.lt_of_lt_of_le (p i r) (Nat.le_max_left ..))
    (fun r => Nat.lt_of_lt_of_le (q i r) (Nat.le_max_right ..))⟩

theorem Bdd.unique (h : ∀ i j, P i → P j → i = j) : Bdd P := by
  by_cases e : ∃ i, P i
  · obtain ⟨i, g⟩ := e
    exact ⟨i + 1, fun j f => (h i j g f) ▸ Nat.lt_succ_self i⟩
  · exact ⟨0, fun i g => (e ⟨i, g⟩).elim⟩

theorem Bdd.list {α : Type} {l : List α} {p : α → Nat → Prop}
    (h : ∀ a ∈ l, Bdd (p a)) : Bdd (fun i => ∃ a ∈ l, p a i) := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp h
    apply (ha.union (ih hl)).mono
    rintro i ⟨x, hx, f⟩
    rcases List.mem_cons.mp hx with rfl | g
    · exact .inl f
    · exact .inr ⟨_, g, f⟩

theorem Large.mono (h : Large P) (f : ∀ i, P i → Q i) : Large Q := by
  intro n
  obtain ⟨i, hi, e⟩ := h n
  exact ⟨i, hi, f i e⟩

theorem Large.tail (h : Large P) (m : Nat) (f : ∀ i, m ≤ i → P i → Q i) : Large Q := by
  intro n
  obtain ⟨i, hi, e⟩ := h (max n m)
  exact ⟨i, Nat.le_trans (Nat.le_max_left ..) hi, f i (Nat.le_trans (Nat.le_max_right ..) hi) e⟩

theorem Large.not_bdd (h : Large P) (g : Bdd P) : False := by
  obtain ⟨n, p⟩ := g
  obtain ⟨i, hi, f⟩ := h n
  exact Nat.not_lt_of_ge hi (p i f)

theorem Bdd.of_not_large (h : ¬ Large P) : Bdd P := by
  obtain ⟨n, hn⟩ := Classical.not_forall.mp h
  exact ⟨n, fun i g => Nat.not_le.mp (fun le => hn ⟨i, le, g⟩)⟩

theorem Large.pick {α : Type} {l : List α} {p : α → Nat → Prop}
    (h : Large (fun i => ∃ a ∈ l, p a i)) : ∃ a ∈ l, Large (p a) := by
  apply Classical.byContradiction
  intro e
  exact h.not_bdd (Bdd.list fun a ha => .of_not_large fun g => e ⟨a, ha, g⟩)

/-- A controlled source reaches a marker at the given depth. -/
def Possible (B : List T) (d i : Nat) := ∃ t, Good B t ∧ Visible B d i t

/-- Induction hypothesis for all smaller depths and all controls. -/
def Lower (d : Nat) := ∀ n, n < d → ∀ B, Bdd (Possible B n)

namespace Lower

theorem rare (h : Lower d) (B : List T) : ∃ n, ∀ i, n ≤ i → Rare B d i := by
  have a : Bdd (fun i => ∃ t ∈ B, Conv t (payload i)) := by
    apply Bdd.list (p := fun t i => Conv t (payload i))
    exact fun _ _ => .unique fun _ _ e g => payload_unique (e.symm.trans g)
  have b : Bdd (fun i => ∃ n ∈ List.range d, Possible B n i) :=
    Bdd.list (p := Possible B) fun n hn => h n (List.mem_range.mp hn) B
  obtain ⟨N, f⟩ := a.union b
  refine ⟨N, fun i le t g e => Nat.not_lt_of_ge le (f i ?_)⟩
  rcases e with q | ⟨n, lt, r⟩
  · obtain ⟨u, hu, p⟩ := g.top
    exact .inl ⟨u, hu, p.symm.trans q⟩
  · exact .inr ⟨n, List.mem_range.mpr lt, t, g, r⟩

theorem tags (h : Lower d) (B : List T) (t : T) : Bdd (fun i => Tag B d i t) := by
  obtain ⟨D, g⟩ := Good.cover t
  obtain ⟨N, r⟩ := h.rare (B ++ D)
  exact ⟨N, fun i f => Nat.not_le.mp fun le =>
    r i le t (g.mono (List.subset_append_right ..)) (f.mono (List.subset_append_left ..))⟩

/-- The source can be fixed after enlarging the control once. -/
theorem fixSource (h : Lower d) (many : Large (Possible B d)) :
    ∃ D t, Large (fun i => Visible D d i t) := by
  obtain ⟨D, le, f⟩ := representative B
  obtain ⟨N, r⟩ := h.rare D
  have l : Large (fun i => ∃ t ∈ B, Visible D d i t) := by
    apply many.tail N
    rintro i hi ⟨t, g, e⟩
    obtain ⟨u, hu, p⟩ := g.top
    exact ⟨u, hu, (Visible.bridge (r _ hi) (f _ g _ hu p)).mp (e.mono le)⟩
  obtain ⟨t, _, q⟩ := Large.pick (p := fun t i => Visible D d i t) l
  exact ⟨D, t, q⟩

end Lower

end WeakCL
