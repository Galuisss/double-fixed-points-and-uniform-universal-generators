import WeakCL.Control

/-!
# Uniform finite replacement

Only finitely many conversions are needed to replace an arbitrary controlled
term by a representative. For an atom, uniqueness of normal forms also
handles an infinite supply of variables.
-/

namespace WeakCL

open T

variable {B D : List T} {a b t u : T}

private theorem collect {α : Type} (l : List α) {F : List T → α → Prop}
    (mono : ∀ ⦃B D⦄, B ⊆ D → ∀ x, F B x → F D x)
    (h : ∀ x, ∃ B, F B x) : ∃ D, ∀ x ∈ l, F D x := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons x l ih =>
    obtain ⟨B, g⟩ := h x
    obtain ⟨D, k⟩ := ih
    exact ⟨B ++ D, List.forall_mem_cons.mpr ⟨mono (List.subset_append_left ..) _ g,
      fun y hy => mono (List.subset_append_right ..) _ (k y hy)⟩⟩

private theorem normalCover (t : T) : ∃ D, ∀ u, Normal u → Conv u t → Bridge D u t := by
  by_cases h : ∃ u, Normal u ∧ Conv u t
  · obtain ⟨u, hu, g⟩ := h
    obtain ⟨D, e⟩ := g.cover
    refine ⟨D, fun v hv f => ?_⟩
    rw [(f.trans g.symm).normal hv hu]
    exact e
  · exact ⟨[], fun u p e => (h ⟨u, p, e⟩).elim⟩

private def roots (B : List T) := B.flatMap fun a => B.map (app a)

private def Replaces (B D : List T) (t : T) :=
  (∀ u, Normal u → Conv u t → Bridge D u t) ∧
  (∀ u ∈ roots B, Conv u t → Bridge D u t)

private theorem replaceCover (B : List T) (t : T) : ∃ D, Replaces B D t := by
  obtain ⟨D, h⟩ := normalCover t
  have he : ∃ E, ∀ u ∈ roots B, Conv u t → Bridge E u t := by
    apply collect (roots B) (F := fun E u => Conv u t → Bridge E u t)
    · exact fun _ _ le _ e g => (e g).mono le
    · intro u
      by_cases g : Conv u t
      · obtain ⟨E, k⟩ := g.cover
        exact ⟨E, fun _ => k⟩
      · exact ⟨[], fun f => (g f).elim⟩
  obtain ⟨E, k⟩ := he
  exact ⟨D ++ E, fun u p e => (h u p e).mono (List.subset_append_left ..),
    fun u p e => (k u p e).mono (List.subset_append_right ..)⟩

/-- Any controlled term can be converted to any matching member of the
    list, using a single enlarged control for all choices. -/
theorem representative (B : List T) :
    ∃ D, B ⊆ D ∧ ∀ t, Good B t → ∀ u ∈ B, Conv t u → Bridge D t u := by
  obtain ⟨E, h⟩ := collect B (F := Replaces B)
    (fun _ _ le _ g => ⟨fun v p e => (g.1 v p e).mono le,
      fun v p e => (g.2 v p e).mono le⟩) (replaceCover B)
  refine ⟨B ++ E, List.subset_append_left .., ?_⟩
  intro t g u hu e
  apply Bridge.mono _ (List.subset_append_right B E)
  induction t generalizing u with
  | app a b f x =>
    obtain ⟨p, hp, eqp⟩ := g.fn.top
    obtain ⟨q, hq, eqq⟩ := g.arg.top
    have hm : p ⬝ q ∈ roots B := List.mem_flatMap.mpr
      ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
    exact ((f g.fn _ hp eqp).app (x g.arg _ hq eqq)).trans
      ((h _ hu).2 _ hm ((eqp.app eqq).symm.trans e))
  | _ => exact (h _ hu).1 _ (by intro _ d; cases d) e

/-- Finite replacement for any convertible pair. -/
theorem finiteReplacement (B : List T) :
    ∃ D, B ⊆ D ∧ ∀ t u, Good B t → Good B u → Conv t u → Bridge D t u := by
  obtain ⟨D, le, f⟩ := representative B
  refine ⟨D, le, fun t u ht hu e => ?_⟩
  obtain ⟨x, hx, g⟩ := hu.top
  exact (f _ ht _ hx (e.trans g)).trans (f _ hu _ hx g).symm

/-- Number of initial left edges on the path from the root to the hole. -/
def Ctx.trailing : Ctx → Nat
  | .hole | .right .. => 0
  | .left p _ => p.trailing + 1

/-- Finite list of candidate pairs after contracting a marker to K. -/
def centers (B : List T) : Nat → List (Nat × T)
  | 0 => [(0, K)]
  | n + 1 => (centers B n).flatMap fun (k, u) =>
    (B.map fun a => (k + 1, u ⬝ a)) ++ (B.map fun a => (0, a ⬝ u))

theorem Ctx.center {p : Ctx} (h : Ctx.Good B p)
    (f : ∀ t, WeakCL.Good B t → ∀ u ∈ B, Conv t u → Bridge D t u) :
    ∃ r ∈ centers B p.depth, r.1 = p.trailing ∧ Bridge D (p.plug K) r.2 := by
  induction p with
  | hole => exact ⟨_, List.mem_singleton_self _, rfl, .refl⟩
  | left p a ih =>
    obtain ⟨⟨k, u⟩, hu, hk, e⟩ := ih h.1
    obtain ⟨x, hx, g⟩ := h.2.top
    refine ⟨(k + 1, u ⬝ x), ?_, congrArg Nat.succ hk, e.app (f _ h.2 _ hx g)⟩
    exact List.mem_flatMap.mpr ⟨(k, u), hu, List.mem_append_left _ (List.mem_map.mpr ⟨_, hx, rfl⟩)⟩
  | right a p ih =>
    obtain ⟨⟨k, u⟩, hu, _, e⟩ := ih h.1
    obtain ⟨x, hx, g⟩ := h.2.top
    refine ⟨(0, x ⬝ u), ?_, rfl, (f _ h.2 _ hx g).app e⟩
    exact List.mem_flatMap.mpr ⟨(k, u), hu, List.mem_append_right _ (List.mem_map.mpr ⟨_, hx, rfl⟩)⟩

end WeakCL
