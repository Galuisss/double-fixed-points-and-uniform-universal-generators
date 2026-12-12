import Uniform.Generator

/-! A single initial redex and recurrence under arbitrary β-reductions. -/

namespace Uniform

open Statman T

/-- Number of root redexes contributed by applying this operator. -/
def atRoot : T → Nat
  | .lam _ => 1
  | .var _ => 0
  | .app _ _ => 0

/-- Number of β-redex occurrences, including those under binders. -/
def redexes : T → Nat
  | .var _ => 0
  | .lam b => redexes b
  | .app p q => redexes p + redexes q + atRoot p

variable {p q r : T}

private theorem par_zero (h : Par p q) (d : redexes p = 0) : p = q := by
  induction h with
  | var => rfl
  | lam _ ih => rw [ih d]
  | app _ _ hp hq =>
    simp only [redexes, Nat.add_eq_zero_iff] at d
    rw [hp d.1.1, hq d.1.2]
  | beta => cases d

private theorem dev_zero (d : redexes p = 0) : p.dev = p :=
  (par_zero (Par.refl p).triangle d).symm

private theorem head_pos (h : H p q) : 0 < redexes p := by
  induction h with
  | root => exact Nat.succ_pos _
  | left _ ih =>
    rw [redexes, Nat.add_assoc]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

/-- With just one redex the first head step is a complete development. -/
theorem dev_one (h : H p q) (d : redexes p = 1) : p.dev = q := by
  induction h with
  | @root b u =>
    have dz := Nat.add_eq_zero_iff.mp (Nat.succ.inj (show redexes b + redexes u + 1 = 1 from d))
    change b.dev.inst u.dev = _
    rw [dev_zero dz.1, dev_zero dz.2]
  | @left t t' u e ih =>
    rw [redexes, Nat.add_assoc] at d
    have hp : redexes t = 1 := Nat.le_antisymm (d ▸ Nat.le_add_right _ _) (head_pos e)
    rw [hp] at d
    have dz := Nat.add_eq_zero_iff.mp (Nat.add_left_cancel (n := 1) (k := 0) d)
    have ht := ih hp
    have hu := dev_zero dz.1
    cases t with
    | var => cases e
    | lam => cases e
    | app a b =>
      change (a ⬝ b).dev ⬝ u.dev = _
      rw [ht, hu]

private theorem after_first (h : Hs p q) (ne : p ≠ q) (d : redexes p = 1) :
    Red p.dev q := by
  cases h with
  | refl => contradiction
  | step e t => rw [dev_one e d]; exact Hs.red t

/-- Project the next parallel step along a return path. The resulting
    parallel reduct of p always develops to p.dev by the triangle property. -/
theorem recurrent_of_dev (d : Red p.dev p) (back : Red q p) (fwd : Red q r) :
    Red r p := by
  induction fwd with
  | refl => exact back
  | step e _ ih =>
    obtain ⟨t, ht, hp⟩ := back.strip e
    exact ih (ht.trans (hp.triangle.red.trans d))

namespace Cycle

variable (e : SK)

@[local simp] private theorem atRoot_var (i : Nat) : atRoot (var i) = 0 := rfl
@[local simp] private theorem atRoot_app (p q : T) : atRoot (p ⬝ q) = 0 := rfl

private theorem plug_count (i j : Nat) :
    redexes (e.plug (var i) (var j)) = 0 ∧ atRoot (e.plug (var i) (var j)) = 0 := by
  induction e with
  | s | k => exact ⟨rfl, rfl⟩
  | app p q hp hq => simp [SK.plug, redexes, hp, hq]

theorem G_normal : redexes (G e) = 0 := by
  simp [G, gBody, Z, redexes, plug_count e 5 4]

theorem one_count : redexes (one e) = 1 := by
  have h : atRoot (G e) = 1 := rfl
  simp [one, stem, S, K, J, Z, redexes, h, G_normal]

theorem one_dev : Red (one e).dev (one e) := by
  have d := after_first (unfold_one e) (by intro he; cases he) (one_count e)
  exact d.trans ((enter_stage e).trans (stage_reset e 0))

theorem recurrent_one (h : Red (one e) p) : Red p (one e) :=
  recurrent_of_dev (one_dev e) .refl h

theorem recurrent_stage (i : Nat) (h : Red (stage e i) p) : Red p (stage e i) :=
  (recurrent_of_dev (one_dev e) (stage_reset e i) h).trans
    ((restart e).trans (reach e i))

end Cycle

end Uniform
