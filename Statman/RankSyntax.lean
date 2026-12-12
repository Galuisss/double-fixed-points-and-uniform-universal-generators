import Statman.Rank

namespace Statman

namespace L

@[simp] theorem ext_zero (u : L) (s : Nat → L) : ext u s 0 = u := rfl
@[simp] theorem ext_succ (u : L) (s : Nat → L) (i : Nat) : ext u s (i+1) = s i := rfl
@[simp] theorem up_zero (s : Nat → L) : up s 0 = .var 0 0 := rfl
@[simp] theorem up_succ (s : Nat → L) (i : Nat) : up s (i+1) = (s i).ren Nat.succ := rfl
@[simp] theorem ren_var (r i : Nat) (f : Nat → Nat) :
    (var r i).ren f = .var r (f i) := rfl
@[simp] theorem ren_lam (r : Nat) (b : L) (f : Nat → Nat) :
    (lam r b).ren f = .lam r (b.ren (upRen f)) := rfl
@[simp] theorem ren_app (r : Nat) (p q : L) (f : Nat → Nat) :
    (app r p q).ren f = .app r (p.ren f) (q.ren f) := rfl
@[simp] theorem sub_var (r i : Nat) (s : Nat → L) :
    (var r i).sub s = (s i).bump r := rfl
@[simp] theorem sub_lam (r : Nat) (b : L) (s : Nat → L) :
    (lam r b).sub s = .lam r (b.sub (up s)) := rfl
@[simp] theorem sub_app (r : Nat) (p q : L) (s : Nat → L) :
    (app r p q).sub s = .app r (p.sub s) (q.sub s) := rfl

@[simp] theorem ren_id (t : L) : t.ren id = t := by
  have h : upRen id = id := by funext i; cases i <;> rfl
  induction t <;> simp_all

@[simp] theorem sub_id (t : L) : t.sub (.var 0) = t := by
  have h : up (.var 0) = var 0 := by funext i; cases i <;> rfl
  induction t <;> simp_all [bump]

theorem ren_ren (t : L) (f g : Nat → Nat) :
    (t.ren f).ren g = t.ren (fun i => g (f i)) := by
  induction t generalizing f g with
  | var => rfl
  | lam r b ih =>
    simp only [ren_lam, ih]
    congr 2
    funext i
    cases i <;> rfl
  | app r p a ih₁ ih₂ => simp [ih₁, ih₂]

theorem sub_ren (t : L) (f : Nat → Nat) (s : Nat → L) :
    (t.ren f).sub s = t.sub (fun i => s (f i)) := by
  induction t generalizing s f with
  | var => rfl
  | lam r b ih =>
    simp only [ren_lam, sub_lam, ih]
    congr 2
    funext i
    cases i <;> rfl
  | app r p a ih₁ ih₂ => simp [ih₁, ih₂]

theorem ren_sub (t : L) (s : Nat → L) (f : Nat → Nat) :
    (t.sub s).ren f = t.sub (fun i => (s i).ren f) := by
  induction t generalizing s f with
  | var => simp
  | lam r b ih =>
    simp only [sub_lam, ren_lam, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [up_succ, ren_ren]; rfl
  | app r p a ih₁ ih₂ => simp [ih₁, ih₂]

theorem sub_sub (t : L) (s d : Nat → L) :
    (t.sub s).sub d = t.sub (fun i => (s i).sub d) := by
  induction t generalizing s d with
  | var => simp
  | lam r b ih =>
    simp only [sub_lam, ih]
    congr 2
    funext i
    cases i with
    | zero => simp
    | succ i => simp only [up_succ, sub_ren, ren_sub]
  | app r p a ih₁ ih₂ => simp [ih₁, ih₂]

theorem ren_inst (b u : L) (f : Nat → Nat) :
    (b.inst u).ren f = (b.ren (upRen f)).inst (u.ren f) := by
  simp only [inst, ren_sub, sub_ren]
  congr 1
  funext i
  cases i <;> rfl

@[simp] theorem inst_ren_succ (t u : L) : (t.ren Nat.succ).inst u = t := by
  rw [inst, sub_ren]
  exact sub_id t

theorem sub_inst (b u : L) (s : Nat → L) :
    (b.inst u).sub s = (b.sub (up s)).inst (u.sub s) := by
  simp only [inst, sub_sub]
  congr 1
  funext i
  cases i with
  | zero => simp
  | succ i =>
    simp only [ext_succ, up_succ, sub_var, bump_zero]
    exact (inst_ren_succ ..).symm

theorem ren_fire (p r : Nat) (b u : L) (f : Nat → Nat) :
    (fire p r b u).ren f = fire p r (b.ren (upRen f)) (u.ren f) := by
  simp [fire, ren_inst]

theorem sub_fire (p r : Nat) (b u : L) (s : Nat → L) :
    (fire p r b u).sub s = fire p r (b.sub (up s)) (u.sub s) := by
  simp [fire, sub_inst]

theorem bump_fire (p r : Nat) (b u : L) (m : Nat) :
    (fire p r b u).bump m = fire (max m p) r b u := by
  simp [fire, Nat.max_assoc]

end L

namespace LH

variable {r : Nat} {u v : L}

theorem ren (h : LH r u v) (f : Nat → Nat) : LH r (u.ren f) (v.ren f) := by
  induction h with
  | root => rw [L.ren_fire]; exact .root
  | left _ ih => exact .left ih

theorem sub (h : LH r u v) (s : Nat → L) : LH r (u.sub s) (v.sub s) := by
  induction h with
  | root => rw [L.sub_fire]; exact .root
  | left _ ih => exact .left ih

theorem bump (h : LH r u v) (k : Nat) : LH r (u.bump k) (v.bump k) := by
  induction h with
  | root => rw [L.bump_fire]; exact .root
  | left h _ => exact .left h

theorem ren_inv (f : Nat → Nat) (h : LH r (u.ren f) v) :
    ∃ w, LH r u w ∧ v = w.ren f := by
  induction u generalizing v with
  | var => cases h
  | lam => cases h
  | app p a b ih _ =>
    cases a <;> cases h
    case root => exact ⟨_, .root, (L.ren_fire ..).symm⟩
    all_goals
      rename_i h
      obtain ⟨w, e, rfl⟩ := ih h
      exact ⟨_, .left e, rfl⟩

theorem bump_inv (k : Nat) (h : LH r (u.bump k) v) :
    ∃ w, LH r u w ∧ v = w.bump k := by
  cases u with
  | var => cases h
  | lam => cases h
  | app p a b =>
    cases h with
    | root => exact ⟨_, .root, (L.bump_fire ..).symm⟩
    | left h => exact ⟨_, .left h, rfl⟩

theorem det {s : Nat} {w : L} (h : LH r u v) (g : LH s u w) :
    r = s ∧ v = w := by
  induction h generalizing s w with
  | root =>
    cases g with
    | root => exact ⟨rfl, rfl⟩
    | left h => cases h
  | left h ih =>
    cases g with
    | root => cases h
    | left g =>
      obtain ⟨rfl, rfl⟩ := ih g
      exact ⟨rfl, rfl⟩

end LH

theorem H.label {t : L} {u : T} (h : H t.erase u) :
    ∃ r v, LH r t v ∧ v.erase = u := by
  induction t generalizing u with
  | var => cases h
  | lam => cases h
  | app p a b ih _ =>
    cases a <;> cases h
    case root => exact ⟨_, _, .root, L.erase_fire ..⟩
    all_goals
      rename_i h
      obtain ⟨r, w, e, rfl⟩ := ih h
      exact ⟨_, _, .left e, rfl⟩

end Statman
