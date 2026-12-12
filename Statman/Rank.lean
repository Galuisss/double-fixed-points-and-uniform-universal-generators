import Statman.Trace

namespace Statman

/-- A label at a node is a nesting depth. -/
inductive L where
  | var (r i : Nat)
  | lam (r : Nat) (b : L)
  | app (r : Nat) (f a : L)
deriving DecidableEq, Repr

def L.erase : L → T
  | .var _ i => .var i
  | .lam _ b => .lam b.erase
  | .app _ f a => f.erase ⬝ a.erase

def T.zero : T → L
  | .var i => .var 0 i
  | .lam b => .lam 0 b.zero
  | .app f a => .app 0 f.zero a.zero

def L.bump (n : Nat) : L → L
  | .var r i => .var (max n r) i
  | .lam r b => .lam (max n r) b
  | .app r f a => .app (max n r) f a

def L.ren (f : Nat → Nat) : L → L
  | .var r i => .var r (f i)
  | .lam r b => .lam r (b.ren (upRen f))
  | .app r p q => .app r (p.ren f) (q.ren f)

def L.ext (u : L) (s : Nat → L) : Nat → L
  | 0 => u
  | n+1 => s n

def L.up (s : Nat → L) : Nat → L := L.ext (.var 0 0) (fun i => (s i).ren Nat.succ)

def L.sub (s : Nat → L) : L → L
  | .var r i => (s i).bump r
  | .lam r b => .lam r (b.sub (L.up s))
  | .app r p q => .app r (p.sub s) (q.sub s)

def L.inst (b u : L) := b.sub (L.ext u (L.var 0))

def L.fire (p r : Nat) (b u : L) := (b.inst (u.bump (r+1))).bump (max p (r+1))

inductive LH (r : Nat) : L → L → Prop
  | root {p b u} : LH r (.app p (.lam r b) u) (L.fire p r b u)
  | left {p f g a} : LH r f g → LH r (.app p f a) (.app p g a)

inductive LTrace (t : L) : Nat → L → Prop
  | init : LTrace t 0 t
  | head {n a r b} : LTrace t n a → LH r a b → LTrace t n b
  | emit {n p r a} : LTrace t n (.app p (.var r 0) a) → LTrace t (n+1) a

inductive Drop (N : Nat) : L → L → Prop
  | head {r u v} : LH r u v → r < N → Drop N u v
  | left {p u v k} : Drop N (.app p u v) (u.bump k)
  | right {p u v k} : Drop N (.app p u v) (v.bump k)
  | body {p b k} : Drop N (.lam p b) (b.bump k)

def Safe (N : Nat) (t : L) : Prop := Acc (fun v u => Drop N u v) t

@[simp] theorem T.erase_zero (t : T) : t.zero.erase = t := by
  induction t <;> simp_all [T.zero, L.erase]

namespace L

@[simp] theorem bump_zero (u : L) : u.bump 0 = u := by cases u <;> simp [bump]

@[simp] theorem bump_bump (u : L) (m n : Nat) :
    (u.bump n).bump m = u.bump (max m n) := by
  cases u <;> simp [bump, Nat.max_assoc]

@[simp] theorem erase_bump (u : L) (n : Nat) : (u.bump n).erase = u.erase := by
  cases u <;> rfl

@[simp] theorem ren_bump (u : L) (f : Nat → Nat) (n : Nat) :
    (u.bump n).ren f = (u.ren f).bump n := by
  cases u <;> rfl

@[simp] theorem sub_bump (u : L) (s : Nat → L) (n : Nat) :
    (u.bump n).sub s = (u.sub s).bump n := by
  cases u
  · exact (bump_bump ..).symm
  · rfl
  · rfl

@[simp] theorem erase_ren (u : L) (f : Nat → Nat) :
    (u.ren f).erase = u.erase.ren f := by
  induction u generalizing f <;> simp_all [ren, erase, T.ren]

@[simp] theorem erase_sub (u : L) (s : Nat → L) :
    (u.sub s).erase = u.erase.sub (fun i => (s i).erase) := by
  induction u generalizing s with
  | var => simp [sub, erase, T.sub]
  | lam r b ih =>
    simp only [sub, erase, T.sub, ih]
    congr 2
    funext i
    cases i <;> simp [up, ext, Statman.up, Statman.ext, erase]
  | app r f a ih₁ ih₂ => simp [sub, erase, T.sub, ih₁, ih₂]

@[simp] theorem erase_inst (b u : L) : (b.inst u).erase = b.erase.inst u.erase := by
  simp only [inst, erase_sub, T.inst]
  congr 1
  funext i
  cases i <;> rfl

@[simp] theorem erase_fire (p r : Nat) (b u : L) :
    (fire p r b u).erase = b.erase.inst u.erase := by simp [fire]

end L

theorem LH.erase {r : Nat} {u v : L} (h : LH r u v) : H u.erase v.erase := by
  induction h with
  | root => simp only [L.erase, L.erase_fire]; exact .root
  | left _ ih => exact .left ih

theorem LTrace.erase {t a : L} {n : Nat} (h : LTrace t n a) : Trace t.erase n a.erase := by
  induction h with
  | init => exact .init
  | head _ e ih => exact .head ih e.erase
  | emit _ ih => exact .emit ih

end Statman
