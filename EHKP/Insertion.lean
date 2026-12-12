import EHKP.Open

namespace EHKP
open Statman Statman.Hole

/-- Compare one insertion of `ds` before a common suffix. We append δ to
the suffix to ensure that each event has a literal final observer. -/
structure Insertion where
  ds : List T
  tail : List T
  word : Word ds
  nonempty : ds ≠ []
  final : Word tail

namespace Insertion

def suffix (s : Insertion) := s.tail ++ [δ]

def copies (s : Insertion) : Nat → List T
  | 0 => []
  | k+1 => s.ds ++ s.copies k

def row (s : Insertion) (k : Nat) := s.copies k ++ s.suffix

def test (s : Insertion) (w : T) (k : Nat) := spine w (s.row k) ⬝ x

/-- The only cuts needed are those with argument words DᵏH. -/
def HasCut (s : Insertion) (t : T) (k : Nat) : Prop :=
  ∃ c as, Weak c ∧ Supply as (s.row k) ∧ t = spine c as ⬝ x

def Bounded (s : Insertion) (k : Nat) (t : T) := ∀ i, s.HasCut t i → i ≤ k

structure History (s : Insertion) (l : L) (n k : Nat) (u : L) : Prop where
  trace : LTrace l n u
  route : Route (s.Bounded k) l.erase n u.erase

def Peak (s : Insertion) (l : L) (N : Nat) :=
  ∃ n a r b k, s.History l n (k+1) a ∧ LH r a b ∧ N ≤ r ∧
    s.HasCut a.erase k ∧ s.Bounded (k+1) a.erase

variable {s : Insertion} {as bs us vs : List T} {a b t u v w : T}
  {i j k m n p q r : Nat} {l l' y z : L}

theorem suffix_word (s : Insertion) : Word s.suffix := s.final.last_delta

theorem suffix_ne (s : Insertion) : s.suffix ≠ [] := by simp [suffix]

theorem copies_word (s : Insertion) (k : Nat) : Word (s.copies k) := by
  induction k with
  | zero => exact Word.nil
  | succ _ ih => exact s.word.append ih

theorem copies_add (s : Insertion) (k : Nat) : s.copies (k+1) = s.copies k ++ s.ds := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    conv => lhs; rw [copies,ih,← List.append_assoc]
    rfl

theorem row_zero (s : Insertion) : s.row 0 = s.suffix := rfl

theorem row_succ (s : Insertion) (k : Nat) : s.row (k+1) = s.ds ++ s.row k := by
  unfold row
  rw [copies,List.append_assoc]

theorem row_word (s : Insertion) (k : Nat) : Word (s.row k) :=
  (s.copies_word k).append s.suffix_word

theorem row_ne (s : Insertion) (k : Nat) : s.row k ≠ [] := by
  simp [row,suffix]

theorem row_increasing (s : Insertion) {i k : Nat} (h : i < k) :
    (s.row i).length < (s.row k).length := by
  have ne := List.length_pos_iff.mpr s.nonempty
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [row_succ,List.length_append]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl|e
    · omega
    · have := ih e
      omega

theorem row_compare (s : Insertion) (h : (s.row i).length ≤ (s.row k).length) : i ≤ k :=
  Nat.le_of_not_gt fun e => Nat.not_lt_of_ge h (s.row_increasing e)

theorem positive (s : Insertion) (h : Weak w) (k : Nat) : Positive (s.test w k) := by
  unfold test row suffix
  rw [← List.append_assoc,spine_snoc]
  exact (((s.copies_word k).append s.final).weak h).positive

theorem test_zero (s : Insertion) (w : T) : s.test w 0 = spine w s.suffix ⬝ x := rfl

theorem test_one (s : Insertion) (w : T) :
    s.test w 1 = spine w (s.ds ++ s.suffix) ⬝ x := by
  rw [test,row_succ,row_zero]

theorem HasCut.transport (h : s.HasCut t k) (e : Agr t (u ⬝ x)) (c : u.Closed) :
    s.HasCut (u ⬝ x) k := by
  obtain ⟨z,as,w,d,rfl⟩ := h
  cases e with
  | app f _ =>
    obtain ⟨v,vs,rfl,g,cv,sv⟩ := supply_transport f c d
    exact ⟨_,_,w.eqv g.eqv cv,sv,rfl⟩

theorem HasCut.bound (h : s.HasCut (t.sub (fill a)) k) (ca : a.Closed)
    (sc : t.Scoped 2) (hh : ∃ u, H t u)
    (path : Path q vs 0) (ho : t ≋ query 1 vs p) : (s.row k).length ≤ vs.length := by
  obtain ⟨c,as,w,d,e⟩ := h
  exact open_bound ca sc hh path ho w d (s.row_word k) e

theorem History.head (h : s.History l n k y) (e : LH r y z) (g : s.Bounded k y.erase) :
    s.History l n k z :=
  ⟨h.trace.head e,h.route.append (.head e.erase g .init)⟩

theorem History.mono (h : s.History l n k y) (e : k ≤ m) : s.History l n m y :=
  ⟨h.trace,h.route.mono fun _ g i f => Nat.le_trans (g i f) e⟩

theorem History.emit (h : s.History l n k (.app p (.var j 0) y)) :
    s.History l (n+1) k y := ⟨h.trace.emit,h.route.append (.emit .init)⟩

theorem History.prior (h : s.History l n k y)
    (g : LTrace l i z) (e : LH r z l') (f : s.HasCut z.erase m) (lt : i < n) :
    m ≤ k := h.route.prior g.erase.route e.erase lt m f

end Insertion
end EHKP
