import EHKP.Insertion

namespace EHKP
open Statman Statman.Hole

variable {l u v d : L} {as bs : Stack} {a b t : T} {i j k m n p q r : Nat}

theorem sub_stack_closed (u : L) (s : Nat → L) (h : ∀ t ∈ args as, t.Closed) :
    (stack u as).sub s = stack (u.sub s) as := by
  induction as generalizing u with
  | nil => rfl
  | cons z as ih =>
    obtain ⟨i,v⟩ := z
    rw [stack,stack,ih _ (fun t e => h t (List.mem_cons_of_mem _ e)),L.sub_app,
      L.sub_fixed (u := v) (h _ (List.mem_cons_self ..))]

/-- Reserve slot 0 for the observer and slot 1 for the suspended term. -/
def restore (v : L) := L.ext (.var 0 0) (L.ext v (L.var 0))

theorem erase_restore (u v : L) :
    (u.sub (restore v)).erase = u.erase.sub (fill v.erase) := by
  rw [L.erase_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem restore_frame (hd : d.erase.Closed) (ds : ∀ t ∈ args as, t.Closed) :
    (frame i j (.app r d (.var 0 1)) as).sub (restore v) =
      frame i j (.app r d v) as := by
  rw [frame,L.sub_app,sub_stack_closed _ _ ds,L.sub_app,L.sub_fixed hd]
  simp only [frame,restore,L.sub_var,L.ext_zero,L.ext_succ,L.bump_zero]
  simp [L.bump]

theorem scoped_frame (hd : d.erase.Closed) (ds : ∀ t ∈ args as, t.Closed) :
    (frame i j (.app r d (.var 0 1)) as).erase.Scoped 2 := by
  rw [erase_frame]
  exact ⟨scoped_spine (t := d.erase ⬝ .var 1) ⟨hd.scoped _,by simp [T.Scoped]⟩
    (fun _ e => (ds _ e).scoped _),by simp [x,T.Scoped]⟩

def placed (v : L) (as : Stack) : Stack := as.map fun z => (z.1,z.2.sub (restore v))

theorem stack_restore (u v : L) (as : Stack) :
    (stack u as).sub (restore v) = stack (u.sub (restore v)) (placed v as) := by
  induction as generalizing u with
  | nil => rfl
  | cons z as ih => exact ih (.app z.1 u z.2)

theorem placed_args (v : L) (as : Stack) :
    args (placed v as) = (args as).map (T.sub (fill v.erase)) := by
  simp only [args,placed,List.map_map,Function.comp_def,erase_restore]

theorem slot_zero (v : L) (i : Nat) : (L.var i 0).sub (restore v) = .var i 0 := by
  simp [restore,L.bump]

theorem closed_app_step (h : a.Closed) (b : T) : ∃ v, H (a ⬝ b) v := by
  rcases h_or_var_or_lam a with ⟨u,e⟩ | ⟨i,l,rfl⟩ | ⟨u,rfl⟩
  · exact ⟨_,e.left⟩
  · exact (Nat.not_lt_zero i (sub_spine_closed h).1).elim
  · exact ⟨_,.root⟩

theorem plug_step (o : Obs t) (s : t.Scoped 1) (c : a.Closed) :
    ∃ v, H (plug t a) v := by
  obtain ⟨u,v,rfl⟩ := o.app_src
  exact closed_app_step (a := plug u a) (T.Scoped.sub s.1 (by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact c)) _

theorem restore_closed (hd : d.erase.Closed) (ds : ∀ t ∈ args as, t.Closed) :
    (frame i j (.app r d (.var 0 1)) as).erase.sub (fill a) =
      (frame i j (.app r d a.zero) as).erase := by
  rw [← a.erase_zero,← erase_restore,restore_frame hd ds]
  simp [erase_frame,L.erase]

end EHKP
