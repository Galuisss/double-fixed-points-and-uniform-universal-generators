import EHKP.Width
import EHKP.Slots

namespace EHKP
open Statman Statman.Hole

/-- Forward labelled paths with a check at each head event. -/
inductive Travel (G : T → Prop) : L → Nat → L → Prop
  | init {t} : Travel G t 0 t
  | head {a b c : L} {n r : Nat} :
      LH r a b → G a.erase → Travel G b n c → Travel G a n c
  | emit {p j n : Nat} {t u : L} :
      Travel G t n u → Travel G (.app p (.var j 0) t) (n+1) u

variable {l u v d t w z : L} {a b f g : T} {ts : List T} {as : Stack}
  {i j k m n p q r : Nat} {G F : T → Prop}

theorem Travel.trace (e : LTrace l m t) (h : Travel G t n u) : LTrace l (m+n) u := by
  induction h generalizing m with
  | init => exact e
  | head f _ _ ih => exact ih (e.head f)
  | emit _ ih => simpa [Nat.succ_add,Nat.add_assoc] using ih e.emit

theorem Travel.append (h : Travel G t m u) (e : Travel G u n v) :
    Travel G t (m+n) v := by
  induction h with
  | init => simpa using e
  | head f hg _ ih => exact .head f hg (ih e)
  | emit _ ih => rw [Nat.succ_add]; exact .emit (ih e)

theorem travel_of_trace (h : LTrace t n u) : Travel (fun _ => True) t n u := by
  induction h with
  | init => exact .init
  | head _ e ih => exact ih.append (.head e trivial .init)
  | emit _ ih => exact ih.append (.emit .init)

/-- An event reached from the same starting point lies inside this segment
or is reached from its endpoint. -/
theorem Travel.locate (h : Travel G t m u) (e : Travel F t n v) (step : LH r v w) :
    G v.erase ∨ ∃ k, n = m+k ∧ Travel F u k v := by
  induction h generalizing n with
  | init => exact .inr ⟨_,by simp,e⟩
  | head f hg _ ih =>
    cases e with
    | init => exact .inl hg
    | head g _ e => cases (f.det g).2; exact ih e
    | emit => exact f.erase.not_x.elim
  | emit _ ih =>
    cases e with
    | init => exact step.erase.not_x.elim
    | head g => exact g.erase.not_x.elim
    | emit e =>
      rcases ih e with h|⟨k,rfl,g⟩
      · exact .inl h
      · exact .inr ⟨k,by omega,g⟩

theorem zero_spine (a : T) (ts : List T) :
    (spine a ts).zero = stack a.zero (ts.map (fun b => (0,b.zero))) := by
  induction ts generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih _

def insert (a : T) (u : L) := u.sub (L.ext a.zero (L.var 0))

@[simp] theorem erase_insert (a : T) (u : L) : (insert a u).erase = plug u.erase a := by
  rw [insert,L.erase_sub,plug]
  congr 1
  funext i
  cases i with
  | zero => exact T.erase_zero _
  | succ => rfl

/-- Specialization with the same labels on the generic program. Only its
outermost label may be raised by a previous transfer. -/
def Replay (a : T) (ts : List T) (u v : L) : Prop :=
  ∃ i j k as, args as = ts ∧ v = frame i j ((insert a u).bump k) as

theorem Replay.erase (h : Replay a ts u v) :
    v.erase = spine (plug u.erase a) ts ⬝ x := by
  obtain ⟨_,_,_,_,rfl,rfl⟩ := h
  simp [erase_frame]

theorem Replay.start (c : b.Closed) (a : T) (ts : List T) :
    Replay a ts (b ⬝ x).zero (spine b (a :: ts) ⬝ x).zero := by
  refine ⟨0,0,0,ts.map (fun t => (0,t.zero)),?_,?_⟩
  · simp [args,Function.comp_def]
  · have e : b.zero.erase.Closed := by simpa
    rw [T.zero,spine,zero_spine,frame,L.bump_zero]
    simp only [insert,T.zero,L.sub_app,L.sub_fixed e,x,L.sub_var,L.ext_zero,L.bump_zero]

theorem Replay.head (h : Replay a ts u v) (e : LH r u w) :
    ∃ z, LH r v z ∧ Replay a ts w z := by
  obtain ⟨i,j,k,as,eq,rfl⟩ := h
  have f : LH r (insert a u) (insert a w) := e.sub _
  exact ⟨_,((f.bump k).stack as).left,i,j,k,as,eq,rfl⟩

/-- A transfer event with the recursive argument frozen. -/
def Transit (a : T) (ts : List T) (t : T) : Prop :=
  (width t < ts.length+2 ∨ ∃ b, t = spine (a ⬝ b) ts ⬝ x) ∧
    ∃ u b, b.Closed ∧ u.Scoped 2 ∧ (∃ v, H u v) ∧
      u ≋ query 1 ts 1 ∧ t = u.sub (fill b)

theorem width_sub (h : H f g) (s : Nat → T) : width (f.sub s) = width f := by
  induction h with
  | root => rfl
  | left _ ih => simp [width,ih]

private theorem transit_of_open (c : ∀ t ∈ ts, t.Closed)
    (ca : a.Closed) (cb : b.Closed) (sc : f.Scoped 2) (hh : H f g)
    (e : width f < ts.length+2 ∨ f = spine (a ⬝ .var 1) ts ⬝ x)
    (res : f ≋ query 1 ts 1) : Transit a ts (f.sub (fill b)) := by
  refine ⟨?_,f,b,cb,sc,⟨_,hh⟩,res,rfl⟩
  rcases e with le|rfl
  · exact .inl (by rw [width_sub hh]; exact le)
  · refine .inr ⟨b,?_⟩
    rw [T.sub_app,closed_spine_sub _ c,T.sub_app,ca.sub]
    rfl

private theorem resume (c : ∀ t ∈ ts, t.Closed) (a : T) (v : L)
    (h : u.erase = query 1 ts 1) :
    ∃ p j z, u.sub (restore (insert a v)) = L.app p (.var j 0) z ∧ Replay a ts v z := by
  change u.erase = x ⬝ (spine (.var 1) ts ⬝ x) at h
  obtain ⟨p,f,w,rfl,hf,hw⟩ := L.app_parts h
  obtain ⟨j,rfl⟩ := L.var_parts hf
  obtain ⟨i,k,b,rfl,hk,hb⟩ := L.app_parts hw
  obtain ⟨r,rfl⟩ := L.var_parts hb
  obtain ⟨g,as,rfl,hg,he⟩ := split_stack hk
  obtain ⟨m,rfl⟩ := L.var_parts hg
  rw [L.sub_app,slot_zero,L.sub_app,sub_stack_closed _ _ (he.symm ▸ c),slot_zero]
  exact ⟨p,j,_,rfl,i,r,m,as,he,rfl⟩

private theorem zero_heads (h : Route G f 0 g) : Hs f g := by
  generalize eq : 0 = n at h
  induction h with
  | init => exact .refl
  | head h _ _ ih => exact .step h (ih eq)
  | emit => contradiction

private theorem release_open (ca : a.Closed) (c : ∀ t ∈ ts, t.Closed)
    (cv : (insert a v).erase.Closed)
    (path : Route (fun f => width f < ts.length+2 ∨ f = spine (a ⬝ .var 1) ts ⬝ x)
      f 0 (query 1 ts 1)) (e : u.erase = f) (sc : f.Scoped 2) :
    ∃ z, Travel (Transit a ts) (u.sub (restore (insert a v))) 1 z ∧ Replay a ts v z := by
  generalize eq : 0 = n at path
  generalize endEq : query 1 ts 1 = last at path
  induction path generalizing u with
  | init =>
    obtain ⟨p,j,z,f,r⟩ := resume c a v (e.trans endEq.symm)
    rw [f]
    exact ⟨_,.emit .init,r⟩
  | @head m x' y' z' hh check path ih =>
    subst_vars
    obtain ⟨r,u',h',eu'⟩ := hh.label
    obtain ⟨z,tr,re⟩ := ih eu' (hh.scoped sc) rfl rfl
    refine ⟨z,.head (h'.sub _) ?_ tr,re⟩
    rw [erase_restore]
    exact transit_of_open c ca cv sc hh check (Hs.eqv (.step hh (zero_heads path)))
  | emit => contradiction

theorem Replay.emit (h : Replay a ts (.app p (.var r 0) v) t) (c : v.erase.Scoped 1)
    (w : Word (a :: ts)) :
    ∃ z, Travel (Transit a ts) t 1 z ∧ Replay a ts v z := by
  obtain ⟨i,j,k,as,rfl,rfl⟩ := h
  have ca := w.closed a (by simp)
  have cs : ∀ t ∈ args as, t.Closed := fun t e => w.closed _ (by simp [e])
  have cv : (insert a v).erase.Closed := by
    rw [erase_insert]
    apply c.sub
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ca
  let d := a.zero.bump r
  let raw := frame i j (.app (max k p) d (.var 0 1)) as
  have hd : d.erase = a := by simp [d]
  have cd : d.erase.Closed := hd.symm ▸ ca
  have er : raw.erase = spine (a ⬝ .var 1) (args as) ⬝ x := by
    simp [raw,erase_frame,L.erase,hd]
  have sc : raw.erase.Scoped 2 := scoped_frame cd cs
  have path : Route (fun f => width f < (args as).length+2 ∨
        f = spine (a ⬝ .var 1) (args as) ⬝ x) raw.erase 0 (query 1 (args as) 1) := by
    rw [er]
    exact Path.release_cap w (.var 1) x
  have h := release_open (u := raw) ca cs cv path rfl sc
  rw [show raw = _ from rfl,restore_frame cd cs] at h
  exact h

theorem trace_scoped (h : LTrace t n u) (s : t.erase.Scoped 1) : u.erase.Scoped 1 := by
  induction h with
  | init => exact s
  | head _ f ih => exact f.erase.scoped ih
  | emit _ ih => exact ih.2

theorem trace_obs (h : LTrace t n u) (o : Obs t.erase) : Obs u.erase := by
  induction h with
  | init => exact o
  | head _ f ih => exact ih.step f.erase
  | emit _ ih => exact Obs.out ih

theorem Replay.forward (h : Replay a ts t u) (w : Word (a :: ts))
    (s : t.erase.Scoped 1) (e : LTrace t n v) :
    ∃ z, LTrace u n z ∧ Replay a ts v z := by
  induction e with
  | init => exact ⟨_,.init,h⟩
  | head _ f ih =>
    obtain ⟨_,tr,r⟩ := ih
    obtain ⟨_,g,z⟩ := r.head f
    exact ⟨_,tr.head g,z⟩
  | emit f ih =>
    obtain ⟨_,tr,r⟩ := ih
    obtain ⟨_,g,z⟩ := r.emit (trace_scoped f s).2 w
    exact ⟨_,g.trace tr,z⟩

end EHKP
