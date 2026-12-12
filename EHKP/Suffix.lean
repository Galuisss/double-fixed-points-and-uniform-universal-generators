import EHKP.Events
import EHKP.Inversion
import EHKP.Projection

/-!
# Suffix comparison for two weak seeds
-/

namespace EHKP
open Statman Statman.Hole

variable {as bs ts us vs ws : List T} {a b c d t u v w z : T} {p q m n : Nat}

/-- Read the shorter literal tail from a pair of agreeing event records.
The excess on the longer side corresponds to arguments in the other kernel. -/
theorem aligned (e : Agr (spine t as) (spine u bs)) (le : bs.length ≤ as.length)
    (fa : ∀ a ∈ as, Normal a) (fb : ∀ b ∈ bs, Normal b) :
    ∃ fs v vs, as = fs ++ bs ∧ u = spine v vs ∧ Agr t v ∧ Pairwise BEqv fs vs := by
  let i := as.length - bs.length
  have split : ∃ fs ds, as = fs ++ ds ∧ ds.length = bs.length :=
    ⟨as.take i,as.drop i,(List.take_append_drop ..).symm,
      by simp only [List.length_drop,i]; omega⟩
  obtain ⟨fs,ds,rfl,len⟩ := split
  rw [spine_append] at e
  obtain ⟨u',ds',eq,g,f⟩ := agr_split e
  obtain ⟨rfl,rfl⟩ := spine_injective _ _ eq (len.symm.trans (pw_len f))
  have hd := pw_normal_eq f (fun _ h => fa _ (by simp [h])) fb
  obtain ⟨c,cs,e,h,r⟩ := agr_split g
  exact ⟨fs,c,cs,by rw [hd],e,h,r⟩

theorem equal_words (ha : Word (a :: as)) (hb : Word (b :: bs))
    (e : Agr (spine t as) (spine u bs)) (le : bs.length = as.length) :
    a :: as = b :: bs := by
  obtain ⟨p,rfl,pa⟩ := ha.start
  obtain ⟨q,rfl,pb⟩ := hb.start
  obtain ⟨fs,_,_,es,_⟩ := aligned e (Nat.le_of_eq le) pa.normal pb.normal
  have h : fs = [] := List.eq_nil_of_length_eq_zero (by
    rw [es, List.length_append] at le
    omega)
  subst fs
  simp only [List.nil_append] at es
  subst as
  rw [pa.reverse pb]

theorem pw_symm (h : Pairwise BEqv us vs) : Pairwise BEqv vs us := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e.symm ih

theorem generic_suffix (ha : Word (a :: as)) (hb : Word (b :: bs))
    (le : bs.length ≤ as.length) (la : Live a t)
    (sc : u.Scoped 1) (o : Obs u) (h : H u v)
    (e : Agr (spine t as) (spine (plug u b) bs)) :
    ∃ ws, Word ws ∧ a :: as = ws ++ b :: bs := by
  obtain ⟨p,rfl,pa⟩ := ha.start
  obtain ⟨q,rfl,pb⟩ := hb.start
  obtain ⟨fs,c,cs,rfl,eq,ag,f⟩ := aligned e le pa.normal pb.normal
  obtain ⟨r,pf,suf⟩ := pa.split
  cases suf.reverse pb
  cases fs with
  | nil =>
    cases pf
    exact ⟨[],Word.nil,rfl⟩
  | cons y ys =>
    obtain ⟨c',es,heu,hc,he⟩ := spine_retract eq ⟨_,h⟩
    have cl : (plug u (D q)).Closed := (tree_plug o sc (D_closed q) (.refl _)).1
    rw [eq] at cl
    have layer := ((la.tree (Move.first p)).eqv ag.eqv (sub_spine_closed cl).1).layer
    rw [← hc] at layer
    rw [heu] at sc o
    have ne : es ≠ [] := by
      intro g
      subst es
      have k := pw_len f
      rw [← he] at k
      simp at k
    rw [← he] at f
    obtain ⟨tail,hr,pt⟩ := suffix_inversion sc o ne layer
      (pw_sub (a := D q) (pw_symm f)) pf
    refine ⟨D p :: tail,Path.cons (Move.first p) pt,?_⟩
    rw [hr,List.append_assoc]
    rfl

theorem compare_nonempty (hz : Weak z) (hw : Weak w)
    (ha : Word (a :: as)) (hb : Word (b :: bs)) (le : bs.length ≤ as.length)
    (h : spine z (a :: as) ⬝ x ≋ spine w (b :: bs) ⬝ x) :
    ∃ ws, Word ws ∧ a :: as = ws ++ b :: bs := by
  obtain ⟨N,matchEvent⟩ := rank_match h
  obtain ⟨n,y,r,y',tr,step,hi⟩ := high_event (weak_observer hz) N
  obtain ⟨_,_,long,ll,er⟩ := copy_event hz.closed ha tr step
  obtain ⟨u,v,k,short,ss,_,ag⟩ := matchEvent long ll hi
  rw [er] at ag
  have oy := trace_obs tr (weak_observer hz)
  have sy := trace_scoped tr (scoped_observer hz.closed)
  have live : Live a (plug y.erase a) :=
    ⟨_,_,oy,sy,ha.closed _ (by simp),.refl _,rfl⟩
  rcases locate_event hw hb short ss with transit|⟨d,f,tt,hh,eu⟩
  · have length : as.length+2 ≤ width u.erase := by
      rw [← width_agr ag,width,width_spine]
      obtain ⟨_,hv⟩ := live.step
      obtain ⟨_,_,f⟩ := hv.app_src
      rw [f,width]
      omega
    rcases transit.1 with lt|⟨t,eq⟩
    · omega
    · rw [eq] at ag length
      obtain ⟨_,mv,_⟩ := Path.tail hb
      rw [width,width_spine,width,mv.width_zero] at length
      cases ag with
      | app e _ => exact ⟨[],Word.nil,equal_words ha hb e (by omega)⟩
  · rw [eu] at ag
    cases ag with
    | app e _ =>
      exact generic_suffix ha hb le live (trace_scoped tt (scoped_observer hw.closed))
        (trace_obs tt (weak_observer hw)) hh.erase e

/-- A shorter word yielding the same observation is a complete suffix. -/
theorem suffix_of_le (hz : Weak z) (hw : Weak w)
    (ha : Word as) (hb : Word bs) (le : bs.length ≤ as.length)
    (h : spine z as ⬝ x ≋ spine w bs ⬝ x) :
    ∃ ws, Word ws ∧ as = ws ++ bs := by
  cases bs with
  | nil => exact ⟨_,ha,(List.append_nil _).symm⟩
  | cons b bs =>
    cases as with
    | nil => simp at le
    | cons a as => exact compare_nonempty hz hw ha hb (Nat.le_of_succ_le_succ le) h

/-- The weak seeds may be unrelated. -/
theorem suffix_compare (hz : Weak z) (hw : Weak w)
    (ha : Word as) (hb : Word bs) (h : spine z as ⬝ x ≋ spine w bs ⬝ x) :
    (∃ ws, Word ws ∧ as = ws ++ bs) ∨ (∃ ws, Word ws ∧ bs = ws ++ as) := by
  rcases Nat.le_total bs.length as.length with le|le
  · exact .inl (suffix_of_le hz hw ha hb le h)
  · exact .inr (suffix_of_le hw hz hb ha le h.symm)

end EHKP
