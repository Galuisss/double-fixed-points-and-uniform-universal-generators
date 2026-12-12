import EHKP.InversionSuffix

/-!
# Recovering the generic weak tree

Whenever a specialized layer can be observed, its generic source already
emits the bound variable or exposes an oversaturated free observer. In
the latter case the word would transmit a divergence.
-/

namespace EHKP.Inversion
open Statman Statman.Hole

variable {a b c t u v w z : T} {m n : Nat} {es ws : List T}

theorem Last.emit (e : Last z) (t : T) : Red (z ⬝ t) (x ⬝ t) := by
  rcases e with rfl | rfl
  · exact .refl
  · exact (eta_h _).red

theorem step_word (l : Word ws) (e : Last z) (b : T) :
    ∃ v, Red (spine (.lam (x ⬝ b)) (ws ++ [z])) (x ⬝ v) ∧ Red (spine (.lam b) (ws ++ [z])) v := by
  cases ws with
  | nil =>
    exact ⟨_, (Red.beta (x ⬝ b) z).trans (e.emit _), Red.beta b z⟩
  | cons a as =>
    have d := (((Red.beta (x ⬝ b) a).spine as).left z).trans (Path.release l (b.inst a) z).red
    rw [spine_snoc,spine_snoc]
    exact ⟨_,d.trans (e.emit _), ((Red.beta b a).spine as).left z⟩

theorem body_step (l : Word ws) (e : Last z)
    (o : Obs (spine (.lam b) (ws ++ [z]))) (g : Obs (b.sub (atD 1 m))) :
    ∃ v, Red b (x ⬝ v) ∧ Obs (spine (.lam v) (ws ++ [z])) ∧ Obs (v.sub (atD 1 m)) := by
  obtain ⟨u,h,f⟩ := g.head
  rcases expose (n := 0) (i := 0) (vs := [u]) h.red with ⟨us,r,d⟩ | ⟨j,us,l,r,d⟩
  · cases d with
    | cons k w =>
      cases w
      refine ⟨_,r,?_,f.expand k⟩
      have a := o.red (r.lam.spine _)
      obtain ⟨_,b',g'⟩ := step_word l e _
      exact (a.red b').out.expand g'
  · have s := no_D_var (i := 0) (vs := [u]) d
    rw [List.length_map] at s
    have bad : To 1 b omega := over (n := 0) r s l
    have a := (bad.lam.spine (pw_refl (To.refl 0) _)).obs o
    cases ws with
    | nil =>
      have q := a.red (Red.beta omega z)
      rw [omega_closed.inst] at q
      exact (no_obs_loop omega_head q).elim
    | cons c cs =>
      have q := a.red ((Red.beta omega c).spine (cs ++ [z]))
      rw [omega_closed.inst] at q
      exact (no_obs_loop (omega_head.spine _) q).elim

theorem body_obs (l : Word ws) (e : Last z)
    (o : Obs (spine (.lam b) (ws ++ [z]))) (g : Obs (b.sub (atD 1 m))) : Obs b := by
  intro n
  induction n generalizing b with
  | zero => exact ⟨_,.refl⟩
  | succ n ih =>
    obtain ⟨_,d,a,f⟩ := body_step l e o g
    obtain ⟨_,r⟩ := ih a f
    exact ⟨_, d.trans (r.right _)⟩

theorem recover (sc : c.Scoped 1) (r : Red c (.lam b))
    (w : Weak (plug c (D m))) (l : Word ws) (e : Last z)
    (o : Obs (spine c (ws ++ [z]))) : Obs b := by
  rw [← atD_plug sc] at w
  have g := r.sub (atD 0 m)
  rw [T.sub_lam,atD_up] at g
  have y := w.red g
  have a := y.obs.red (Red.beta _ _)
  rw [inst_x y.closed] at a
  exact body_obs l e (o.red (r.spine _)) a

theorem generic_weak (sc : c.Scoped 1) (r : Red c (.lam b))
    (g : Obs b) (d : a.Closed) : Weak (plug c a) := by
  have s : (plug c a).Closed := sc.inst d
  refine ⟨s, ?_⟩
  have k := r.sub (ext a T.var)
  rw [T.sub_lam] at k
  have o : Obs (b.sub (up (ext a T.var))) := by
    intro n
    obtain ⟨_,e⟩ := g n
    have f := e.sub (up (ext a T.var))
    rw [pref_sub] at f
    exact ⟨_,f⟩
  have z := Red.beta (b.sub (up (ext a T.var))) x
  rw [inst_x (k.closed s)] at z
  exact o.expand ((k.left x).trans z)

end EHKP.Inversion
