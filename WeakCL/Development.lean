import WeakCL.Syntax

/-!
# Disjoint developments

A development contracts a set of pairwise disjoint redexes. In a commuting
square for two developments, each surviving redex keeps its rule and its
arguments move forward. The two sides may have different restrictions.
-/

namespace WeakCL

open T

inductive Rule where
  | k (a b : T)
  | s (a b c : T)
  | i (a : T)

def Rule.lhs : Rule → T
  | .k a b => K ⬝ a ⬝ b
  | .s a b c => S ⬝ a ⬝ b ⬝ c
  | .i a => I ⬝ a

def Rule.rhs : Rule → T
  | .k a _ => a
  | .s a b c => a ⬝ c ⬝ (b ⬝ c)
  | .i a => a

/-- A surviving redex has reducts of the initial arguments. -/
inductive Follows : Rule → Rule → Prop
  | k {a b x y} : Red a x → Red b y → Follows (.k a b) (.k x y)
  | s {a b c x y z} : Red a x → Red b y → Red c z → Follows (.s a b c) (.s x y z)
  | i {a x} : Red a x → Follows (.i a) (.i x)

theorem Follows.refl (r : Rule) : Follows r r := by
  cases r with
  | k => exact .k .refl .refl
  | s => exact .s .refl .refl .refl
  | i => exact .i .refl

theorem Follows.trans {r s t : Rule} (h : Follows r s) (g : Follows s t) : Follows r t := by
  cases h with
  | k ha hb => cases g with | k ga gb => exact .k (ha.trans ga) (hb.trans gb)
  | s ha hb hc => cases g with | s ga gb gc => exact .s (ha.trans ga) (hb.trans gb) (hc.trans gc)
  | i ha => cases g with | i ga => exact .i (ha.trans ga)

def Hereditary (G : Rule → Prop) := ∀ ⦃r s⦄, G r → Follows r s → G s

inductive Dev (G : Rule → Prop) : T → T → Prop
  | refl {a} : Dev G a a
  | app {a a' b b'} : Dev G a a' → Dev G b b' → Dev G (a ⬝ b) (a' ⬝ b')
  | k {a b} : G (.k a b) → Dev G (K ⬝ a ⬝ b) a
  | s {a b c} : G (.s a b c) → Dev G (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a} : G (.i a) → Dev G (I ⬝ a) a

abbrev AnyRule (_ : Rule) := True

variable {G H : Rule → Prop} {a b c p q t u v w : T}

theorem Step.dev (e : Step true t u) : Dev AnyRule t u := by
  induction e with
  | k => exact .k trivial
  | s => exact .s trivial
  | i => exact .i trivial
  | left _ ih => exact .app ih .refl
  | right _ ih => exact .app .refl ih

namespace Dev

theorem red (h : Dev G t u) : Red t u := by
  induction h with
  | refl => exact .refl
  | app _ _ f a => exact f.app a
  | k => exact .single .k
  | s => exact .single .s
  | i => exact .single (.i rfl)

theorem mono (h : Dev G t u) (le : ∀ r, G r → H r) : Dev H t u := by
  induction h with
  | refl => exact .refl
  | app _ _ f a => exact .app f a
  | k e => exact .k (le _ e)
  | s e => exact .s (le _ e)
  | i e => exact .i (le _ e)

private theorem k_peak (hg : Hereditary G) (g : G (.k a b)) (d : Dev H (K ⬝ a ⬝ b) t) :
    ∃ v, Dev H a v ∧ Dev G t v := by
  cases d with
  | refl => exact ⟨_, .refl, .k g⟩
  | k => exact ⟨_, .refl, .refl⟩
  | app f e =>
    cases f with
    | refl => exact ⟨_, .refl, .k (hg g (.k .refl e.red))⟩
    | app r s => cases r; exact ⟨_, s, .k (hg g (.k s.red e.red))⟩

private theorem s_peak (hg : Hereditary G) (g : G (.s a b c)) (d : Dev H (S ⬝ a ⬝ b ⬝ c) t) :
    ∃ v, Dev H (a ⬝ c ⬝ (b ⬝ c)) v ∧ Dev G t v := by
  cases d with
  | refl => exact ⟨_, .refl, .s g⟩
  | s => exact ⟨_, .refl, .refl⟩
  | app f e =>
    cases f with
    | refl =>
      exact ⟨_, .app (.app .refl e) (.app .refl e), .s (hg g (.s .refl .refl e.red))⟩
    | app r s =>
      cases r with
      | refl =>
        exact ⟨_, .app (.app .refl e) (.app s e), .s (hg g (.s .refl s.red e.red))⟩
      | app r' s' =>
        cases r'
        exact ⟨_, .app (.app s' e) (.app s e), .s (hg g (.s s'.red s.red e.red))⟩

private theorem i_peak (hg : Hereditary G) (g : G (.i a)) (d : Dev H (I ⬝ a) t) :
    ∃ v, Dev H a v ∧ Dev G t v := by
  cases d with
  | refl => exact ⟨_, .refl, .i g⟩
  | i => exact ⟨_, .refl, .refl⟩
  | app f e => cases f; exact ⟨_, e, .i (hg g (.i e.red))⟩

theorem diamond (hg : Hereditary G) (hh : Hereditary H)
    (d : Dev G t u) (e : Dev H t v) : ∃ w, Dev H u w ∧ Dev G v w := by
  induction d generalizing v with
  | refl => exact ⟨_, e, .refl⟩
  | k g => exact k_peak hg g e
  | s g => exact s_peak hg g e
  | i g => exact i_peak hg g e
  | app f a ihf iha =>
    cases e with
    | refl => exact ⟨_, .refl, .app f a⟩
    | app p q =>
      obtain ⟨_, e₁, d₁⟩ := ihf p
      obtain ⟨_, e₂, d₂⟩ := iha q
      exact ⟨_, .app e₁ e₂, .app d₁ d₂⟩
    | k g =>
      obtain ⟨_, s, r⟩ := k_peak hh g (.app f a)
      exact ⟨_, r, s⟩
    | s g =>
      obtain ⟨_, s, r⟩ := s_peak hh g (.app f a)
      exact ⟨_, r, s⟩
    | i g =>
      obtain ⟨_, s, r⟩ := i_peak hh g (.app f a)
      exact ⟨_, r, s⟩

theorem strip (hg : Hereditary G) (d : Dev G t u) (p : Red t v) :
    ∃ w, Red u w ∧ Dev G v w := by
  induction p generalizing u with
  | refl => exact ⟨_, .refl, d⟩
  | cons e _ ih =>
    obtain ⟨_, r, s⟩ := diamond hg (fun _ _ _ _ => trivial) d e.dev
    obtain ⟨_, p, q⟩ := ih s
    exact ⟨_, r.red.trans p, q⟩

end Dev

theorem Red.join (h : Red t u) (g : Red t v) : ∃ w, Red u w ∧ Red v w := by
  induction h generalizing v with
  | refl => exact ⟨_, g, .refl⟩
  | cons e _ ih =>
    obtain ⟨_, r, s⟩ := e.dev.strip (fun _ _ _ _ => trivial) g
    obtain ⟨_, p, q⟩ := ih r
    exact ⟨_, p, s.red.trans q⟩

/-- Weak convertibility, expressed by a common reduct. -/
def Conv (t u : T) := ∃ w, Red t w ∧ Red u w

theorem Red.conv (h : Red t u) : Conv t u := ⟨_, h, .refl⟩

theorem Conv.refl (t : T) : Conv t t := ⟨_, .refl, .refl⟩

theorem Conv.symm (h : Conv t u) : Conv u t := by
  obtain ⟨_, p, q⟩ := h
  exact ⟨_, q, p⟩

theorem Conv.trans (h : Conv t u) (e : Conv u v) : Conv t v := by
  obtain ⟨_, p, q⟩ := h
  obtain ⟨_, r, s⟩ := e
  obtain ⟨_, f, g⟩ := q.join r
  exact ⟨_, p.trans f, s.trans g⟩

theorem Conv.app (h : Conv a p) (g : Conv b q) : Conv (a ⬝ b) (p ⬝ q) := by
  obtain ⟨_, f, e⟩ := h
  obtain ⟨_, v, w⟩ := g
  exact ⟨_, f.app v, e.app w⟩

theorem Conv.normal (h : Conv a b) (f : Normal a) (g : Normal b) : a = b := by
  obtain ⟨_, p, q⟩ := h
  exact (f.red p).trans (g.red q).symm

theorem payload_unique {i j : Nat} (h : Conv (payload i) (payload j)) : i = j :=
  payload_inj (h.normal (payload_normal _) (payload_normal _))

end WeakCL
