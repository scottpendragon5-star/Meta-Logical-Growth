import MetaGrowth.UpperCosts

/-!
# Deduction with a fixed number of local assumptions

A Form packages a family with a linear weight bound. Contexts are lists
of these families. Local assumptions are discharged using A1 and A2;
under a quantifier the entire local context is lifted and A5 is used.
Only closed derivations (no local assumptions) are exported as Scripts.
-/
namespace MetaGrowth.Hardy.PA.Build
open Fm Compact

variable {X : Type} [Dag.Sharing X] {w : X → ℕ}

structure Form (w : X → ℕ) where
  val : X → Fm
  cost : Linear w val

namespace Form

def arr (a b : Form w) : Form w := ⟨fun x => imp (a.val x) (b.val x),a.cost.arr b.cost⟩
def not (a : Form w) : Form w := ⟨fun x => neg (a.val x),a.cost.not⟩
def both (a b : Form w) := (a.arr b.not).not
def either (a b : Form w) := a.not.arr b
def univ (a : Form w) : Form w := ⟨fun x => all (a.val x),a.cost.forallF⟩
def someF (a : Form w) := a.not.univ.not

theorem ext {a b : Form w} (e : ∀ x, a.val x = b.val x) : a = b := by
  cases a; cases b
  congr
  exact funext e

theorem shift_weight (a : Fm) : wt a.shift ≤ 2 * wt a := by
  have bound (a : Fm) (σ : ℕ → Tm) (h : ∀ i, ∃ j ≤ i+1, σ i = .var j) :
      wt (a.subst σ) ≤ 2 * wt a := by
    have tm (t : Tm) {τ : ℕ → Tm} (ht : ∀ i, ∃ j ≤ i+1, τ i = .var j) :
        tw (t.subst τ) ≤ 2 * tw t := by
      induction t with
      | var i =>
        obtain ⟨j,hj,e⟩ := ht i
        simp only [Tm.subst,e,tw]; omega
      | _ => simp only [Tm.subst,tw]; omega
    have under {τ : ℕ → Tm} (ht : ∀ i, ∃ j ≤ i+1, τ i = .var j) :
        ∀ i, ∃ j ≤ i+1, lift τ i = .var j := by
      intro i
      cases i with
      | zero => exact ⟨0,by decide,rfl⟩
      | succ i =>
        obtain ⟨j,hj,e⟩ := ht i
        exact ⟨j+1,by omega,by rw [lift,e]; rfl⟩
    induction a generalizing σ with
    | eq s t | lt s t =>
      have := tm s h; have := tm t h; simp only [subst,wt]; omega
    | neg a ih => have := ih _ h; simp only [subst,wt]; omega
    | imp a b ha hb => have := ha _ h; have := hb _ h; simp only [subst,wt]; omega
    | all a ih => have := ih _ (under h); simp only [subst,wt]; omega
    | ball t a ih =>
      have := ih _ (under h); have := tm t h; simp only [subst,wt]; omega
  exact bound a _ (fun i => ⟨i+1,le_rfl,rfl⟩)

def up (a : Form w) : Form w := ⟨fun x => (a.val x).shift,by
  refine ⟨?_,a.cost.2.sub (fun i => .var (i+1))⟩
  obtain ⟨c,h⟩ := a.cost.1
  refine ⟨2*c,fun x => ?_⟩
  rw [Nat.mul_assoc]
  have := h x
  have := shift_weight (a.val x)
  change wt (a.val x).shift + 1 ≤ _
  omega⟩

end Form

variable {Γ : X → Fm → Prop} {Δ : List (Form w)} {a b c : Form w}

inductive ND (Γ : X → Fm → Prop) (Δ : List (Form w)) : Form w → Prop
  | prior {p : Form w} : Script w Γ p.val → ND Γ Δ p
  | localH {p : Form w} : p ∈ Δ → ND Γ Δ p
  | mp {p q : Form w} : ND Γ Δ (p.arr q) → ND Γ Δ p → ND Γ Δ q

namespace ND

theorem exportScript (h : ND Γ [] a) : Script w Γ a.val := by
  induction h with
  | prior s => exact s
  | localH h => contradiction
  | @mp p q _ _ ih ip => exact .mp ip ih q.cost

theorem logic (h : ∀ x, LogAx (a.val x)) : ND Γ Δ a :=
  .prior (.logic a.cost h)

theorem k (a b : Form w) : ND Γ Δ (a.arr (b.arr a)) :=
  logic (fun _ => .a1 _ _)

theorem s (a b c : Form w) :
    ND Γ Δ ((a.arr (b.arr c)).arr ((a.arr b).arr (a.arr c))) :=
  logic (fun _ => .a2 _ _ _)

theorem classicalAx (a b : Form w) :
    ND Γ Δ ((b.not.arr a.not).arr ((b.not.arr a).arr b)) :=
  logic (fun _ => .a3 _ _)

theorem refl (a : Form w) : ND Γ Δ (a.arr a) :=
  .mp (.mp (s a (a.arr a) a) (k a _)) (k a a)

theorem here : ND Γ (a :: Δ) a := .localH List.mem_cons_self

theorem more (h : ND Γ Δ a) : ND Γ (b :: Δ) a := by
  induction h with
  | prior h => exact .prior h
  | localH h => exact .localH (List.mem_cons_of_mem _ h)
  | mp _ _ f g => exact f.mp g

theorem const (h : ND Γ Δ b) : ND Γ Δ (a.arr b) :=
  .mp (k _ _) h

theorem introH (h : ND Γ (a :: Δ) b) : ND Γ Δ (a.arr b) := by
  induction h with
  | prior h => exact (prior h).const
  | localH h =>
    rcases List.mem_cons.mp h with rfl|h
    · exact refl _
    · exact (localH h).const
  | mp _ _ f g => exact .mp (.mp (s _ _ _) f) g

theorem gen (h : ND Γ (Δ.map Form.up) a) : ND Γ Δ a.univ := by
  induction Δ generalizing a with
  | nil => exact prior (.gen h.exportScript a.univ.cost)
  | cons b Δ ih =>
    have t := ih (a := b.up.arr a) (introH h)
    have u : ND Γ Δ ((b.up.arr a).univ.arr (b.arr a.univ)) :=
      logic (fun _ => .a5 _ _)
    exact (u.mp t).more.mp here

theorem spec (h : ND Γ Δ a.univ) (t : X → Tm)
    (e : ∀ x, (a.val x).inst (t x) = b.val x) : ND Γ Δ b :=
  .mp (logic (a := a.univ.arr b) (fun x => by
    change LogAx (imp (all (a.val x)) (b.val x))
    rw [← e x]; exact .a4 _ _)) h

theorem absurd (hp : ND Γ Δ a) (hn : ND Γ Δ a.not) (b : Form w) : ND Γ Δ b :=
  .mp (.mp (classicalAx a b) hn.const) hp.const

theorem byContra (hp : ND Γ (b.not :: Δ) a) (hn : ND Γ (b.not :: Δ) a.not) :
    ND Γ Δ b :=
  .mp (.mp (classicalAx a b) (introH hn)) (introH hp)

theorem right (h : ND Γ Δ (a.both b)) : ND Γ Δ b :=
  byContra (a := a.arr b.not) here.const h.more

theorem left (h : ND Γ Δ (a.both b)) : ND Γ Δ a :=
  byContra (a := a.arr b.not) (introH (absurd here here.more _)) h.more

theorem inr (h : ND Γ Δ b) : ND Γ Δ (a.either b) := h.const

theorem inl (h : ND Γ Δ a) : ND Γ Δ (a.either b) :=
  introH (absurd h.more here _)

theorem switch (h : ND Γ Δ (a.either b)) (f : ND Γ (a::Δ) c)
    (g : ND Γ (b::Δ) c) : ND Γ Δ c := by
  have hn : ND Γ (c.not :: Δ) a.not := by
    have nn : ND Γ (a.not.not :: c.not :: Δ) a :=
      byContra (a := a.not) here here.more
    exact byContra (((introH f).more.more).mp nn) here.more
  exact byContra ((introH g).more.mp (h.more.mp hn)) here

theorem notIntro (hp : ND Γ (a :: Δ) b) (hn : ND Γ (a :: Δ) b.not) :
    ND Γ Δ a.not := by
  have t : ND Γ (a.not.not :: Δ) a := byContra (a := a.not) here here.more
  exact byContra ((introH hp).more.mp t) ((introH hn).more.mp t)

theorem pair (ha : ND Γ Δ a) (hb : ND Γ Δ b) : ND Γ Δ (a.both b) :=
  notIntro hb.more (here.mp ha.more)

theorem witness (h : ND Γ Δ b) (t : X → Tm)
    (e : ∀ x, (a.val x).inst (t x) = b.val x) : ND Γ Δ a.someF :=
  notIntro h.more (spec (a := a.not) here t (fun x => congrArg neg (e x)))

/-- Discharge the eigenvariable of an existential. The conclusion and
all undischarged local assumptions are shifted at the new binder. -/
theorem unpack (h : ND Γ Δ a.someF)
    (f : ND Γ (a :: (b.not :: Δ).map Form.up) b.up) : ND Γ Δ b := by
  have n : ND Γ ((b.not :: Δ).map Form.up) a.not :=
    notIntro f (more (here (a := b.not.up)))
  exact byContra (gen n) h.more

end ND
end MetaGrowth.Hardy.PA.Build
