import MetaGrowth.PAHenkin

/-! # A term model with equality and the two bounded quantifier axioms -/
namespace MetaGrowth.Hardy.PA.Henkin
open Build Fm Compact Quadratic Upper Upper.Peak Upper.Routes

section Semantics
variable {M : Type} [Zero M] [One M] [Add M] [Mul M] [LT M]

def push (x : M) (ρ : ℕ → M) : ℕ → M
  | 0 => x
  | i+1 => ρ i

def value (ρ : ℕ → M) : Tm → M
  | .var i => ρ i
  | .zero => 0
  | .one => 1
  | .add a b => value ρ a + value ρ b
  | .mul a b => value ρ a * value ρ b

def Holds (ρ : ℕ → M) : Fm → Prop
  | eq a b => value ρ a = value ρ b
  | lt a b => value ρ a < value ρ b
  | neg a => ¬Holds ρ a
  | imp a b => Holds ρ a → Holds ρ b
  | all a => ∀ x, Holds (push x ρ) a
  | ball t a => ∀ x, x < value ρ t → Holds (push x ρ) a

def Model (M : Type) [Zero M] [One M] [Add M] [Mul M] [LT M] :=
  ∀ a, PAax a → ∀ ρ : ℕ → M, Holds ρ a

variable (ρ : ℕ → M)

omit [LT M] in
theorem vsub (t : Tm) (σ : ℕ → Tm) :
    value ρ (t.subst σ) = value (fun i => value ρ (σ i)) t := by
  induction t <;> simp [value,Tm.subst, *]

omit [LT M] in
theorem vshift (x : M) (t : Tm) : value (push x ρ) t.shift = value ρ t := by
  rw [Tm.shift,vsub]; rfl

theorem hsub (a : Fm) (σ : ℕ → Tm) :
    Holds ρ (a.subst σ) ↔ Holds (fun i => value ρ (σ i)) a := by
  have e (r : ℕ → M) (x : M) (τ : ℕ → Tm) :
      (fun i => value (push x r) (lift τ i)) = push x (fun i => value r (τ i)) := by
    funext i; cases i with
    | zero => rfl
    | succ i => exact vshift _ _ _
  induction a generalizing ρ σ <;> simp only [subst,Holds,vsub, *]

theorem hex (a : Fm) : Holds ρ (exs a) ↔ ∃ x, Holds (push x ρ) a := by simp [exs,Holds]
theorem hand (a b : Fm) : Holds ρ (conj a b) ↔ Holds ρ a ∧ Holds ρ b := by simp [conj,Holds]
theorem hor (a b : Fm) : Holds ρ (disj a b) ↔ Holds ρ a ∨ Holds ρ b := by
  simp only [disj,Holds]; tauto

def read (a : Fm) (x y z : M) := Holds (push x (push y (push z (fun _ => 0)))) a

theorem hplug (a : Fm) (x y z : Tm) :
    Holds ρ (plug a x y z) ↔ read a (value ρ x) (value ρ y) (value ρ z) := by
  rw [plug,hsub,read]
  apply Iff.of_eq; congr 1; funext i; match i with
  | 0 | 1 | 2 | _+3 => rfl
end Semantics

namespace Theory
variable (H : Theory)

theorem logic {a : Fm} (h : LogAx a) : H.T a := H.closed (.logic (fun _ => h))
theorem imp_iff (a b : Fm) : H.T (imp a b) ↔ (H.T a → H.T b) := by
  refine ⟨H.app, fun f => ?_⟩
  by_cases ha : H.T a
  · exact H.app (H.logic (.a1 b a)) (f ha)
  · have g : Der (imp (neg a) (imp a b)) := by
      exact ND.introH (a := (fixed a).not)
        (ND.introH (a := fixed a) (ND.absurd ND.here ND.here.more (fixed b)))
    exact H.app (H.closed g) ((H.neg_iff a).mpr ha)

theorem replace {s t : Tm} (h : H.T (eq s t)) (a : Fm) :
    H.T (a.inst s) → H.T (a.inst t) := H.app (H.app (H.logic (.e2 a s t)) h)

theorem symm {s t : Tm} (h : H.T (eq s t)) : H.T (eq t s) := by
  have r := H.replace h (eq (.var 0) s.shift)
  simp only [inst,subst,Tm.subst,tcons] at r
  have f (u : Tm) : s.shift.subst (tcons u Tm.var) = s := by rw [Tm.shift,tc]; exact tm_id _
  rw [f,f] at r
  exact r (H.logic (.e1 _))

theorem trans {s t u : Tm} (h : H.T (eq s t)) (g : H.T (eq t u)) : H.T (eq s u) := by
  have r := H.replace g (eq s.shift (.var 0))
  simp only [inst,subst,Tm.subst,tcons] at r
  have f (w : Tm) : s.shift.subst (tcons w Tm.var) = s := by rw [Tm.shift,tc]; exact tm_id _
  rw [f,f] at r
  exact r h

def terms : Setoid Tm where
  r s t := H.T (eq s t)
  iseqv := ⟨fun t => H.logic (.e1 t),fun h => H.symm h,fun f g => H.trans f g⟩

def Carrier := Quotient H.terms
def q (t : Tm) : H.Carrier := Quotient.mk H.terms t

theorem eq_q (s t : Tm) : H.q s = H.q t ↔ H.T (eq s t) :=
  ⟨Quotient.exact,fun h => Quotient.sound (s := H.terms) h⟩

theorem congrT {s t : Tm} (h : H.T (eq s t)) (a : Tm) :
    H.T (eq (a.subst (tcons s Tm.var)) (a.subst (tcons t Tm.var))) := by
  let u := a.subst (tcons s Tm.var)
  have r := H.replace h (eq u.shift a)
  change H.T (eq (u.shift.subst _) _) → H.T (eq (u.shift.subst _) _) at r
  have f (w : Tm) : u.shift.subst (tcons w Tm.var) = u := by rw [Tm.shift,tc]; exact tm_id _
  rw [f,f] at r
  exact r (H.logic (.e1 u))

instance : Zero H.Carrier := ⟨H.q .zero⟩
instance : One H.Carrier := ⟨H.q .one⟩

theorem drop_shift (s t : Tm) : s.shift.subst (tcons t Tm.var) = s := by
  rw [Tm.shift,tc]; exact tm_id _

instance : Add H.Carrier where
  add := Quotient.map₂ Tm.add (by
    intro s t h x y g
    have a := H.congrT h (.add (.var 0) x.shift)
    have b := H.congrT g (.add t.shift (.var 0))
    simp only [Tm.subst,tcons,drop_shift] at a b
    exact H.trans a b)

instance : Mul H.Carrier where
  mul := Quotient.map₂ Tm.mul (by
    intro s t h x y g
    have a := H.congrT h (.mul (.var 0) x.shift)
    have b := H.congrT g (.mul t.shift (.var 0))
    simp only [Tm.subst,tcons,drop_shift] at a b
    exact H.trans a b)

theorem ltCongr {s t x y : Tm} (h : H.T (eq s t)) (g : H.T (eq x y)) :
    H.T (lt s x) → H.T (lt t y) := by
  have a := H.replace h (lt (.var 0) x.shift)
  have b := H.replace g (lt t.shift (.var 0))
  simp only [inst,subst,Tm.subst,tcons,drop_shift] at a b
  exact b ∘ a

instance : LT H.Carrier where
  lt := Quotient.lift₂ (fun s t => H.T (lt s t)) (by
    intro s x t y h g
    exact propext ⟨H.ltCongr h g,H.ltCongr (H.symm h) (H.symm g)⟩)

theorem value_q (σ : ℕ → Tm) (t : Tm) :
    value (fun i => H.q (σ i)) t = H.q (t.subst σ) := by
  induction t <;> simp only [value,Tm.subst, *] <;> rfl

theorem surj (x : H.Carrier) : ∃ t, H.q t = x := Quotient.exists_rep x

theorem truth (a : Fm) (σ : ℕ → Tm) :
    Holds (fun i => H.q (σ i)) a ↔ H.T (a.subst σ) := by
  have changeEnv (t : Tm) (τ : ℕ → Tm) :
      push (H.q t) (fun i => H.q (τ i)) = fun i => H.q (tcons t τ i) := by
    funext i; cases i <;> rfl
  induction a generalizing σ with
  | eq s t => simp only [Holds,value_q,subst,eq_q]
  | lt s t => simp only [Holds,value_q,subst]; rfl
  | neg a ih => rw [Holds,subst,H.neg_iff,propext (ih σ)]
  | imp a b f g => rw [Holds,subst,H.imp_iff,propext (f σ),propext (g σ)]
  | all a ih =>
    rw [Holds,subst,H.all_iff]
    constructor
    · intro h t
      have k := h (H.q t)
      rw [changeEnv,propext (ih (tcons t σ))] at k
      rwa [sub_inst]
    · intro h x
      obtain ⟨t,rfl⟩ := H.surj x
      rw [changeEnv,propext (ih (tcons t σ)),← sub_inst]; exact h t
  | ball s a ih =>
    rw [Holds,subst,value_q]
    have he : H.T (ball (s.subst σ) (a.subst (lift σ))) ↔
        H.T (all (imp (lt (.var 0) (s.subst σ).shift) (a.subst (lift σ)))) :=
      ⟨H.app (H.logic (.b1 _ _)),H.app (H.logic (.b2 _ _))⟩
    rw [he,H.all_iff]
    have step (t : Tm) :
        H.T ((imp (lt (.var 0) (s.subst σ).shift) (a.subst (lift σ))).inst t) ↔
        (H.q t < H.q (s.subst σ) → Holds (push (H.q t) (fun i => H.q (σ i))) a) := by
      rw [changeEnv,propext (ih (tcons t σ)),← sub_inst]
      simp only [inst,subst,Tm.subst,tcons,drop_shift,H.imp_iff]
      rfl
    simp only [step]
    constructor
    · exact fun h t => h (H.q t)
    · intro h x; obtain ⟨t,rfl⟩ := H.surj x; exact h t

theorem isModel : Model H.Carrier := by
  intro a h ρ
  choose σ e using fun i => H.surj (ρ i)
  rw [← funext e,H.truth]
  apply H.closed
  apply specializeDer
  exact ND.prior (Script.pa (Form.cost _) (fun _ => h))

end Theory

/-- Validity in all models of the actual axiom list and induction
schema gives an ordered proof in the repository's Hilbert calculus. -/
theorem complete_countable {a : Fm}
    (h : ∀ (M : Type) [Zero M] [One M] [Add M] [Mul M] [LT M],
      Countable M → Model M → ∀ ρ : ℕ → M, Holds ρ a) : PAProves a := by
  by_contra hn
  obtain ⟨H,k⟩ := countertheory hn
  apply k
  let : Countable Tm := countTm
  have f := (H.truth a Tm.var).mp (h _ (Function.Surjective.countable H.surj) H.isModel _)
  rwa [identity_sub] at f

theorem complete {a : Fm}
    (h : ∀ (M : Type) [Zero M] [One M] [Add M] [Mul M] [LT M],
      Model M → ∀ ρ : ℕ → M, Holds ρ a) : PAProves a :=
  complete_countable (fun M _ _ _ _ _ _ => h M)

end MetaGrowth.Hardy.PA.Henkin
