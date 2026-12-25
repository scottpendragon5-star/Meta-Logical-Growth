import MetaGrowth.OmegaCalc

/-!
# Embedding PA into controlled ω-arithmetic (Paper III, Lemma B.4 and Proposition 6.3)

A concrete Hilbert system for first-order arithmetic in the language `0, 1, +, ·, <`, with
de Bruijn variables, the connectives `¬, →, ∀` and a primitive bounded quantifier
`∀x<t`.  Proof length is the total number of syntax-tree nodes of the lines, which is at
most the number of symbols of any linear notation.
-/

namespace MetaGrowth.Hardy
namespace PA

open CE Fml

def scons (a : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | v + 1 => ρ v

@[simp] theorem scons_zero (a : ℕ) (ρ : ℕ → ℕ) : scons a ρ 0 = a := rfl
@[simp] theorem scons_succ (a : ℕ) (ρ : ℕ → ℕ) (v : ℕ) : scons a ρ (v + 1) = ρ v := rfl

theorem scons_le {ρ : ℕ → ℕ} {n i : ℕ} (hρ : ∀ v, ρ v ≤ n) : ∀ v, scons i ρ v ≤ max n i
  | 0 => le_max_right _ _
  | v + 1 => (hρ v).trans (le_max_left _ _)

/-! ### Terms -/

inductive Tm : Type
  | var : ℕ → Tm
  | zero : Tm
  | one : Tm
  | add : Tm → Tm → Tm
  | mul : Tm → Tm → Tm

namespace Tm

def eval : Tm → (ℕ → ℕ) → ℕ
  | var v, ρ => ρ v
  | zero, _ => 0
  | one, _ => 1
  | add t s, ρ => t.eval ρ + s.eval ρ
  | mul t s, ρ => t.eval ρ * s.eval ρ

def size : Tm → ℕ
  | var _ => 1
  | zero => 1
  | one => 1
  | add t s => t.size + s.size + 1
  | mul t s => t.size + s.size + 1

def subst (σ : ℕ → Tm) : Tm → Tm
  | var v => σ v
  | zero => zero
  | one => one
  | add t s => add (t.subst σ) (s.subst σ)
  | mul t s => mul (t.subst σ) (s.subst σ)

def shift (t : Tm) : Tm := t.subst (fun v => var (v + 1))

def occ (v : ℕ) : Tm → Prop
  | var w => w = v
  | zero => False
  | one => False
  | add t s => t.occ v ∨ s.occ v
  | mul t s => t.occ v ∨ s.occ v

theorem eval_subst (σ : ℕ → Tm) (ρ : ℕ → ℕ) :
    ∀ t : Tm, (t.subst σ).eval ρ = t.eval (fun v => (σ v).eval ρ)
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add t s => by simp only [subst, eval, eval_subst σ ρ t, eval_subst σ ρ s]
  | mul t s => by simp only [subst, eval, eval_subst σ ρ t, eval_subst σ ρ s]

@[simp] theorem eval_shift (t : Tm) (a : ℕ) (ρ : ℕ → ℕ) : t.shift.eval (scons a ρ) = t.eval ρ := by
  rw [shift, eval_subst]; rfl

theorem size_shift : ∀ t : Tm, t.shift.size = t.size
  | var _ => rfl
  | zero => rfl
  | one => rfl
  | add t s => by
    have h1 := size_shift t; have h2 := size_shift s
    simp only [shift, subst, size] at h1 h2 ⊢; omega
  | mul t s => by
    have h1 := size_shift t; have h2 := size_shift s
    simp only [shift, subst, size] at h1 h2 ⊢; omega

theorem subst_congr {σ σ' : ℕ → Tm} :
    ∀ t : Tm, (∀ v, t.occ v → σ v = σ' v) → t.subst σ = t.subst σ'
  | var w, h => h w rfl
  | zero, _ => rfl
  | one, _ => rfl
  | add t s, h => by
    simp only [subst]
    rw [subst_congr t (fun v hv => h v (Or.inl hv)), subst_congr s (fun v hv => h v (Or.inr hv))]
  | mul t s, h => by
    simp only [subst]
    rw [subst_congr t (fun v hv => h v (Or.inl hv)), subst_congr s (fun v hv => h v (Or.inr hv))]

theorem size_subst_occ (σ : ℕ → Tm) {v : ℕ} : ∀ t : Tm, t.occ v → (σ v).size ≤ (t.subst σ).size
  | var w, h => by simp only [occ] at h; subst h; exact le_rfl
  | zero, h => h.elim
  | one, h => h.elim
  | add t s, h => by
    simp only [subst, size]
    rcases h with h | h
    · have := size_subst_occ σ t h; omega
    · have := size_subst_occ σ s h; omega
  | mul t s, h => by
    simp only [subst, size]
    rcases h with h | h
    · have := size_subst_occ σ t h; omega
    · have := size_subst_occ σ s h; omega

theorem size_pos : ∀ t : Tm, 1 ≤ t.size
  | var _ => le_rfl
  | zero => le_rfl
  | one => le_rfl
  | add _ _ => by simp only [size]; omega
  | mul _ _ => by simp only [size]; omega

theorem size_subst_ge (σ : ℕ → Tm) : ∀ t : Tm, t.size ≤ (t.subst σ).size
  | var v => size_pos (σ v)
  | zero => le_rfl
  | one => le_rfl
  | add t s => by
    have := size_subst_ge σ t; have := size_subst_ge σ s; simp only [subst, size]; omega
  | mul t s => by
    have := size_subst_ge σ t; have := size_subst_ge σ s; simp only [subst, size]; omega

theorem eval_le {ρ : ℕ → ℕ} {B : ℕ} (hρ : ∀ v, ρ v ≤ B) :
    ∀ t : Tm, t.eval ρ ≤ (B + 2) ^ t.size
  | var v => by simp only [eval, size, pow_one]; have := hρ v; omega
  | zero => by simp [eval]
  | one => by simp only [eval, size, pow_one]; omega
  | add t s => by
    have h1 := eval_le hρ t
    have h2 := eval_le hρ s
    have e1 : (B + 2) ^ t.size ≤ (B + 2) ^ (t.size + s.size) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : (B + 2) ^ s.size ≤ (B + 2) ^ (t.size + s.size) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    simp only [eval, size, pow_succ]
    nlinarith
  | mul t s => by
    have h1 := eval_le hρ t
    have h2 := eval_le hρ s
    simp only [eval, size, pow_succ, pow_add]
    calc t.eval ρ * s.eval ρ ≤ (B + 2) ^ t.size * (B + 2) ^ s.size := Nat.mul_le_mul h1 h2
      _ ≤ (B + 2) ^ t.size * (B + 2) ^ s.size * (B + 2) := Nat.le_mul_of_pos_right _ (by omega)

end Tm

/-! ### Formulas -/

inductive Fm : Type
  | eq : Tm → Tm → Fm
  | lt : Tm → Tm → Fm
  | neg : Fm → Fm
  | imp : Fm → Fm → Fm
  | all : Fm → Fm
  /-- `ball t φ` is `∀x<t φ`, binding variable `0` of `φ`. -/
  | ball : Tm → Fm → Fm

/-- substitution extended under a binder. -/
def lift (σ : ℕ → Tm) : ℕ → Tm
  | 0 => Tm.var 0
  | v + 1 => (σ v).shift

def tcons (t : Tm) (σ : ℕ → Tm) : ℕ → Tm
  | 0 => t
  | v + 1 => σ v

namespace Fm

def subst : (ℕ → Tm) → Fm → Fm
  | σ, eq t s => eq (t.subst σ) (s.subst σ)
  | σ, lt t s => lt (t.subst σ) (s.subst σ)
  | σ, neg φ => neg (subst σ φ)
  | σ, imp φ ψ => imp (subst σ φ) (subst σ ψ)
  | σ, all φ => all (subst (lift σ) φ)
  | σ, ball t φ => ball (t.subst σ) (subst (lift σ) φ)

def shift (φ : Fm) : Fm := φ.subst (fun v => Tm.var (v + 1))

/-- `φ(t)`: substitute `t` for variable `0` (and lower the others). -/
def inst (t : Tm) (φ : Fm) : Fm := φ.subst (tcons t Tm.var)

def size : Fm → ℕ
  | eq t s => t.size + s.size + 1
  | lt t s => t.size + s.size + 1
  | neg φ => φ.size + 1
  | imp φ ψ => φ.size + ψ.size + 1
  | all φ => φ.size + 1
  | ball t φ => t.size + φ.size + 2

def occ : ℕ → Fm → Prop
  | v, eq t s => t.occ v ∨ s.occ v
  | v, lt t s => t.occ v ∨ s.occ v
  | v, neg φ => occ v φ
  | v, imp φ ψ => occ v φ ∨ occ v ψ
  | v, all φ => occ (v + 1) φ
  | v, ball t φ => t.occ v ∨ occ (v + 1) φ

/-- bounded (`Δ₀`) formulas: no unbounded quantifier. -/
def isB : Fm → Bool
  | eq _ _ => true
  | lt _ _ => true
  | neg φ => φ.isB
  | imp φ ψ => φ.isB && ψ.isB
  | all _ => false
  | ball _ φ => φ.isB

def sat : Fm → (ℕ → ℕ) → Prop
  | eq t s, ρ => t.eval ρ = s.eval ρ
  | lt t s, ρ => t.eval ρ < s.eval ρ
  | neg φ, ρ => ¬ sat φ ρ
  | imp φ ψ, ρ => sat φ ρ → sat ψ ρ
  | all φ, ρ => ∀ i, sat φ (scons i ρ)
  | ball t φ, ρ => ∀ i < t.eval ρ, sat φ (scons i ρ)

/-- the translation `φ ↦ φ*[ρ]` into sentences of the infinitary calculus. -/
def tr : Fm → (ℕ → ℕ) → Fml
  | eq t s, ρ => Fml.atom (t.eval ρ = s.eval ρ)
  | lt t s, ρ => Fml.atom (t.eval ρ < s.eval ρ)
  | neg φ, ρ => (tr φ ρ).dual
  | imp φ ψ, ρ => Fml.or (tr φ ρ).dual (tr ψ ρ)
  | all φ, ρ => Fml.all (fun i => tr φ (scons i ρ))
  | ball t φ, ρ =>
    if φ.isB then Fml.atom (∀ i < t.eval ρ, sat φ (scons i ρ))
    else Fml.all (fun i => Fml.or (Fml.atom (¬ i < t.eval ρ)) (tr φ (scons i ρ)))

theorem lift_eval (σ : ℕ → Tm) (i : ℕ) (ρ : ℕ → ℕ) :
    (fun v => (lift σ v).eval (scons i ρ)) = scons i (fun v => (σ v).eval ρ) := by
  funext v; cases v <;> simp [lift, Tm.eval]

theorem isB_subst : ∀ (φ : Fm) (σ : ℕ → Tm), (φ.subst σ).isB = φ.isB
  | eq _ _, _ => rfl
  | lt _ _, _ => rfl
  | neg φ, σ => by simp only [subst, isB, isB_subst φ]
  | imp φ ψ, σ => by simp only [subst, isB, isB_subst φ, isB_subst ψ]
  | all _, _ => rfl
  | ball _ φ, σ => by simp only [subst, isB, isB_subst φ]

theorem sat_subst : ∀ (φ : Fm) (σ : ℕ → Tm) (ρ : ℕ → ℕ),
    sat (φ.subst σ) ρ = sat φ (fun v => (σ v).eval ρ)
  | eq t s, σ, ρ => by simp only [subst, sat, Tm.eval_subst]
  | lt t s, σ, ρ => by simp only [subst, sat, Tm.eval_subst]
  | neg φ, σ, ρ => by simp only [subst, sat, sat_subst φ]
  | imp φ ψ, σ, ρ => by simp only [subst, sat, sat_subst φ, sat_subst ψ]
  | all φ, σ, ρ => by simp only [subst, sat, sat_subst φ, lift_eval]
  | ball t φ, σ, ρ => by simp only [subst, sat, sat_subst φ, lift_eval, Tm.eval_subst]

theorem tr_subst : ∀ (φ : Fm) (σ : ℕ → Tm) (ρ : ℕ → ℕ),
    tr (φ.subst σ) ρ = tr φ (fun v => (σ v).eval ρ)
  | eq t s, σ, ρ => by simp only [subst, tr, Tm.eval_subst]
  | lt t s, σ, ρ => by simp only [subst, tr, Tm.eval_subst]
  | neg φ, σ, ρ => by simp only [subst, tr, tr_subst φ]
  | imp φ ψ, σ, ρ => by simp only [subst, tr, tr_subst φ, tr_subst ψ]
  | all φ, σ, ρ => by simp only [subst, tr, tr_subst φ, lift_eval]
  | ball t φ, σ, ρ => by
    simp only [subst, tr, tr_subst φ, lift_eval, Tm.eval_subst, isB_subst, sat_subst]

theorem tr_inst (φ : Fm) (t : Tm) (ρ : ℕ → ℕ) :
    tr (φ.inst t) ρ = tr φ (scons (t.eval ρ) ρ) := by
  rw [inst, tr_subst]; congr 1; funext v; cases v <;> rfl

@[simp] theorem tr_shift (φ : Fm) (a : ℕ) (ρ : ℕ → ℕ) : tr φ.shift (scons a ρ) = tr φ ρ := by
  rw [shift, tr_subst]; rfl

theorem subst_congr : ∀ (φ : Fm) {σ σ' : ℕ → Tm},
    (∀ v, φ.occ v → σ v = σ' v) → φ.subst σ = φ.subst σ'
  | eq t s, σ, σ', h => by
    simp only [subst]
    rw [Tm.subst_congr t (fun v hv => h v (Or.inl hv)),
      Tm.subst_congr s (fun v hv => h v (Or.inr hv))]
  | lt t s, σ, σ', h => by
    simp only [subst]
    rw [Tm.subst_congr t (fun v hv => h v (Or.inl hv)),
      Tm.subst_congr s (fun v hv => h v (Or.inr hv))]
  | neg φ, σ, σ', h => by simp only [subst]; rw [subst_congr φ h]
  | imp φ ψ, σ, σ', h => by
    simp only [subst]
    rw [subst_congr φ (fun v hv => h v (Or.inl hv)), subst_congr ψ (fun v hv => h v (Or.inr hv))]
  | all φ, σ, σ', h => by
    simp only [subst]
    rw [subst_congr φ (σ := lift σ) (σ' := lift σ') (fun v hv => by
      cases v with
      | zero => rfl
      | succ w => simp only [lift]; rw [h w hv])]
  | ball t φ, σ, σ', h => by
    simp only [subst]
    rw [Tm.subst_congr t (fun v hv => h v (Or.inl hv)),
      subst_congr φ (σ := lift σ) (σ' := lift σ') (fun v hv => by
      cases v with
      | zero => rfl
      | succ w => simp only [lift]; rw [h w (Or.inr hv)])]

theorem size_subst_occ : ∀ (φ : Fm) (σ : ℕ → Tm) {v : ℕ}, φ.occ v → (σ v).size ≤ (φ.subst σ).size
  | eq t s, σ, v, h => by
    simp only [subst, size]
    rcases h with h | h
    · have := Tm.size_subst_occ σ t h; omega
    · have := Tm.size_subst_occ σ s h; omega
  | lt t s, σ, v, h => by
    simp only [subst, size]
    rcases h with h | h
    · have := Tm.size_subst_occ σ t h; omega
    · have := Tm.size_subst_occ σ s h; omega
  | neg φ, σ, v, h => by
    simp only [subst, size]; have := size_subst_occ φ σ h; omega
  | imp φ ψ, σ, v, h => by
    simp only [subst, size]
    rcases h with h | h
    · have := size_subst_occ φ σ h; omega
    · have := size_subst_occ ψ σ h; omega
  | all φ, σ, v, h => by
    simp only [subst, size]
    have := size_subst_occ φ (lift σ) (v := v + 1) h
    simp only [lift, Tm.size_shift] at this; omega
  | ball t φ, σ, v, h => by
    simp only [subst, size]
    rcases h with h | h
    · have := Tm.size_subst_occ σ t h; omega
    · have := size_subst_occ φ (lift σ) (v := v + 1) h
      simp only [lift, Tm.size_shift] at this; omega

theorem size_subst_ge : ∀ (φ : Fm) (σ : ℕ → Tm), φ.size ≤ (φ.subst σ).size
  | eq t s, σ => by
    have := Tm.size_subst_ge σ t; have := Tm.size_subst_ge σ s; simp only [subst, size]; omega
  | lt t s, σ => by
    have := Tm.size_subst_ge σ t; have := Tm.size_subst_ge σ s; simp only [subst, size]; omega
  | neg φ, σ => by have := size_subst_ge φ σ; simp only [subst, size]; omega
  | imp φ ψ, σ => by
    have := size_subst_ge φ σ; have := size_subst_ge ψ σ; simp only [subst, size]; omega
  | all φ, σ => by have := size_subst_ge φ (lift σ); simp only [subst, size]; omega
  | ball t φ, σ => by
    have := Tm.size_subst_ge σ t; have := size_subst_ge φ (lift σ)
    simp only [subst, size]; omega

theorem size_inst_ge (φ : Fm) (t : Tm) : φ.size ≤ (φ.inst t).size := size_subst_ge φ _

theorem rk_tr : ∀ (φ : Fm) (ρ : ℕ → ℕ), RkLe (tr φ ρ) φ.size
  | eq _ _, _ => .atom _ _
  | lt _ _, _ => .atom _ _
  | neg φ, ρ => ((rk_tr φ ρ).dual).mono (by simp [size])
  | imp φ ψ, ρ => by
    simp only [tr, size]
    exact .or (((rk_tr φ ρ).dual).mono (by omega)) ((rk_tr ψ ρ).mono (by omega))
  | all φ, ρ => .all (fun i => rk_tr φ (scons i ρ))
  | ball t φ, ρ => by
    simp only [tr, size]
    split
    · exact .atom _ _
    · have : RkLe (Fml.all (fun i => Fml.or (Fml.atom (¬ i < t.eval ρ)) (tr φ (scons i ρ))))
          (φ.size + 1 + 1) :=
        .all (fun i => .or (.atom _ _) (rk_tr φ (scons i ρ)))
      exact this.mono (by omega)

theorem QF.dual {A : Fml} (h : Fml.QF A) : Fml.QF A.dual := by
  induction h with
  | atom p => exact .atom _
  | and _ _ ih1 ih2 => exact .or ih1 ih2
  | or _ _ ih1 ih2 => exact .and ih1 ih2

theorem qf_tr : ∀ (φ : Fm) (ρ : ℕ → ℕ), φ.isB → Fml.QF (tr φ ρ)
  | eq _ _, _, _ => .atom _
  | lt _ _, _, _ => .atom _
  | neg φ, ρ, h => QF.dual (qf_tr φ ρ h)
  | imp φ ψ, ρ, h => by
    simp only [isB, Bool.and_eq_true] at h
    exact .or (QF.dual (qf_tr φ ρ h.1)) (qf_tr ψ ρ h.2)
  | all _, _, h => by simp [isB] at h
  | ball t φ, ρ, h => by
    simp only [isB] at h
    simp only [tr, h, ite_true]; exact .atom _

theorem Tr_dual : ∀ A : Fml, A.dual.Tr ↔ ¬ A.Tr
  | Fml.atom p => Iff.rfl
  | Fml.and A B => by simp only [Fml.dual, Fml.Tr, Tr_dual A, Tr_dual B]; tauto
  | Fml.or A B => by simp only [Fml.dual, Fml.Tr, Tr_dual A, Tr_dual B]; tauto
  | Fml.all f => by simp only [Fml.dual, Fml.Tr, fun i => Tr_dual (f i)]; push_neg; rfl
  | Fml.ex f => by simp only [Fml.dual, Fml.Tr, fun i => Tr_dual (f i)]; push_neg; rfl

theorem tr_true : ∀ (φ : Fm) (ρ : ℕ → ℕ), (tr φ ρ).Tr ↔ sat φ ρ
  | eq _ _, _ => Iff.rfl
  | lt _ _, _ => Iff.rfl
  | neg φ, ρ => by simp only [tr, sat, Tr_dual, tr_true φ ρ]
  | imp φ ψ, ρ => by simp only [tr, sat, Fml.Tr, Tr_dual, tr_true φ ρ, tr_true ψ ρ]; tauto
  | all φ, ρ => by simp only [tr, sat, Fml.Tr, tr_true φ]
  | ball t φ, ρ => by
    simp only [tr, sat]
    split
    · rfl
    · simp only [Fml.Tr, tr_true φ]
      exact ⟨fun h i hi => (h i).resolve_left (not_not.2 hi),
        fun h i => (lt_or_ge i (t.eval ρ)).elim (fun hi => Or.inr (h i hi))
          (fun hi => Or.inl (not_lt.2 hi))⟩

end Fm

open Fm

/-! ### The Hilbert system -/

def exs (θ : Fm) : Fm := neg (all (neg θ))

def alls : ℕ → Fm → Fm
  | 0, φ => φ
  | k + 1, φ => all (alls k φ)

/-- `x ↦ x+1` on variable `0`, other variables unchanged. -/
def sigS : ℕ → Tm := tcons (Tm.add (Tm.var 0) Tm.one) (fun v => Tm.var (v + 1))

/-- the induction axiom for `φ(x)` (variable `0`), with parameters free. -/
def ind (φ : Fm) : Fm := imp (φ.inst Tm.zero) (imp (all (imp φ (φ.subst sigS))) (all φ))

inductive LogAx : Fm → Prop
  | a1 (φ ψ : Fm) : LogAx (imp φ (imp ψ φ))
  | a2 (φ ψ χ : Fm) : LogAx (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  | a3 (φ ψ : Fm) : LogAx (imp (imp (neg ψ) (neg φ)) (imp (imp (neg ψ) φ) ψ))
  | a4 (φ : Fm) (t : Tm) : LogAx (imp (all φ) (φ.inst t))
  | a5 (φ ψ : Fm) : LogAx (imp (all (imp ψ.shift φ)) (imp ψ (all φ)))
  | e1 (t : Tm) : LogAx (eq t t)
  | e2 (φ : Fm) (s t : Tm) : LogAx (imp (eq s t) (imp (φ.inst s) (φ.inst t)))
  | b1 (t : Tm) (φ : Fm) : LogAx (imp (ball t φ) (all (imp (lt (Tm.var 0) t.shift) φ)))
  | b2 (t : Tm) (φ : Fm) : LogAx (imp (all (imp (lt (Tm.var 0) t.shift) φ)) (ball t φ))

/-- a basic axiom: `∀x̄ θ` with `θ` bounded and true, or `∀x̄ ∃y θ` with `θ` bounded and a
witness bounded by the values of the variables. -/
def BasicOK (φ : Fm) : Prop :=
  ∃ k ψ, φ = alls k ψ ∧
    ((ψ.isB ∧ ∀ ρ, sat ψ ρ) ∨
     ∃ θ, ψ = exs θ ∧ θ.isB ∧
       ∀ (ρ : ℕ → ℕ) (B : ℕ), (∀ v, ρ v ≤ B) → ∃ w ≤ B, sat θ (scons w ρ))

/-- Hilbert-style proofs: a line is an axiom of `T`, a logical axiom, or follows by modus
ponens or generalization (on variable `0`) from earlier lines. -/
structure Proof (T : Fm → Prop) where
  L : ℕ
  line : ℕ → Fm
  valid : ∀ j < L, T (line j) ∨ LogAx (line j) ∨
    (∃ a < j, ∃ b < j, line b = imp (line a) (line j)) ∨ (∃ a < j, line j = all (line a))

def Proof.len {T : Fm → Prop} (p : Proof T) : ℕ := ∑ j ∈ Finset.range p.L, (p.line j).size

/-! ### Ordinal bookkeeping -/

def W3 : CE := opow (fin 3)
def W2 : CE := opow (fin 2)
def κ : CE := mk [fin 2, fin 2]

theorem notFin_of_mem {l : List CE} {e : CE} (he : e ∈ l) (hne : e ≠ zero) : ¬ IsFin (mk l) :=
  fun h => hne (h e he)

theorem fin_ne_zero {k : ℕ} (hk : k ≠ 0) : fin k ≠ zero := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [fin, zero, List.replicate_succ]

theorem W3_notFin : ¬ IsFin W3 := notFin_of_mem (List.mem_singleton_self _) (fin_ne_zero (by omega))
theorem W2_notFin : ¬ IsFin W2 := notFin_of_mem (List.mem_singleton_self _) (fin_ne_zero (by omega))
theorem κ_notFin : ¬ IsFin κ := notFin_of_mem (List.mem_cons_self) (fin_ne_zero (by omega))

theorem P_W3 (n : ℕ) : P n W3 = mk (List.replicate (n + 1) (fin 2)) := by
  simp [W3, opow, fin, P, List.replicate_succ, zero]

theorem P_W2 (n : ℕ) : P n W2 = mk (List.replicate (n + 1) one) := by
  simp [W2, opow, fin, P, List.replicate_succ, zero, one]

theorem reach_W3 {n k : ℕ} (hk : k ≤ n + 1) : Reach n (mk (List.replicate k (fin 2))) W3 := by
  refine (reach_replicate_le n _ hk).trans ?_
  rw [← P_W3]; exact Reach.step _ _

theorem finW3 {r n h : ℕ} {Γ : Set Fml} (hh : h ≤ n + 1) (d : Der r n (fin h) Γ) :
    Der r n W3 Γ := d.mono_height (fin_reach n hh _ W3_notFin)

/-- `ω·i + k`. -/
def hI (i k : ℕ) : CE := add (mk (List.replicate i one)) (fin k)

theorem hI_zero (k : ℕ) : hI 0 k = fin k := by simp [hI, add, fin]

theorem succ_hI (i k : ℕ) : succ (hI i k) = hI i (k + 1) := by
  simp [hI, add, succ, fin, List.replicate_succ]

theorem reach_fin_hI {m k k' : ℕ} (i : ℕ) (hk : k ≤ m + 1) (hkk : k ≤ k') :
    Reach m (fin k) (hI i k') := by
  cases i with
  | zero => rw [hI_zero]; exact reach_fin hkk
  | succ i =>
    refine fin_reach m hk _ (notFin_of_mem (e := one) ?_ (by simp [one, zero]))
    simp [hI, add, fin, List.replicate_succ]

theorem P_omega_mul (m i : ℕ) : P m (mk (List.replicate (i + 1) one)) = hI i (m + 1) := by
  simp [hI, add, fin, P, List.replicate_succ, one, zero]

theorem reach_hI_step {m k : ℕ} (i : ℕ) (hk : k + 2 ≤ m + 1) :
    Reach m (hI i (k + 2)) (hI (i + 1) k) := by
  have h1 : Reach m (hI i (k + 2)) (hI i (m + 1)) := reach_add _ (reach_fin hk)
  have h2 : Reach m (hI i (m + 1)) (mk (List.replicate (i + 1) one)) := by
    rw [← P_omega_mul]; exact Reach.step _ _
  have h3 : Reach m (mk (List.replicate (i + 1) one)) (hI (i + 1) k) := reach_add_self _ _ _
  exact h1.trans (h2.trans h3)

theorem lt_hI_W2 {m i k : ℕ} (hi : i ≤ m) (hk : k + 1 ≤ m + 1) : Lt m (hI i k) W2 := by
  unfold Lt; rw [succ_hI]
  have h1 : Reach m (hI i (k + 1)) (hI i (m + 1)) := reach_add _ (reach_fin hk)
  have h2 : Reach m (hI i (m + 1)) (mk (List.replicate (i + 1) one)) := by
    rw [← P_omega_mul]; exact Reach.step _ _
  have h3 : Reach m (mk (List.replicate (i + 1) one)) (mk (List.replicate (m + 1) one)) :=
    reach_replicate_le m one (by omega)
  have h4 : Reach m (mk (List.replicate (m + 1) one)) W2 := by
    rw [← P_W2]; exact Reach.step _ _
  exact h1.trans (h2.trans (h3.trans h4))

theorem lt_omul3 {m a j : ℕ} (h : a < j) : Lt m (omul3 (a + 1)) (omul3 (j + 1)) := by
  unfold Lt
  rw [succ_eq_add_one]
  refine (reach_add _ (one_reach m W3 (opow_ne_zero _))).trans ?_
  have : add (omul3 (a + 1)) W3 = omul3 (a + 2) := by
    rw [omul3, omul3, replicate_add]; rfl
  rw [this]; exact reach_replicate_le m _ (by omega)

/-! ### Hardy bound for term values -/

theorem H_fin : ∀ (k m : ℕ), H (fin k) m = m + k
  | 0, m => by simp [fin, H_zero]
  | k + 1, m => by
    rw [show fin (k + 1) = mk (mk [] :: List.replicate k zero) by simp [fin, List.replicate_succ, zero],
      H_succ, show mk (List.replicate k zero) = fin k from rfl, H_fin k (m + 1)]; omega

theorem H_omega (m : ℕ) : H (opow one) m = 2 * m + 1 := by
  rw [show opow one = mk [mk [mk []]] from rfl, H_lim]
  simp only [P, List.append_nil]
  rw [show mk (List.replicate (m + 1) (mk [])) = fin (m + 1) from rfl, H_fin]; omega

theorem iter_omega : ∀ (j m : ℕ), 2 ^ j * (m + 1) ≤ (H (opow one))^[j] m + 1
  | 0, m => by simp
  | j + 1, m => by
    rw [Function.iterate_succ_apply', H_omega, pow_succ]
    have := iter_omega j m; nlinarith

theorem H_W2 (m : ℕ) : 2 ^ (m + 1) * (m + 1) ≤ H W2 m + 1 := by
  rw [W2, opow, show fin 2 = mk [mk [], mk []] from rfl, H_lim, P, List.append_nil,
    show mk [mk []] = one from rfl, H_replicate]
  exact iter_omega _ _

theorem κ_eq : κ = add W2 W2 := rfl

theorem term_le_H (n : ℕ) : (n + 2) ^ n ≤ H κ n := by
  rw [κ_eq, H_add]
  set y := H W2 n
  have hy := H_W2 n
  have h1 : n + 2 ≤ 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1); omega
  have h2 : (n + 1) * n ≤ y := by
    have h3 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    nlinarith
  have h4 : 2 ^ y ≤ H W2 y := by
    have := H_W2 y
    have : 2 ^ (y + 1) = 2 * 2 ^ y := by rw [pow_succ]; ring
    nlinarith [Nat.one_le_two_pow (n := y)]
  calc (n + 2) ^ n ≤ (2 ^ (n + 1)) ^ n := Nat.pow_le_pow_left h1 n
    _ = 2 ^ ((n + 1) * n) := by rw [← pow_mul]
    _ ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) h2
    _ ≤ H W2 y := h4

theorem eval_le_H {ρ : ℕ → ℕ} {n : ℕ} (hρ : ∀ v, ρ v ≤ n) {t : Tm} (ht : t.size ≤ n) :
    t.eval ρ ≤ H κ n :=
  (Tm.eval_le hρ t).trans ((Nat.pow_le_pow_right (by omega) ht).trans (term_le_H n))

/-- raising the control from a witness `≤ H_κ(n)`. -/
theorem toW3 {r n n' h : ℕ} {Γ : Set Fml} (hn : 3 ≤ n) (hh : h ≤ n + 1) (hnn : n ≤ n')
    (hn' : n' ≤ H κ n) (d : Der r n' (fin h) Γ) : Der r n W3 Γ := by
  have d1 := d.mono_height (fin_reach n' (by omega) κ κ_notFin)
  have d2 := Der.raise κ d1 hnn hn'
  refine d2.mono_height ?_
  have : add κ κ = mk (List.replicate 4 (fin 2)) := rfl
  rw [this]; exact reach_W3 (by omega)

/-! ### Derivation helpers with finite heights -/

section helpers
variable {r n k : ℕ} {Γ : Set Fml}

theorem Der.orlF (A B : Fml) (h : Fml.or A B ∈ Γ) (d : Der r n (fin k) (insert A Γ)) :
    Der r n (fin (k + 1)) Γ := .orl h (lt_fin (by omega)) d

theorem Der.orrF (A B : Fml) (h : Fml.or A B ∈ Γ) (d : Der r n (fin k) (insert B Γ)) :
    Der r n (fin (k + 1)) Γ := .orr h (lt_fin (by omega)) d

theorem Der.andF (A B : Fml) (h : Fml.and A B ∈ Γ) (d0 : Der r n (fin k) (insert A Γ))
    (d1 : Der r n (fin k) (insert B Γ)) : Der r n (fin (k + 1)) Γ :=
  .and h (lt_fin (by omega)) (lt_fin (by omega)) d0 d1

theorem Der.exF (f : ℕ → Fml) (m : ℕ) (h : Fml.ex f ∈ Γ) (hm : m ≤ n)
    (d : Der r n (fin k) (insert (f m) Γ)) : Der r n (fin (k + 1)) Γ :=
  .ex m h hm (lt_fin (by omega)) d

theorem Der.allF (f : ℕ → Fml) (h : Fml.all f ∈ Γ)
    (d : ∀ i, Der r (max n i) (fin k) (insert (f i) Γ)) : Der r n (fin (k + 1)) Γ :=
  .all (fun _ => fin k) h (fun _ => lt_fin (by omega)) d

theorem Der.idF {A : Fml} {ℓ : ℕ} (hA : RkLe A ℓ) (h1 : A ∈ Γ) (h2 : A.dual ∈ Γ)
    (hk : 2 * ℓ ≤ k) : Der r n (fin k) Γ :=
  (Der.ident hA h1 h2).mono_height (reach_fin hk)

theorem Der.axF (p : Prop) (h : Fml.atom p ∈ Γ) (hp : p) : Der r n (fin k) Γ := .ax p h hp

theorem Der.tqF {A : Fml} {ℓ : ℕ} (hA : RkLe A ℓ) (hq : Fml.QF A) (ht : A.Tr) (h : A ∈ Γ)
    (hk : ℓ ≤ k) : Der r n (fin k) Γ :=
  (Der.true_qf hA hq ht h).mono_height (reach_fin hk)

end helpers

macro "mem" : tactic =>
  `(tactic| simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])

theorem der_em {r n ℓ k : ℕ} {A : Fml} (hA : RkLe A ℓ) (hk : 2 * ℓ + 2 ≤ k) :
    Der r n (fin k) {Fml.or A.dual A} := by
  refine Der.mono_height ?_ (reach_fin hk)
  refine Der.orlF A.dual A (by mem) ?_
  refine Der.orrF A.dual A (by mem) ?_
  exact Der.idF hA (by mem) (by mem) le_rfl

/-! ### The logical axioms -/

section axioms
variable {r ℓ n : ℕ} {ρ : ℕ → ℕ}

theorem ax_a1 (φ ψ : Fm) (hs : (imp φ (imp ψ φ)).size ≤ ℓ) :
    Der r n (fin (2 * ℓ + 3)) {tr (imp φ (imp ψ φ)) ρ} := by
  simp only [size] at hs
  have hX := (rk_tr φ ρ).mono (by omega : φ.size ≤ ℓ)
  simp only [tr]
  generalize tr φ ρ = X at hX ⊢
  generalize tr ψ ρ = Y
  refine Der.orlF X.dual (Fml.or Y.dual X) (by mem) ?_
  refine Der.orrF X.dual (Fml.or Y.dual X) (by mem) ?_
  refine Der.orrF Y.dual X (by mem) ?_
  exact Der.idF hX (by mem) (by mem) le_rfl

theorem ax_a2 (φ ψ χ : Fm)
    (hs : (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ))).size ≤ ℓ) :
    Der r n (fin (2 * ℓ + 9)) {tr (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ))) ρ} := by
  simp only [size] at hs
  have hX := (rk_tr φ ρ).mono (by omega : φ.size ≤ ℓ)
  have hY := (rk_tr ψ ρ).mono (by omega : ψ.size ≤ ℓ)
  have hZ := (rk_tr χ ρ).mono (by omega : χ.size ≤ ℓ)
  simp only [tr, Fml.dual, Fml.dual_dual]
  generalize tr φ ρ = X at hX ⊢
  generalize tr ψ ρ = Y at hY ⊢
  generalize tr χ ρ = Z at hZ ⊢
  refine Der.orlF (Fml.and X (Fml.and Y Z.dual)) (Fml.or (Fml.and X Y.dual) (Fml.or X.dual Z))
    (by mem) ?_
  refine Der.orrF (Fml.and X (Fml.and Y Z.dual)) (Fml.or (Fml.and X Y.dual) (Fml.or X.dual Z))
    (by mem) ?_
  refine Der.orlF (Fml.and X Y.dual) (Fml.or X.dual Z) (by mem) ?_
  refine Der.orrF (Fml.and X Y.dual) (Fml.or X.dual Z) (by mem) ?_
  refine Der.orlF X.dual Z (by mem) ?_
  refine Der.orrF X.dual Z (by mem) ?_
  refine Der.andF X (Fml.and Y Z.dual) (by mem) ?_ ?_
  · exact Der.idF hX (by mem) (by mem) (by omega)
  refine Der.andF Y Z.dual (by mem) ?_ ?_
  · refine Der.andF X Y.dual (by mem) ?_ ?_
    · exact Der.idF hX (by mem) (by mem) (by omega)
    · exact Der.idF hY (by mem) (by mem) (by omega)
  · exact Der.idF hZ (by mem) (by mem) (by omega)

theorem ax_a3 (φ ψ : Fm) (hs : (imp (imp (neg ψ) (neg φ)) (imp (imp (neg ψ) φ) ψ)).size ≤ ℓ) :
    Der r n (fin (2 * ℓ + 6)) {tr (imp (imp (neg ψ) (neg φ)) (imp (imp (neg ψ) φ) ψ)) ρ} := by
  simp only [size] at hs
  have hX := (rk_tr φ ρ).mono (by omega : φ.size ≤ ℓ)
  have hY := (rk_tr ψ ρ).mono (by omega : ψ.size ≤ ℓ)
  simp only [tr, Fml.dual, Fml.dual_dual]
  generalize tr φ ρ = X at hX ⊢
  generalize tr ψ ρ = Y at hY ⊢
  refine Der.orlF (Fml.and Y.dual X) (Fml.or (Fml.and Y.dual X.dual) Y) (by mem) ?_
  refine Der.orrF (Fml.and Y.dual X) (Fml.or (Fml.and Y.dual X.dual) Y) (by mem) ?_
  refine Der.orlF (Fml.and Y.dual X.dual) Y (by mem) ?_
  refine Der.orrF (Fml.and Y.dual X.dual) Y (by mem) ?_
  refine Der.andF Y.dual X (by mem) ?_ ?_
  · exact Der.idF hY (by mem) (by mem) (by omega)
  refine Der.andF Y.dual X.dual (by mem) ?_ ?_
  · exact Der.idF hY (by mem) (by mem) (by omega)
  · exact Der.idF hX (by mem) (by mem) (by omega)

theorem ax_a5 (φ ψ : Fm) (hs : (imp (all (imp ψ.shift φ)) (imp ψ (all φ))).size ≤ ℓ) :
    Der r n (fin (2 * ℓ + 7)) {tr (imp (all (imp ψ.shift φ)) (imp ψ (all φ))) ρ} := by
  simp only [size] at hs
  have hY := (rk_tr ψ ρ).mono (by omega : ψ.size ≤ ℓ)
  have hX : ∀ i, RkLe (tr φ (scons i ρ)) ℓ := fun i => (rk_tr φ _).mono (by omega)
  simp only [tr, Fml.dual, Fml.dual_dual, tr_shift]
  generalize tr ψ ρ = Y at hY ⊢
  refine Der.orlF (Fml.ex fun i => Fml.and Y (tr φ (scons i ρ)).dual)
    (Fml.or Y.dual (Fml.all fun i => tr φ (scons i ρ))) (by mem) ?_
  refine Der.orrF (Fml.ex fun i => Fml.and Y (tr φ (scons i ρ)).dual)
    (Fml.or Y.dual (Fml.all fun i => tr φ (scons i ρ))) (by mem) ?_
  refine Der.orlF Y.dual (Fml.all fun i => tr φ (scons i ρ)) (by mem) ?_
  refine Der.orrF Y.dual (Fml.all fun i => tr φ (scons i ρ)) (by mem) ?_
  refine Der.allF (fun i => tr φ (scons i ρ)) (by mem) (fun i => ?_)
  refine Der.exF (fun i => Fml.and Y (tr φ (scons i ρ)).dual) i (by mem) (le_max_right _ _) ?_
  refine Der.andF Y (tr φ (scons i ρ)).dual (by mem) ?_ ?_
  · exact Der.idF hY (by mem) (by mem) (by omega)
  · exact Der.idF (A := tr φ (scons i ρ)) (hX i) (by mem) (by mem) (by omega)

theorem ax_e1 (t : Tm) : Der r n (fin 0) {tr (eq t t) ρ} :=
  Der.axF (t.eval ρ = t.eval ρ) (Set.mem_singleton _) rfl

theorem ax_e2 (φ : Fm) (s t : Tm) (hs : (imp (eq s t) (imp (φ.inst s) (φ.inst t))).size ≤ ℓ) :
    Der r n (fin (2 * ℓ + 3)) {tr (imp (eq s t) (imp (φ.inst s) (φ.inst t))) ρ} := by
  simp only [size] at hs
  have hX : ∀ a, RkLe (tr φ (scons a ρ)) ℓ := fun a =>
    (rk_tr φ (scons a ρ)).mono (le_trans (size_inst_ge φ s) (by omega))
  simp only [tr, tr_inst, Fml.dual]
  by_cases h : s.eval ρ = t.eval ρ
  · rw [h]
    have hXv := hX (t.eval ρ)
    generalize tr φ (scons (t.eval ρ) ρ) = X at hXv ⊢
    refine Der.orrF (Fml.atom ¬ t.eval ρ = t.eval ρ) (Fml.or X.dual X) (by mem) ?_
    refine Der.orlF X.dual X (by mem) ?_
    refine Der.orrF X.dual X (by mem) ?_
    exact Der.idF hXv (by mem) (by mem) (by omega)
  · refine Der.orlF (Fml.atom ¬ s.eval ρ = t.eval ρ)
      (Fml.or (tr φ (scons (s.eval ρ) ρ)).dual (tr φ (scons (t.eval ρ) ρ))) (by mem) ?_
    exact Der.axF _ (by mem) h

theorem ax_a4 (hn : 2 * ℓ + 4 ≤ n) (hρ : ∀ v, ρ v ≤ n) (φ : Fm) (t : Tm)
    (hs : (imp (all φ) (φ.inst t)).size ≤ ℓ) : Der r n W3 {tr (imp (all φ) (φ.inst t)) ρ} := by
  simp only [size] at hs
  obtain ⟨t', ht', hsz⟩ : ∃ t' : Tm, φ.inst t = φ.inst t' ∧ t'.size ≤ ℓ := by
    by_cases ho : φ.occ 0
    · refine ⟨t, rfl, ?_⟩
      have := size_subst_occ φ (tcons t Tm.var) ho
      simp only [tcons] at this
      unfold inst at hs; omega
    · refine ⟨Tm.zero, subst_congr φ (fun v hv => ?_), by simp only [Tm.size]; omega⟩
      cases v with
      | zero => exact absurd hv ho
      | succ w => rfl
  rw [ht']
  have hX : ∀ a, RkLe (tr φ (scons a ρ)) ℓ := fun a => (rk_tr φ _).mono (by omega)
  have hvle : t'.eval ρ ≤ H κ n := eval_le_H hρ (by omega)
  simp only [tr, tr_inst, Fml.dual]
  refine toW3 (n' := max n (t'.eval ρ)) (h := 2 * ℓ + 3) (by omega) (by omega) (le_max_left _ _)
    (max_le (H_ge κ n) hvle) ?_
  refine Der.orlF (Fml.ex fun i => (tr φ (scons i ρ)).dual) (tr φ (scons (t'.eval ρ) ρ))
    (by mem) ?_
  refine Der.orrF (Fml.ex fun i => (tr φ (scons i ρ)).dual) (tr φ (scons (t'.eval ρ) ρ))
    (by mem) ?_
  refine Der.exF (fun i => (tr φ (scons i ρ)).dual) (t'.eval ρ) (by mem) (le_max_right _ _) ?_
  exact Der.idF (A := tr φ (scons (t'.eval ρ) ρ)) (hX _) (by mem) (by mem) le_rfl

theorem tr_bnd (t : Tm) (φ : Fm) (ρ : ℕ → ℕ) : tr (all (imp (lt (Tm.var 0) t.shift) φ)) ρ =
    Fml.all (fun i => Fml.or (Fml.atom (¬ i < t.eval ρ)) (tr φ (scons i ρ))) := by
  simp [tr, Fml.dual, Tm.eval]

theorem tr_ball_nB {t : Tm} {φ : Fm} (hB : ¬ φ.isB) (ρ : ℕ → ℕ) :
    tr (all (imp (lt (Tm.var 0) t.shift) φ)) ρ = tr (ball t φ) ρ := by
  rw [tr_bnd]; simp [tr, hB]

theorem tr_ball_B {t : Tm} {φ : Fm} (hB : φ.isB) (ρ : ℕ → ℕ) :
    tr (ball t φ) ρ = Fml.atom (∀ i < t.eval ρ, sat φ (scons i ρ)) := by
  simp [tr, hB]

theorem ax_b1 (t : Tm) (φ : Fm)
    (hs : (imp (ball t φ) (all (imp (lt (Tm.var 0) t.shift) φ))).size ≤ ℓ) :
    Der r n (fin (2 * ℓ + 4)) {tr (imp (ball t φ) (all (imp (lt (Tm.var 0) t.shift) φ))) ρ} := by
  have hb : (ball t φ).size ≤ ℓ := by simp only [size] at hs ⊢; omega
  have hφ : φ.size ≤ ℓ := by simp only [size] at hb; omega
  rw [show tr (imp (ball t φ) (all (imp (lt (Tm.var 0) t.shift) φ))) ρ =
    Fml.or (tr (ball t φ) ρ).dual (tr (all (imp (lt (Tm.var 0) t.shift) φ)) ρ) from rfl]
  by_cases hB : φ.isB
  · rw [tr_bnd, tr_ball_B hB]
    simp only [Fml.dual]
    by_cases hP : ∀ i < t.eval ρ, sat φ (scons i ρ)
    · refine Der.orrF (Fml.atom ¬ ∀ i < t.eval ρ, sat φ (scons i ρ))
        (Fml.all fun i => Fml.or (Fml.atom ¬ i < t.eval ρ) (tr φ (scons i ρ))) (by mem) ?_
      refine Der.allF (fun i => Fml.or (Fml.atom ¬ i < t.eval ρ) (tr φ (scons i ρ))) (by mem)
        (fun i => ?_)
      by_cases hi : i < t.eval ρ
      · refine Der.orrF (Fml.atom ¬ i < t.eval ρ) (tr φ (scons i ρ)) (by mem) ?_
        exact Der.tqF ((rk_tr φ _).mono hφ) (qf_tr φ _ hB) ((tr_true φ _).2 (hP i hi)) (by mem)
          (by omega)
      · refine Der.orlF (Fml.atom ¬ i < t.eval ρ) (tr φ (scons i ρ)) (by mem) ?_
        exact Der.axF _ (by mem) hi
    · refine Der.orlF (Fml.atom ¬ ∀ i < t.eval ρ, sat φ (scons i ρ))
        (Fml.all fun i => Fml.or (Fml.atom ¬ i < t.eval ρ) (tr φ (scons i ρ))) (by mem) ?_
      exact Der.axF _ (by mem) hP
  · rw [tr_ball_nB hB]
    exact der_em ((rk_tr (ball t φ) ρ).mono hb) (by omega)

theorem ax_b2 (hn : 2 * ℓ + 4 ≤ n) (hρ : ∀ v, ρ v ≤ n) (t : Tm) (φ : Fm)
    (hs : (imp (all (imp (lt (Tm.var 0) t.shift) φ)) (ball t φ)).size ≤ ℓ) :
    Der r n W3 {tr (imp (all (imp (lt (Tm.var 0) t.shift) φ)) (ball t φ)) ρ} := by
  have hb : (ball t φ).size ≤ ℓ := by simp only [size] at hs ⊢; omega
  have hφ : φ.size ≤ ℓ := by simp only [size] at hb; omega
  have ht : t.size ≤ ℓ := by simp only [size] at hb; omega
  rw [show tr (imp (all (imp (lt (Tm.var 0) t.shift) φ)) (ball t φ)) ρ =
    Fml.or (tr (all (imp (lt (Tm.var 0) t.shift) φ)) ρ).dual (tr (ball t φ) ρ) from rfl]
  by_cases hB : φ.isB
  · rw [tr_bnd, tr_ball_B hB]
    rw [show (Fml.all fun i => Fml.or (Fml.atom (¬ i < t.eval ρ)) (tr φ (scons i ρ))).dual =
      Fml.ex (fun i => Fml.and (Fml.atom (¬ ¬ i < t.eval ρ)) (tr φ (scons i ρ)).dual) from rfl]
    by_cases hP : ∀ i < t.eval ρ, sat φ (scons i ρ)
    · refine finW3 (h := 1) (by omega) ?_
      refine Der.orrF (Fml.ex (fun i => Fml.and (Fml.atom (¬ ¬ i < t.eval ρ)) (tr φ (scons i ρ)).dual))
        (Fml.atom (∀ i < t.eval ρ, sat φ (scons i ρ))) (by mem) ?_
      exact Der.axF _ (by mem) hP
    · push_neg at hP
      obtain ⟨i, hi, hni⟩ := hP
      have hile : i ≤ H κ n := le_trans (le_of_lt hi) (eval_le_H hρ (by omega))
      refine toW3 (n' := max n i) (h := 2 * ℓ + 3) (by omega) (by omega) (le_max_left _ _)
        (max_le (H_ge κ n) hile) ?_
      refine Der.orlF (Fml.ex (fun i => Fml.and (Fml.atom (¬ ¬ i < t.eval ρ)) (tr φ (scons i ρ)).dual))
        (Fml.atom (∀ i < t.eval ρ, sat φ (scons i ρ))) (by mem) ?_
      refine Der.exF (fun i => Fml.and (Fml.atom (¬ ¬ i < t.eval ρ)) (tr φ (scons i ρ)).dual) i
        (by mem) (le_max_right _ _) ?_
      refine Der.andF (Fml.atom (¬ ¬ i < t.eval ρ)) (tr φ (scons i ρ)).dual (by mem) ?_ ?_
      · exact Der.axF _ (by mem) (not_not.2 hi)
      · exact Der.tqF ((rk_tr φ _).mono hφ).dual (QF.dual (qf_tr φ _ hB))
          ((Tr_dual _).2 (fun h => hni ((tr_true φ _).1 h))) (by mem) (by omega)
  · rw [tr_ball_nB hB]
    exact finW3 (h := 2 * ℓ + 2) (by omega) (der_em ((rk_tr (ball t φ) ρ).mono hb) le_rfl)

end axioms

/-! ### Induction axioms -/

def indE (X : ℕ → Fml) : Fml := Fml.ex fun i => Fml.and (X i) (X (i + 1)).dual

theorem ind_core {r n ℓ : ℕ} (X : ℕ → Fml) (hX : ∀ i, RkLe (X i) ℓ) (hn : 2 * ℓ + 4 ≤ n) :
    Der r n W3 {Fml.or (X 0).dual (Fml.or (indE X) (Fml.all X))} := by
  have claim : ∀ i m, max n i ≤ m →
      Der r m (hI i (2 * ℓ)) (insert (X i) (insert (Fml.all X) (insert (indE X)
        (insert (Fml.or (indE X) (Fml.all X))
          (insert (X 0).dual {Fml.or (X 0).dual (Fml.or (indE X) (Fml.all X))}))))) := by
    intro i
    induction i with
    | zero =>
      intro m _
      rw [hI_zero]
      exact Der.ident (hX 0) (by mem) (by mem)
    | succ i ih =>
      intro m hm
      have d0 := ih m (by omega)
      have dand := Der.and (r := r) (n := m) (α := hI i (2 * ℓ + 1)) (A := X i) (B := (X (i + 1)).dual)
        (β₀ := hI i (2 * ℓ)) (β₁ := fin (2 * ℓ))
        (Γ := insert (Fml.and (X i) (X (i + 1)).dual) (insert (X (i + 1)) (insert (Fml.all X)
          (insert (indE X) (insert (Fml.or (indE X) (Fml.all X))
          (insert (X 0).dual {Fml.or (X 0).dual (Fml.or (indE X) (Fml.all X))}))))))
        (by mem) (by unfold Lt; rw [succ_hI]; exact Reach.refl _ _)
        (by unfold Lt; rw [succ_fin]; exact reach_fin_hI i (by omega) le_rfl)
        (d0.mono_set (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
        (Der.ident (hX (i + 1)) (by mem) (by mem))
      have dex := Der.ex (r := r) (n := m) (α := hI i (2 * ℓ + 2))
        (f := fun i => Fml.and (X i) (X (i + 1)).dual) i (by unfold indE; mem) (by omega)
        (by unfold Lt; rw [succ_hI]; exact Reach.refl _ _) dand
      exact dex.mono_height (reach_hI_step i (by omega))
  have dA := Der.all (r := r) (n := n) (α := W2) (f := X) (fun i => hI i (2 * ℓ)) (by mem)
    (fun i => lt_hI_W2 (le_max_right _ _) (by omega)) (fun i => claim i (max n i) le_rfl)
  have l1 : Lt n W2 (add W2 (fin 1)) := lt_add_self W2 (fin_ne_zero (by omega))
  have lj : ∀ j, Lt n (add W2 (fin j)) (add W2 (fin (j + 1))) :=
    fun j => Lt.add_left W2 (lt_fin (by omega))
  have d3 := Der.orr (A := indE X) (B := Fml.all X) (by mem) l1 dA
  have d2 := Der.orl (A := indE X) (B := Fml.all X) (by mem) (lj 1) d3
  have d1 := Der.orr (A := (X 0).dual) (B := Fml.or (indE X) (Fml.all X)) (by mem) (lj 2) d2
  have d0 := Der.orl (A := (X 0).dual) (B := Fml.or (indE X) (Fml.all X)) (by mem) (lj 3) d1
  refine d0.mono_height ((reach_add W2 (fin_reach n (by omega) W2 W2_notFin)).trans ?_)
  exact reach_W3 (k := 2) (by omega)

theorem tr_sigS (φ : Fm) (i : ℕ) (ρ : ℕ → ℕ) :
    tr (φ.subst sigS) (scons i ρ) = tr φ (scons (i + 1) ρ) := by
  rw [tr_subst]; congr 1; funext v; cases v <;> simp [sigS, tcons, Tm.eval]

theorem ax_ind {r ℓ n : ℕ} {ρ : ℕ → ℕ} (hn : 2 * ℓ + 4 ≤ n) (φ : Fm) (hs : (ind φ).size ≤ ℓ) :
    Der r n W3 {tr (ind φ) ρ} := by
  have hφ : φ.size ≤ ℓ := by simp only [ind, size] at hs; omega
  have e : tr (ind φ) ρ = Fml.or (tr φ (scons 0 ρ)).dual
      (Fml.or (indE fun i => tr φ (scons i ρ)) (Fml.all fun i => tr φ (scons i ρ))) := by
    simp only [ind, tr, tr_inst, tr_sigS, indE, Fml.dual, Fml.dual_dual, Tm.eval]
  rw [e]
  exact ind_core (fun i => tr φ (scons i ρ)) (fun i => (rk_tr φ _).mono hφ) hn

/-! ### Basic axioms -/

theorem size_alls (ψ : Fm) : ∀ k, (alls k ψ).size = ψ.size + k
  | 0 => rfl
  | k + 1 => by simp only [alls, size, size_alls ψ k]; omega

theorem tr_exs (θ : Fm) (ρ : ℕ → ℕ) : tr (exs θ) ρ = Fml.ex (fun i => tr θ (scons i ρ)) := by
  simp [exs, tr, Fml.dual, Fml.dual_dual]

theorem ax_basic {r : ℕ} {ψ : Fm}
    (hψ : (ψ.isB ∧ ∀ ρ, sat ψ ρ) ∨ ∃ θ, ψ = exs θ ∧ θ.isB ∧
       ∀ (ρ : ℕ → ℕ) (B : ℕ), (∀ v, ρ v ≤ B) → ∃ w ≤ B, sat θ (scons w ρ)) :
    ∀ k m (ρ : ℕ → ℕ), (∀ v, ρ v ≤ m) → Der r m (fin (ψ.size + k)) {tr (alls k ψ) ρ}
  | 0, m, ρ, hρ => by
    rcases hψ with ⟨hB, hsat⟩ | ⟨θ, rfl, hB, hw⟩
    · exact Der.tqF (rk_tr ψ ρ) (qf_tr ψ ρ hB) ((tr_true ψ ρ).2 (hsat ρ)) (Set.mem_singleton _)
        (by omega)
    · obtain ⟨w, hwB, hsat⟩ := hw ρ m hρ
      show Der r m _ {tr (exs θ) ρ}
      rw [tr_exs]
      have : (exs θ).size = θ.size + 3 := rfl
      rw [this]
      refine Der.mono_height ?_ (reach_fin (by omega : θ.size + 1 ≤ θ.size + 3 + 0))
      refine Der.exF (fun i => tr θ (scons i ρ)) w (by mem) hwB ?_
      exact Der.tqF (rk_tr θ _) (qf_tr θ _ hB) ((tr_true θ _).2 hsat) (by mem) le_rfl
  | k + 1, m, ρ, hρ => by
    show Der r m (fin (ψ.size + k + 1)) {Fml.all fun i => tr (alls k ψ) (scons i ρ)}
    refine Der.allF (fun i => tr (alls k ψ) (scons i ρ)) (by mem) (fun i => ?_)
    exact (ax_basic hψ k (max m i) (scons i ρ) (scons_le hρ)).mono_set
      (Set.singleton_subset_iff.2 (Set.mem_insert _ _))

/-! ### The embedding (Lemma B.4) -/

theorem size_pos' : ∀ φ : Fm, 1 ≤ φ.size
  | eq _ _ => by simp only [size]; omega
  | lt _ _ => by simp only [size]; omega
  | neg _ => by simp only [size]; omega
  | imp _ _ => by simp only [size]; omega
  | Fm.all _ => by simp only [size]; omega
  | ball _ _ => by simp only [size]; omega

theorem line_size {T : Fm → Prop} (p : Proof T) {j : ℕ} (hj : j < p.L) :
    (p.line j).size ≤ p.len :=
  Finset.single_le_sum (f := fun j => (p.line j).size) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hj)

theorem L_le_len {T : Fm → Prop} (p : Proof T) : p.L ≤ p.len := by
  calc p.L = ∑ _j ∈ Finset.range p.L, 1 := by simp
    _ ≤ p.len := Finset.sum_le_sum (fun j _ => size_pos' (p.line j))

/-- The length bound controls terms and heights. Only modus ponens needs the rank bound. -/
theorem embed_of_rank {T : Fm → Prop} (hT : ∀ φ, T φ → BasicOK φ ∨ ∃ ψ, φ = ind ψ) (p : Proof T)
    {ℓ : ℕ} (hℓ : p.len ≤ ℓ) {r : ℕ}
    (hr : ∀ i < p.L, ∀ ρ, RkLe (tr (p.line i) ρ) r) :
    ∀ j < p.L, ∀ n, 2 * ℓ + 12 ≤ n → ∀ ρ : ℕ → ℕ, (∀ v, ρ v ≤ n) →
      Der (r + 1) n (omul3 (j + 1)) {tr (p.line j) ρ} := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj n hn ρ hρ
  have hsz : (p.line j).size ≤ ℓ := (line_size p hj).trans hℓ
  have toLine : ∀ {Γ : Set Fml}, Der (r + 1) n W3 Γ → Der (r + 1) n (omul3 (j + 1)) Γ :=
    fun d => d.mono_height (reach_replicate n (fin 3) j)
  rcases p.valid j hj with hTj | hL | ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, hga⟩
  · apply toLine
    rcases hT _ hTj with ⟨k, ψ, he, hψ⟩ | ⟨ψ, hψ⟩
    · rw [he] at hsz ⊢
      rw [size_alls] at hsz
      exact finW3 (by omega) (ax_basic hψ k n ρ hρ)
    · rw [hψ] at hsz ⊢
      exact ax_ind (by omega) ψ hsz
  · apply toLine
    generalize p.line j = F at hL hsz ⊢
    cases hL with
    | a1 φ ψ => exact finW3 (by omega) (ax_a1 φ ψ hsz)
    | a2 φ ψ χ => exact finW3 (by omega) (ax_a2 φ ψ χ hsz)
    | a3 φ ψ => exact finW3 (by omega) (ax_a3 φ ψ hsz)
    | a4 φ t => exact ax_a4 (by omega) hρ φ t hsz
    | a5 φ ψ => exact finW3 (by omega) (ax_a5 φ ψ hsz)
    | e1 t => exact finW3 (by omega) (ax_e1 t)
    | e2 φ s t => exact finW3 (by omega) (ax_e2 φ s t hsz)
    | b1 t φ => exact finW3 (by omega) (ax_b1 t φ hsz)
    | b2 t φ => exact ax_b2 (by omega) hρ t φ hsz
  · -- modus ponens
    have da := ih a ha (by omega) n hn ρ hρ
    have db := ih b hb (by omega) n hn ρ hρ
    rw [hab] at db

    have db' := (Der.inv_or (A₀ := (tr (p.line a) ρ).dual) (A₁ := tr (p.line j) ρ) db).mono_set
      (Γ' := insert (tr (p.line a) ρ).dual {tr (p.line j) ρ}) (by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with h | h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h1 h2)
    exact Der.cut (tr (p.line a) ρ) r (hr a (by omega) ρ) (by omega) (lt_omul3 ha)
      (lt_omul3 hb) (da.mono_set (Set.singleton_subset_iff.2 (Set.mem_insert _ _))) db'
  · -- generalization
    rw [hga]
    exact Der.all (f := fun i => tr (p.line a) (scons i ρ)) (fun _ => omul3 (a + 1))
      (Set.mem_singleton _) (fun _ => lt_omul3 ha)
      (fun i => (ih a ha (by omega) (max n i) (by omega) (scons i ρ) (scons_le hρ)).mono_set
        (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))

theorem embed {T : Fm → Prop} (hT : ∀ φ, T φ → BasicOK φ ∨ ∃ ψ, φ = ind ψ) (p : Proof T)
    {ℓ : ℕ} (hℓ : p.len ≤ ℓ) :
    ∀ j < p.L, ∀ n, 2 * ℓ + 12 ≤ n → ∀ ρ : ℕ → ℕ, (∀ v, ρ v ≤ n) →
      Der (ℓ + 1) n (omul3 (j + 1)) {tr (p.line j) ρ} := by
  exact embed_of_rank hT p hℓ (r := ℓ) (fun i hi ρ =>
    (rk_tr _ ρ).mono ((line_size p hi).trans hℓ))

/-! ### Proposition 6.3 -/

/-- If a theory whose axioms are basic axioms and induction axioms proves `∃x δ` (`δ`
bounded) by a proof of length `≤ ℓ`, then `δ` has a witness `≤ F_{ε₀}(2ℓ+12)`. -/
theorem upper_bound {T : Fm → Prop} (hT : ∀ φ, T φ → BasicOK φ ∨ ∃ ψ, φ = ind ψ)
    (p : Proof T) {ℓ : ℕ} (hℓ : p.len ≤ ℓ) (hL : 0 < p.L) (δ : Fm) (hδ : δ.isB)
    (hlast : p.line (p.L - 1) = exs δ) (ρ : ℕ → ℕ) (hρ : ∀ v, ρ v ≤ 2 * ℓ + 12) :
    ∃ m ≤ Fe0 (2 * ℓ + 12), sat δ (scons m ρ) := by
  have d := embed hT p hℓ (p.L - 1) (by omega) (2 * ℓ + 12) le_rfl ρ hρ
  rw [hlast, tr_exs, show p.L - 1 + 1 = p.L by omega] at d
  have hLl : p.L ≤ ℓ := (L_le_len p).trans hℓ
  have d' := d.mono_height (reach_replicate_le (2 * ℓ + 12) (fin 3) hLl)
  obtain ⟨A, hA, hBT⟩ := upper_core (by omega) d' (by
    intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    exact Or.inr ⟨_, rfl, fun i => qf_tr δ _ hδ⟩)
  rw [Set.mem_singleton_iff] at hA
  subst hA
  obtain ⟨m, hm, ht⟩ := hBT
  exact ⟨m, hm, (tr_true δ _).1 ht⟩

/-! ### Peano arithmetic -/

/-- the axioms of `PA⁻` (Kaye, *Models of Peano Arithmetic*, §2.1) in `0, 1, +, ·, <`. -/
def PAbasic : List Fm := [
  alls 3 (eq (Tm.add (Tm.add (Tm.var 0) (Tm.var 1)) (Tm.var 2)) (Tm.add (Tm.var 0) (Tm.add (Tm.var 1) (Tm.var 2)))),
  alls 2 (eq (Tm.add (Tm.var 0) (Tm.var 1)) (Tm.add (Tm.var 1) (Tm.var 0))),
  alls 3 (eq (Tm.mul (Tm.mul (Tm.var 0) (Tm.var 1)) (Tm.var 2)) (Tm.mul (Tm.var 0) (Tm.mul (Tm.var 1) (Tm.var 2)))),
  alls 2 (eq (Tm.mul (Tm.var 0) (Tm.var 1)) (Tm.mul (Tm.var 1) (Tm.var 0))),
  alls 3 (eq (Tm.mul (Tm.var 0) (Tm.add (Tm.var 1) (Tm.var 2))) (Tm.add (Tm.mul (Tm.var 0) (Tm.var 1)) (Tm.mul (Tm.var 0) (Tm.var 2)))),
  alls 1 (eq (Tm.add (Tm.var 0) Tm.zero) (Tm.var 0)),
  alls 1 (eq (Tm.mul (Tm.var 0) Tm.zero) Tm.zero),
  alls 1 (eq (Tm.mul (Tm.var 0) Tm.one) (Tm.var 0)),
  alls 1 (neg (lt (Tm.var 0) (Tm.var 0))),
  alls 3 (imp (lt (Tm.var 0) (Tm.var 1)) (imp (lt (Tm.var 1) (Tm.var 2)) (lt (Tm.var 0) (Tm.var 2)))),
  alls 2 (imp (neg (lt (Tm.var 0) (Tm.var 1))) (imp (neg (eq (Tm.var 0) (Tm.var 1))) (lt (Tm.var 1) (Tm.var 0)))),
  alls 3 (imp (lt (Tm.var 0) (Tm.var 1)) (lt (Tm.add (Tm.var 0) (Tm.var 2)) (Tm.add (Tm.var 1) (Tm.var 2)))),
  alls 3 (imp (lt Tm.zero (Tm.var 2)) (imp (lt (Tm.var 0) (Tm.var 1)) (lt (Tm.mul (Tm.var 0) (Tm.var 2)) (Tm.mul (Tm.var 1) (Tm.var 2))))),
  alls 2 (exs (imp (lt (Tm.var 1) (Tm.var 2)) (eq (Tm.add (Tm.var 1) (Tm.var 0)) (Tm.var 2)))),
  alls 0 (lt Tm.zero Tm.one),
  alls 1 (imp (lt Tm.zero (Tm.var 0)) (imp (neg (lt Tm.one (Tm.var 0))) (eq (Tm.var 0) Tm.one))),
  alls 1 (imp (neg (eq (Tm.var 0) Tm.zero)) (lt Tm.zero (Tm.var 0)))]

/-- the axioms of `PA`: `PA⁻` and all induction axioms. -/
def PAax (φ : Fm) : Prop := φ ∈ PAbasic ∨ ∃ ψ, φ = ind ψ

theorem basic_univ (k : ℕ) (ψ : Fm) (hB : ψ.isB = true) (h : ∀ ρ, sat ψ ρ) :
    BasicOK (alls k ψ) := ⟨k, ψ, rfl, Or.inl ⟨hB, h⟩⟩

theorem PAbasic_ok : ∀ φ ∈ PAbasic, BasicOK φ := by
  intro φ h
  simp only [PAbasic, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; ring)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; ring)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; ring)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; ring)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; ring)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; ring)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; ring)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; ring)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; omega)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; omega)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; omega)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; omega)
  · exact basic_univ _ _ rfl (fun ρ => by
      simp only [sat, Tm.eval]
      intro h1 h2
      exact Nat.mul_lt_mul_of_pos_right h2 h1)
  · refine ⟨2, _, rfl, Or.inr ⟨_, rfl, rfl, fun ρ B hρ => ⟨ρ 1 - ρ 0, ?_, ?_⟩⟩⟩
    · have := hρ 1; omega
    · simp only [sat, Tm.eval, scons_zero, scons_succ]; omega
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; omega)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; omega)
  · exact basic_univ _ _ rfl (fun ρ => by simp only [sat, Tm.eval]; omega)

theorem PAax_ok : ∀ φ, PAax φ → BasicOK φ ∨ ∃ ψ, φ = ind ψ := by
  rintro φ (h | h)
  · exact Or.inl (PAbasic_ok φ h)
  · exact Or.inr h

/-- **Proposition 6.3 (Lean form).** A `PA`-proof of `∃x δ` (`δ` bounded, closed) of total
size `≤ ℓ` yields a witness `≤ F_{ε₀}(2ℓ+12)`. -/
theorem PA_upper (p : Proof PAax) {ℓ : ℕ} (hℓ : p.len ≤ ℓ) (hL : 0 < p.L) (δ : Fm)
    (hδ : δ.isB) (hlast : p.line (p.L - 1) = exs δ) :
    ∃ m ≤ Fe0 (2 * ℓ + 12), sat δ (scons m (fun _ => 0)) :=
  upper_bound PAax_ok p hℓ hL δ hδ hlast _ (fun _ => Nat.zero_le _)

end PA
end MetaGrowth.Hardy
