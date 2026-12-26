import MetaGrowth.UpperRise

/-!
# Uniform predicate substitution for a fixed PA(P) proof

PA(P) has one new unary letter. Induction, equality and the bounded
quantifier axioms allow formulas with that letter. The lemma realize_sub
checks capture avoidance. The size argument is uniform even for a large
substituted formula and binary-variable costs dominated by Build.wt.
-/
namespace MetaGrowth.Hardy.PA.Upper.Schematic
open Build Fm Compact Quadratic

inductive Formula where
  | eq (s t : Tm)
  | lt (s t : Tm)
  | atom (t : Tm)
  | neg (a : Formula)
  | imp (a b : Formula)
  | all (a : Formula)
  | ball (t : Tm) (a : Formula)

namespace Formula

def embed : Fm → Formula
  | .eq s t => .eq s t
  | .lt s t => .lt s t
  | .neg a => .neg (embed a)
  | .imp a b => .imp (embed a) (embed b)
  | .all a => .all (embed a)
  | .ball t a => .ball t (embed a)

def realize (p : Pred2) : Formula → Fm
  | .eq s t => .eq s t
  | .lt s t => .lt s t
  | .atom t => posAt p t
  | .neg a => .neg (realize p a)
  | .imp a b => .imp (realize p a) (realize p b)
  | .all a => .all (realize p a)
  | .ball t a => .ball t (realize p a)

def sub (σ : ℕ → Tm) : Formula → Formula
  | .eq s t => .eq (s.subst σ) (t.subst σ)
  | .lt s t => .lt (s.subst σ) (t.subst σ)
  | .atom t => .atom (t.subst σ)
  | .neg a => .neg (sub σ a)
  | .imp a b => .imp (sub σ a) (sub σ b)
  | .all a => .all (sub (lift σ) a)
  | .ball t a => .ball (t.subst σ) (sub (lift σ) a)

theorem realize_embed (p : Pred2) (a : Fm) : realize p (embed a) = a := by
  induction a <;> simp only [realize,embed, *]

theorem realize_sub (p : Pred2) (σ : ℕ → Tm) (a : Formula) :
    realize p (sub σ a) = (realize p a).subst σ := by
  induction a generalizing σ <;> simp only [sub,realize,subst,posAt,plug_sub,Tm.subst, *]

def inst (a : Formula) (t : Tm) := sub (tcons t Tm.var) a
def up (a : Formula) := sub Build.inc a
def inductionAx (a : Formula) :=
  imp (a.inst .zero) (imp (all (imp a (sub sigS a))) (all a))

theorem realize_inst (p : Pred2) (a : Formula) (t : Tm) :
    realize p (a.inst t) = (realize p a).inst t := realize_sub _ _ _

theorem realize_up (p : Pred2) (a : Formula) :
    realize p a.up = (realize p a).shift := realize_sub _ _ _

theorem realize_ind (p : Pred2) (a : Formula) :
    realize p a.inductionAx = ind (realize p a) := by
  simp only [inductionAx,realize,realize_inst,realize_sub,ind]

/-- An index can travel under arbitrarily many binders in the input.
Each lift adds one to each of the remaining free variable labels. -/
private theorem shift_growth (t : Tm) (n : ℕ) :
    tw (Tm.shift^[n] t) ≤ (n+1) * tw t := by
  have one (u : Tm) : tw u.shift ≤ tw u + u.size := by
    induction u <;> simp_all only [Tm.shift,Tm.subst,tw,Tm.size] <;> omega
  have sz (k : ℕ) : (Tm.shift^[k] t).size = t.size := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Tm.size_shift,ih]
  have h : t.size ≤ tw t := by
    clear sz
    induction t <;> simp only [tw,Tm.size] <;> omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul]
    have e := one (Tm.shift^[n] t)
    rw [sz] at e
    omega

def Safe (σ : ℕ → Tm) (k : ℕ) :=
  ∀ i j, tw (Tm.shift^[j] (σ i)) ≤ k * (i+j+1)

theorem Safe.under {σ : ℕ → Tm} {k : ℕ} (h : Safe σ k) (hk : 1 ≤ k) :
    Safe (lift σ) k := by
  intro i j
  cases i with
  | zero =>
    have e (n : ℕ) : Tm.shift^[n] (.var 0) = .var n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
    rw [lift,e,tw,Nat.zero_add]
    exact Nat.le_mul_of_pos_left _ hk
  | succ i =>
    rw [lift,← Function.iterate_succ_apply,Nat.succ_add]
    exact h i (j+1)

theorem safe_weight (a : Fm) {k : ℕ} (hk : 1 ≤ k) (σ : ℕ → Tm) (h : Safe σ k) :
    wt (a.subst σ) ≤ k * wt a := by
  have tm (t : Tm) {τ : ℕ → Tm} (ht : Safe τ k) : tw (t.subst τ) ≤ k * tw t := by
    induction t with
    | var i => exact ht i 0
    | _ => simp only [Tm.subst,tw,Nat.mul_add,Nat.mul_one]; omega
  induction a generalizing σ with
  | eq s t | lt s t =>
    have := tm s h; have := tm t h
    simp only [subst,wt,Nat.mul_add,Nat.mul_one]; omega
  | neg a ih =>
    have := ih _ h; simp only [subst,wt,Nat.mul_add,Nat.mul_one]; omega
  | imp a b ha hb =>
    have := ha _ h; have := hb _ h; simp only [subst,wt,Nat.mul_add,Nat.mul_one]; omega
  | all a ih =>
    have := ih _ (h.under hk); simp only [subst,wt,Nat.mul_add,Nat.mul_one]; omega
  | ball t a ih =>
    have := ih _ (h.under hk); have := tm t h; simp only [subst,wt,Nat.mul_add]; omega

theorem atom_linear (t : Tm) : Linear price (fun p => posAt p t) := by
  refine ⟨?_,at_local t .zero .zero⟩
  let k := tw t + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  let σ := tcons t (tcons .zero (tcons .zero (fun _ => .zero)))
  have h : Safe σ k := by
    intro i j
    have hh : tw (σ i) ≤ k := by
      match i with
      | 0 | 1 | 2 | _+3 => simp [σ,tcons,k,tw]
    refine (shift_growth _ _).trans ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul hh (by omega)
  refine ⟨k,fun p => ?_⟩
  change wt (p.val.subst σ) + 1 ≤ k * (wt p.val + 1)
  rw [Nat.mul_succ]
  exact Nat.add_le_add (safe_weight p.val hk _ h) hk

theorem linear (a : Formula) : Linear price (fun p => realize p a) := by
  induction a with
  | atom t => exact atom_linear t
  | eq s t => exact Linear.const Rise.hw (.eq s t)
  | lt s t => exact Linear.const Rise.hw (.lt s t)
  | neg a ih => exact ih.not
  | imp a b ha hb => exact ha.arr hb
  | all a ih => exact ih.forallF
  | ball t a ih =>
    refine ⟨?_,fun R h σ => Dag.BF.ball (.const _) (ih.2 R h (lift σ))⟩
    obtain ⟨k,hk⟩ := ih.1
    refine ⟨k + (tw t + 2),fun p => ?_⟩
    have h1 : wt (realize p a) + 1 ≤ k * price p := hk p
    have h := Nat.le_mul_of_pos_right (tw t + 2) (Rise.hw p)
    rw [Nat.add_mul]
    simp only [realize,wt]
    omega

end Formula
end MetaGrowth.Hardy.PA.Upper.Schematic
