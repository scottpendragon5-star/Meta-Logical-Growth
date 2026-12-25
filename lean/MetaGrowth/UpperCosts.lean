import MetaGrowth.UpperPack

/-!
# Bounds on the formulas in the four open templates

The fixed-formula estimate in HilbertLinear doubles the constant under
a binder. The renamings used here must instead work uniformly on arbitrary
two-slot predicates, so we control the weight of each variable directly.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Fm Compact Build

def light (σ : ℕ → Tm) := ∀ i, tw (σ i) ≤ i+1 ∧ (σ i).size = 1

theorem light_lift {σ : ℕ → Tm} (hs : light σ) : light (lift σ) := by
  intro i
  cases i with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ i =>
    obtain ⟨h1,h2⟩ := hs i
    change tw (σ i).shift ≤ i+1+1 ∧ (σ i).shift.size = 1
    rw [Tm.size_shift,h2]
    cases e : σ i <;> rw [e] at h1 h2 <;>
      simp only [tw,Tm.size,Tm.shift,Tm.subst] at h1 h2 ⊢
    · exact ⟨by omega,True.intro⟩
    · exact ⟨by omega,True.intro⟩
    · exact ⟨by omega,True.intro⟩
    · rename_i s t; have := s.size_pos; omega
    · rename_i s t; have := s.size_pos; omega

theorem light_weight (a : Fm) {σ : ℕ → Tm} (hs : light σ) :
    wt (a.subst σ) ≤ wt a := by
  have tm (t : Tm) {τ : ℕ → Tm} (h : light τ) : tw (t.subst τ) ≤ tw t := by
    induction t with
    | var i => exact (h i).1
    | _ => simp only [Tm.subst,tw]; omega
  induction a generalizing σ with
  | eq s t | lt s t =>
    simp only [subst,wt]; have := tm s hs; have := tm t hs; omega
  | neg a ih => simp only [subst,wt]; have := ih hs; omega
  | imp a b ha hb => simp only [subst,wt]; have := ha hs; have := hb hs; omega
  | all a ih => simp only [subst,wt]; have := ih (light_lift hs); omega
  | ball t a ih =>
    simp only [subst,wt]; have := tm t hs; have := ih (light_lift hs); omega

theorem pos_cost (p : Pred2) : wt (posAt p (.var 0)) ≤ wt p.val := by
  apply light_weight
  intro i
  match i with
  | 0 | 1 | 2 | _+3 => simp [tcons,tw,Tm.size]

theorem neg_cost (p : Pred2) : wt (negAt p (.var 0)) ≤ wt p.val := by
  apply light_weight
  intro i
  match i with
  | 0 | 1 | 2 | _+3 => simp [tcons,tw,Tm.size]

theorem state_cost (l : Language) : Linear price (state l) := by
  have p : Linear price (fun a => posAt a (.var 0)) :=
    ⟨1,fun a => by rw [Nat.one_mul]; exact Nat.succ_le_succ (pos_cost a)⟩
  have n : Linear price (fun a => negAt a (.var 0)) :=
    ⟨1,fun a => by rw [Nat.one_mul]; exact Nat.succ_le_succ (neg_cost a)⟩
  have fixed := Linear.const (w := price) (fun a => Nat.succ_pos _)
  have hh : Linear price hyp :=
    ((p.not.arr n).arr (n.arr p.not).not).not.forallF
  have hp : Linear price (prog l) :=
    ((fixed _).arr (((fixed _).arr p).forallF.arr p)).forallF
  exact (hh.arr hp.not).not

theorem next_cost (l : Language) : Linear price (fun p => state l (next l p)) := by
  obtain ⟨c,h⟩ := state_cost l
  let g := syntaxData l
  let d := wt (accept g) + wt (usePrev g) + 124
  refine ⟨c*d,fun p => (h (next l p)).trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  change wt (step g p.val) + 1 ≤ d * (wt p.val + 1)
  rw [step_weight,Nat.mul_succ]
  have := Nat.mul_le_mul_right (wt p.val) (by unfold d; omega : 1 ≤ d)
  rw [Nat.one_mul] at this
  unfold d at *
  omega

theorem down_cost (l : Language) :
    Linear pairPrice (fun x => down l x.1 (x.2+1)) ∧
    Linear price (fun p => down l p 0) := by
  constructor
  · refine ⟨12,fun x => ?_⟩
    simp only [down,wt,tw,address_weight,pairPrice,price]
    have := pos_cost x.1
    omega
  · refine ⟨8,fun p => ?_⟩
    simp only [down,wt,tw,address_weight,price]
    have := pos_cost p
    omega

end MetaGrowth.Hardy.PA.Upper
