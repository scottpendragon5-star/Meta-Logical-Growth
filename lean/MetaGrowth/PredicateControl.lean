import MetaGrowth.PredicateRule

/-! Backward substitution costs at most a multiplicative size factor
and an additive logical height increment along each dependency path. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic Compact
open Upper.Schematic.Formula

theorem sub_size (a : Fm) (σ : ℕ → Tm) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ i, (σ i).size ≤ k) : (a.subst σ).size ≤ a.size*k := by
  have tm (t : Tm) (τ : ℕ → Tm) (e : ∀ i, (τ i).size ≤ k) :
      (t.subst τ).size ≤ t.size*k := by
    induction t with
    | var i => simpa [Tm.size,Tm.subst] using e i
    | _ => simp only [Tm.subst,Tm.size,Nat.add_mul,one_mul]; omega
  have under (τ : ℕ → Tm) (e : ∀ i, (τ i).size ≤ k) : ∀ i, (lift τ i).size ≤ k := by
    intro i
    cases i with
    | zero => exact hk
    | succ i => simpa only [lift,Tm.size_shift] using e i
  induction a generalizing σ with
  | eq s t | lt s t =>
    have := tm s σ h
    have := tm t σ h
    simp only [Fm.subst,Fm.size,Nat.add_mul,one_mul]; omega
  | neg a ih => have := ih σ h; simp only [Fm.subst,Fm.size,Nat.add_mul,one_mul]; omega
  | imp a b i j =>
    have := i σ h
    have := j σ h
    simp only [Fm.subst,Fm.size,Nat.add_mul,one_mul]; omega
  | all a ih =>
    have := ih _ (under _ h)
    simp only [Fm.subst,Fm.size,Nat.add_mul,one_mul]; omega
  | ball t a ih =>
    have := ih _ (under _ h)
    have := tm t σ h
    simp only [Fm.subst,Fm.size,Nat.add_mul,Nat.two_mul]; omega

theorem realize_size (r : Pred2) (a : Formula) :
    (realize r a).size ≤ mass a * r.val.size := by
  have p := size_pos' r.val
  induction a with
  | atom t =>
    have h := t.size_pos
    have u : ∀ i, (args t i).size ≤ t.size := by
      intro i
      match i with
      | 0 | 1 | 2 | _+3 => simp [args,tcons,Tm.size,h]
    rw [Nat.mul_comm]
    exact (sub_size _ _ h u).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  | eq s t | lt s t => exact Nat.le_mul_of_pos_right _ p
  | ball t a ih =>
    have := Nat.le_mul_of_pos_right t.size p
    simp only [realize,Fm.size,mass,Nat.add_mul,Nat.two_mul]; omega
  | _ => simp only [realize,Fm.size,mass,Nat.add_mul,one_mul]; omega

theorem realize_ht (r : Pred2) (a : Formula) : ht (realize r a) ≤ mass a + ht r.val := by
  induction a <;> simp only [realize,posAt,plug,ht_sub,ht,mass] <;> omega

theorem rank_ht (a : Fm) : rank a ≤ 2 * ht a := by
  induction a <;> simp only [rank,ht] <;> first | omega | split <;> omega

def Fits (r : Pred2) (d : ℕ) :=
  r.val.size ≤ 2^d ∧ ht r.val ≤ d

theorem Fits.mono {r : Pred2} {d k : ℕ} (u : Fits r d) (e : d ≤ k) : Fits r k :=
  ⟨u.1.trans (Nat.pow_le_pow_right (by decide) e),u.2.trans e⟩

theorem expand {r : Pred2} {d : ℕ} (h : Fits r d) (a : Formula) :
    (realize r a).size ≤ 2^(mass a+d) ∧ ht (realize r a) ≤ mass a+d := by
  rw [pow_add]
  exact ⟨(realize_size r a).trans (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) h.1),
    (realize_ht r a).trans (Nat.add_le_add_left h.2 _)⟩

theorem transfer {r : Pred2} {d : ℕ} (h : Fits r d) (a : Formula) :
    Fits (unary (realize r a)) (mass a+d) := by
  have w : ∀ i, (args (.var 0) i).size = 1 := by
    intro i; match i with
    | 0 | 1 | 2 | _+3 => rfl
  unfold Fits unary
  simp only [ren_size _ _ w,ht_sub]
  exact expand h a

end MetaGrowth.Hardy.PA.PredicateRule
