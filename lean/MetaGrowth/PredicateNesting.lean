import MetaGrowth.PredicateNecessity

/-! Double-logarithmic nesting is necessary for linear cost.
Use integer thresholds to avoid real logarithms and rounding conventions. -/
namespace MetaGrowth.Hardy.PA.PredicateRule

theorem shifted_threshold (k A r : ℕ) (hA : 1 ≤ A) :
    (scale k*2^r)^exponent k * A^(exponent k-1) ≤ 2^(2^(2*k+A+r+6)) := by
  have h (i : ℕ) : i+4 ≤ 4*2^i := by
    have := Nat.lt_two_pow_self (n := i)
    omega
  have hs : scale k ≤ 2^(2*k+10) := by
    unfold scale factor
    have u := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (h k) 2)
    rw [show 2*k+10 = k*2+10 by omega,pow_add,pow_mul]
    exact u.trans (by rw [mul_pow]; ring_nf; omega)
  have ha : scale k*2^r*A ≤ 2^(2*k+10+r+A) := by
    rw [pow_add, pow_add 2 (2*k+10) r]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hs) (Nat.le_of_lt Nat.lt_two_pow_self)
  have he : 2*k+10+r+A ≤ 2^(k+A+r+4) := by
    have := Nat.lt_two_pow_self (n := k+A+r)
    rw [pow_add 2 (k+A+r) 4]
    omega
  have hb : (2*k+10+r+A)*exponent k ≤ 2^(2*k+A+r+6) := by
    rw [show 2*k+A+r+6 = k+A+r+4+(k+2) by omega,pow_add]
    exact Nat.mul_le_mul_right _ he
  calc
    _ ≤ (scale k*2^r)^exponent k * A^exponent k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (Nat.sub_le _ _))
    _ = (scale k*2^r*A)^exponent k := (mul_pow _ _ _).symm
    _ ≤ (2^(2*k+10+r+A))^exponent k := Nat.pow_le_pow_left ha _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hb

theorem threshold_bound (k A : ℕ) (hA : 1 ≤ A) :
    (scale k)^exponent k * A^(exponent k-1) ≤ 2^(2^(2*k+A+6)) := by
  simpa using shifted_threshold k A 0 hA

theorem Plan.double_log_nesting {p : Lines} (w : Plan p) {δ : Fm} {n A k : ℕ}
    (hb : δ.isB) (hl : 0 < p.L) (he : p.line (p.L-1) = Upper.Schematic.Formula.embed (exs δ))
    (hw : ∀ z, Fm.sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z)
    (budget : total p p.L ≤ A*n) (large : 2^(2^(2*k+A+6)) ≤ n) :
    ∃ j x, w.Segment Plan.count j x ∧ k < x := by
  have hA : 1 ≤ A := by
    have := count_le p
    by_contra! u
    rw [show A = 0 by omega,zero_mul] at budget
    omega
  have hn : 32 ≤ n := by
    have u := Nat.lt_two_pow_self (n := 2*k+A+6)
    exact (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 5 ≤ 2^(2*k+A+6) by omega)).trans large
  exact w.nesting_required hn hb hl he hw budget k ((threshold_bound k A hA).trans large)

end MetaGrowth.Hardy.PA.PredicateRule
