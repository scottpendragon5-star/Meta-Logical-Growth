import MetaGrowth.PredicatePath

/-! A necessary condition on *every* routing of an unrestricted proof.
No numerical bound on the substitution bodies is assumed. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic Fm

def exponent (k : ℕ) := 2^(k+2)
def scale (k : ℕ) := 64 * factor (k+2)

theorem exponent_ge (k : ℕ) : 4 ≤ exponent k :=
  Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ k+2 by omega)

theorem scale_ge (k : ℕ) : 64 ≤ scale k :=
  Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))

private theorem coarse {k n c s : ℕ} (hc : 1 ≤ c) (hn : n ≤ 2*c+4)
    (bad : 16*c < s+1 ∨ n*n ≤ 2*c+2) :
    n^exponent k*c < (scale k*c)^exponent k*(s+1) := by
  have h := Nat.mul_le_mul_right c (scale_ge k)
  have a : n < scale k*c := by omega
  have e := exponent_ge k
  rcases bad with t|t
  · exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left a (by omega)) (by omega) (by omega)
  · let d := exponent k - 2
    have b : n^2*c < (scale k*c)^2 := by
      rw [pow_two,pow_two]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right c t)
        (Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega))
    rw [show exponent k = 2+d by unfold d; omega,pow_add,pow_add]
    calc
      _ = n^2*c*n^d := by ac_rfl
      _ < (scale k*c)^2*(scale k*c)^d :=
        Nat.mul_lt_mul_of_lt_of_le b (Nat.pow_le_pow_left a.le d)
          (Nat.one_le_pow _ _ (by omega))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

namespace Route
variable {p : Lines} {k s : ℕ} (w : Route p k s)

include w in
theorem tradeoff {δ : Fm} {n : ℕ} (hn : 32 ≤ n) (hb : δ.isB)
    (hl : 0 < p.L) (he : p.line (p.L-1) = Formula.embed (exs δ))
    (hw : ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z) :
    n^exponent k * total p p.L < (scale k * total p p.L)^exponent k * (s+1) := by
  let c := total p p.L
  have hc : 1 ≤ c := hl.trans_le (count_le p)
  have base : n ≤ 2*c+4 := by
    by_contra! e
    obtain ⟨z,hz,v⟩ := small_witness p δ hb hl he (k := n+1) (n := n)
      (by unfold c at e; omega) (by unfold c at e; omega)
    exact hz.not_ge (hw _ v)
  by_cases hs : s+1 ≤ 16*c
  · by_cases num : c+7 ≤ 2^n
    · obtain ⟨A,_,cap,cost⟩ := band_cover _ (w.labels_cost _ le_rfl) hs (k+2)
      have h : n < 4*A.card := by
        by_contra! bad
        obtain ⟨z,hz,v⟩ := w.path_witness cap hb hl he (n := n) (by omega) num
        exact hz.not_ge (hw _ v)
      have pos : 0 < exponent k := lt_of_lt_of_le (by decide) (exponent_ge k)
      calc
        n^exponent k*c < (4*A.card)^exponent k*(16*c) :=
          Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left h pos.ne') (by omega) (by omega)
        _ = 4^exponent k*(A.card^exponent k*(16*c)) := by rw [mul_pow,Nat.mul_assoc]
        _ ≤ 4^exponent k*((factor (k+2)*(16*c))^exponent k*(s+1)) :=
          Nat.mul_le_mul_left _ cost
        _ = (scale k*c)^exponent k*(s+1) := by
          rw [← Nat.mul_assoc,← mul_pow,show 4*(factor (k+2)*(16*c)) = scale k*c by
            unfold scale; ring]
    · have h := pow_bound n hn
      rw [pow_succ] at h
      exact coarse hc base (.inr (by omega))
  · exact coarse hc base (.inl (by omega))

include w in
theorem path_lower {δ : Fm} {n : ℕ} (hn : 32 ≤ n) (hb : δ.isB)
    (hl : 0 < p.L) (he : p.line (p.L-1) = Formula.embed (exs δ))
    (hw : ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z) :
    n^exponent k < (scale k)^exponent k * (total p p.L)^(exponent k - 1) * (s+1) := by
  have h := w.tradeoff hn hb hl he hw
  have := exponent_ge k
  rw [mul_pow,show (total p p.L)^exponent k =
    (total p p.L)^(exponent k-1) * total p p.L by rw [← pow_succ]; congr 1; omega] at h
  exact Nat.lt_of_mul_lt_mul_right (a := total p p.L) (h.trans_eq (by ring))

include w in
theorem linear_obstruction {δ : Fm} {n A : ℕ} (hn : 32 ≤ n) (hb : δ.isB)
    (hl : 0 < p.L) (he : p.line (p.L-1) = Formula.embed (exs δ))
    (hw : ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z)
    (budget : total p p.L ≤ A*n) :
    n < (scale k)^exponent k * A^(exponent k-1) * (s+1) := by
  have h := w.path_lower hn hb hl he hw
  have g := h.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left budget (exponent k-1))))
  have := exponent_ge k
  rw [mul_pow,show n^exponent k = n^(exponent k-1)*n by rw [← pow_succ]; congr 1; omega] at g
  exact Nat.lt_of_mul_lt_mul_left (a := n^(exponent k-1)) (g.trans_eq (by ring))

end Route
end MetaGrowth.Hardy.PA.PredicateRule
