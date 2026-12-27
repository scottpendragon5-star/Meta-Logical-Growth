import MetaGrowth.PredicateTrace

/-! Both obstructions on one segment, even after excluding rows.
The dependence on the number r of exclusions is singly exponential
for a fixed count threshold. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic Fm

def limit (k r A : ℕ) := (8 * 2^r * factor (k+2) * 16)^exponent k * A^(exponent k-1)

theorem limit_zero (r A : ℕ) : limit 0 r A = 2048^4 * 16^r * A^3 := by
  change (8 * 2^r * 16 * 16)^4 * A^3 = _
  rw [show 8 * 2^r * 16 * 16 = 2048*2^r by omega,mul_pow,← pow_mul,Nat.mul_comm r 4,pow_mul]
  rfl

private theorem radius {n A c k s r a : ℕ} (hc : 1 ≤ c) (b : c ≤ A*n)
    (cost : a^exponent k*(16*c) ≤ (factor (k+2)*(16*c))^exponent k*(s+1))
    (threshold : limit k r A * (s+1) ≤ n) :
    8*2^r*a ≤ n := by
  by_contra! small
  let e := exponent k
  let d := 8*2^r
  let F := factor (k+2)
  have pe : 0 < e := lt_of_lt_of_le (by decide) (exponent_ge k)
  have v : n^e*c < (d*F*16*c)^e*(s+1) := by
    calc
      n^e*c < (d*a)^e*(16*c) := Nat.mul_lt_mul_of_lt_of_le
        (Nat.pow_lt_pow_left small pe.ne') (by omega) (by omega)
      _ = d^e*(a^e*(16*c)) := by rw [mul_pow,Nat.mul_assoc]
      _ ≤ d^e*((F*(16*c))^e*(s+1)) := Nat.mul_le_mul_left _ cost
      _ = _ := by rw [← Nat.mul_assoc,← mul_pow,show d*(F*(16*c)) = d*F*16*c by simp only [Nat.mul_assoc]]
  have u : n^e < (d*F*16)^e*c^(e-1)*(s+1) := by
    rw [mul_pow,show c^e = c^(e-1)*c by rw [← pow_succ]; congr 1; omega] at v
    exact Nat.lt_of_mul_lt_mul_right (a := c) (v.trans_eq (by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]))
  have g := u.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left b (e-1))))
  rw [mul_pow A n,show n^e = n^(e-1)*n by rw [← pow_succ]; congr 1; omega] at g
  exact threshold.not_gt (Nat.lt_of_mul_lt_mul_left (a := n^(e-1)) (g.trans_eq (by
    change _ = n^(e-1)*((d*F*16)^e*A^(e-1)*(s+1)); simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm])))

namespace Plan
variable {p : Lines} (w : Plan p) {δ : Fm} {n A : ℕ}
  (hb : δ.isB) (hl : 0 < p.L) (he : p.line (p.L-1) = Formula.embed (exs δ))
  (hw : ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z)
  (budget : total p p.L ≤ A*n)

include w hb hl he hw budget in
theorem joint (E : Finset ℕ) {k s : ℕ}
    (hk : limit k E.card A ≤ n) (hs : limit 0 E.card A*(s+1) ≤ n) :
    ∃ i l, w.Trace E i l ∧ k < l.length ∧ s < l.sum := by
  let c := total p p.L
  have hc : 1 ≤ c := hl.trans_le (count_le p)
  have hA : 1 ≤ A := by
    by_contra! u
    rw [show A = 0 by omega,zero_mul] at budget
    unfold c at hc; omega
  have hg : 64*A ≤ limit 0 E.card A := by
    rw [limit_zero]
    have := Nat.one_le_pow E.card 16 (by decide)
    exact Nat.mul_le_mul (by omega) (Nat.le_self_pow (by decide) _)
  have hn : 32 ≤ n := by
    have := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hs
    omega
  have base : n ≤ 2*c+4 := by
    by_contra! e
    obtain ⟨z,hz,v⟩ := small_witness p δ hb hl he (k := n+1) (n := n)
      (by unfold c at e; omega) (by unfold c at e; omega)
    exact hz.not_ge (hw _ v)
  have num : total p p.L + 7 ≤ 2^n := by
    have := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hs
    have v := Nat.mul_le_mul_right n (show 64*A ≤ n by omega)
    rw [Nat.mul_assoc] at v
    have h := pow_bound n hn
    rw [pow_succ] at h
    omega
  have st : s+1 ≤ 16*c := by
    have := (Nat.le_mul_of_pos_left _ (show 0 < limit 0 E.card A by omega)).trans hs
    omega
  by_contra! bad
  obtain ⟨B,_,b,v⟩ := band_cover _ (w.cost _ le_rfl) (show 0+1 ≤ 16*c by omega) (k+2)
  obtain ⟨C,_,u,g⟩ := band_cover _ (w.cost _ le_rfl) st (0+2)
  have b1 := radius (k := k) (r := E.card) (s := 0) hc budget v (by simpa using hk)
  have b2 := radius (k := 0) hc budget g hs
  obtain ⟨U,hU,cap⟩ := w.trace_cover E (k := k) (s := s)
    (fun i l h => or_iff_not_imp_left.mpr (fun h' => bad i l h (Nat.lt_of_not_ge h'))) b u
  have rank : 2*U.card+16 ≤ n := by
    rw [Nat.mul_add] at hU
    rw [Nat.mul_assoc] at b1 b2
    omega
  obtain ⟨z,hz,h⟩ := w.exact_witness cap hb hl he rank num
  exact hz.not_ge (hw z h)

include w hb hl he hw budget in
theorem outside (E : Finset ℕ) (hn : 2048^4*16^E.card*A^3 ≤ n) :
    ∃ j, ∃ hj : j < p.L, ∃ a z, (w j hj).Edge a z ∧ j ∉ E ∧ 0 < z := by
  rw [← limit_zero] at hn
  obtain ⟨i,l,h,u,_⟩ := w.joint hb hl he hw budget E (k := 0) (s := 0) hn (by simpa using hn)
  suffices ∀ i l, w.Trace E i l → 0 < l.length →
      ∃ j, ∃ hj : j < p.L, ∃ a z, (w j hj).Edge a z ∧ j ∉ E ∧ 0 < z from this _ _ h u
  intro j t v
  induction v with
  | start => simp
  | @step j a z l hj e _ ih =>
    split
    · exact ih
    · rename_i g
      exact fun _ => ⟨j,hj,a,z,e,(not_or.mp g).2,Nat.pos_of_ne_zero (not_or.mp g).1⟩

include w hb hl he hw budget in
theorem simultaneous (E : Finset ℕ) {k s : ℕ}
    (many : 2^(2^(2*k+A+E.card+7)) ≤ n)
    (deep : 2048^4*16^E.card*A^3*(s+1) ≤ n) :
    ∃ i l, w.Trace E i l ∧ k < l.length ∧ s < l.sum := by
  have hA : 1 ≤ A := by
    by_contra! u
    rw [show A = 0 by omega,zero_mul] at budget
    have := count_le p
    omega
  apply w.joint hb hl he hw budget
  · unfold limit
    rw [show 8*2^E.card*factor (k+2)*16 = scale k*2^(E.card+1) by
      rw [pow_succ]; unfold scale; ring]
    exact (shifted_threshold k A (E.card+1) hA).trans (by
      rw [show 2*k+A+(E.card+1)+6 = 2*k+A+E.card+7 by omega]; exact many)
  · rwa [limit_zero]

noncomputable def positiveRows : Finset ℕ := by
  classical
  exact (Finset.range p.L).filter fun j =>
    ∃ hj : j < p.L, ∃ a z, (w j hj).Edge a z ∧ 0 < z

include w hb hl he hw budget in
theorem log_rows : n < 2048^4*16^w.positiveRows.card*A^3 := by
  classical
  by_contra! h
  obtain ⟨j,hj,a,z,e,out,pos⟩ := w.outside hb hl he hw budget _ h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hj,a,z,e,pos⟩)

end Plan
end MetaGrowth.Hardy.PA.PredicateRule
