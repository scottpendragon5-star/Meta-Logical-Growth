import MetaGrowth.BitSpectrum

/-!
# Equivalent optimization formula and a counterexample at exponent 1/2

The minimum over candidate record counts agrees up to uniform factors
with the inverse scale. Multiplying the structural optimum by log n can
overcharge by an unbounded factor even for a square-root cap.
-/
namespace MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
open Spectrum
noncomputable section

variable {f : ℕ → ℕ} {m : Mode} {n d : ℕ}

def estimate (m : Mode) (f : ℕ → ℕ) (n d : ℕ) :=
  d + (n+n*n/f d)*rate m d

theorem estimate_lower (h : General.Rule f) (hn : 1 ≤ n) (e : n ≤ d) :
    scale m h n ≤ 2*estimate m f n d := by
  have hb := h.pos (hn.trans e)
  have w : rate m (n+1) ≤ 2*rate m d := by
    have := width_factor m (show n+1 ≤ 2^1*d by omega)
    have := positive m d
    omega
  let z := estimate m f n d
  have dz : d ≤ z := Nat.le_add_right _ _
  have b : (n+n*n/f d)*rate m d ≤ z := Nat.le_add_left _ _
  have v : (n+n*n/f d)*rate m (n+1) ≤ 2*z := by
    refine (Nat.mul_le_mul_left _ w).trans ?_
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ b
  apply (scale_le h).mpr
  refine ⟨(Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans v,?_⟩
  have u : n*n ≤ (n+n*n/f d)*f d := by
    have a := Nat.lt_mul_div_succ (n*n) hb
    rw [Nat.mul_comm (f d)] at a
    exact a.le.trans (Nat.mul_le_mul_right _ (by omega))
  change _ ≤ 2*z*f (2*z)
  refine (Nat.mul_le_mul_right _ u).trans ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul v (h.mono (by omega))

theorem estimate_upper (m : Mode) (h : General.Rule f) (hn : 1 ≤ n) :
    estimate m f n (scale m h n) ≤ 7*scale m h n := by
  let d := scale m h n
  have hb := h.pos (hn.trans (index_le m h n))
  have v : (n+n*n/f d)*rate m (n+1) ≤ 2*d := by
    obtain ⟨l,q⟩ := fits m h n
    have u : n*n/f d*rate m (n+1) ≤ d := by
      apply Nat.le_of_mul_le_mul_right _ hb
      rw [Nat.mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans q
    rw [Nat.add_mul]
    change n*rate m (n+1) ≤ d at l
    omega
  have u : (n+n*n/f d)*rate m d ≤ 3*(2*d) := by
    refine (Nat.mul_le_mul_left _ (rate_scale m h n)).trans ?_
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ v
  change d + (n+n*n/f d)*rate m d ≤ 7*d
  omega

theorem variational (m : Mode) (h : General.Rule f) (hn : 1 ≤ n) :
    ∃ k, IsLeast {z | ∃ d, General.scale h n ≤ d ∧ estimate m f n d = z} k ∧
      scale m h n ≤ 2*k ∧ k ≤ 7*scale m h n := by
  classical
  have a : General.scale h n ≤ scale m h n := by
    apply (General.scale_le h).mpr
    exact ⟨index_le _ _ _,(Nat.le_mul_of_pos_right _ (positive _ _)).trans (fits m h n).2⟩
  let P := fun z => ∃ d, General.scale h n ≤ d ∧ estimate m f n d = z
  have v : P (estimate m f n (scale m h n)) := ⟨_,a,rfl⟩
  have ex : ∃ z, P z := ⟨_,v⟩
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ e => Nat.find_min' ex e⟩,?_,
    (Nat.find_min' ex v).trans (estimate_upper m h hn)⟩
  obtain ⟨d,e,u⟩ := Nat.find_spec ex
  rw [← u]
  exact estimate_lower h hn ((General.scale_least h n).1.1.trans e)

def half := rational 1 2 (by decide) (by decide)

/-- Choose t = 2^(B³) and n = t³. The relative price is at least t⁴.
The absolute price is at most 8 B² t⁴, while the width exceeds B³. -/
theorem half_example (B : ℕ) (hb : 1 ≤ B) :
    let t := 2^(B^3)
    let n := t^3
    t^4 ≤ price .relative half n ∧ B^3 < width (n+1) ∧
      price .fixed half n ≤ 8*B^2*t^4 := by
  intro t n
  have ht : 1 ≤ t := Nat.one_le_two_pow
  have hn : 1 ≤ n := Nat.one_le_pow _ _ ht
  have tn : t ≤ n := by simpa [n] using Nat.pow_le_pow_right ht (by decide : 1 ≤ 3)
  have bt : B^3 ≤ t := Nat.lt_two_pow_self.le
  have w : width (n+1) ≤ 8*B^3 := by
    have a := width_factor .fixed (show n+1 ≤ 2^1*n by omega)
    change width (n+1) ≤ 1+width n at a
    have e : width n = B^3*3+1 := by
      unfold width n t
      rw [← pow_mul,Nat.log2_two_pow]
    have := Nat.one_le_pow 3 B hb
    omega
  refine ⟨?_,?_,?_⟩
  · have u := (price_fits .relative half n).2 1 2 ⟨by decide,by decide,by decide⟩
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    refine le_trans ?_ u
    simp only [n,rate,Nat.mul_one]; exact le_of_eq (by ring)
  · have a := rate_mono .fixed (tn.trans (Nat.le_succ _))
    change width t ≤ width (n+1) at a
    rw [show width t = B^3+1 by unfold width t; rw [Nat.log2_two_pow]] at a
    exact a
  · let D := 4*B^2*t^4
    have hd : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.one_le_pow _ _ hb))
      (Nat.one_le_pow _ _ ht)
    have fit : PowerFits .fixed half n D := by
      apply (rational_test (p := 1) (q := 2) (by decide) (by decide) hd).mpr
      constructor
      · have c : 2*B ≤ t := by
          have e : B ≤ B^3 := by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 3)
          have aux (i : ℕ) (hi : 1 ≤ i) : 2*i ≤ 2^i := by
            induction i with
            | zero => omega
            | succ i ih =>
              by_cases z : i = 0
              · subst i; decide
              rw [pow_succ]; have := ih (by omega); omega
          exact (aux B hb).trans (Nat.pow_le_pow_right (by decide) e)
        refine (Nat.mul_le_mul_left _ w).trans ?_
        calc
          _ = (4*B^2*t^3)*(2*B) := by unfold n; ring
          _ ≤ (4*B^2*t^3)*t := Nat.mul_le_mul_left _ c
          _ = _ := by unfold D; ring
      · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ w) 2).trans_eq (by unfold D n; ring)
    exact (power_price .fixed half hn).2.trans
      ((Nat.mul_le_mul_left 2 ((target_least .fixed half n).2 fit)).trans_eq (by unfold D; ring))

theorem no_log_multiplier (C N : ℕ) :
    ∃ n ≥ N, C*price .fixed half n < price .relative half n*width (n+1) := by
  let B := 8*C+N+1
  let t := 2^(B^3)
  have hb : 1 ≤ B := Nat.succ_pos _
  have ht : 1 ≤ t := Nat.one_le_two_pow
  obtain ⟨l,w,u⟩ := half_example B hb
  have a : B ≤ B^3 := by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 3)
  have b : B^3 ≤ t := Nat.lt_two_pow_self.le
  have c : t ≤ t^3 := by simpa using Nat.pow_le_pow_right ht (by decide : 1 ≤ 3)
  refine ⟨t^3,(show N ≤ B by unfold B; omega).trans (a.trans (b.trans c)),?_⟩
  calc
    _ ≤ C*(8*B^2*t^4) := Nat.mul_le_mul_left _ u
    _ = t^4*(B^2*(8*C)) := by ring
    _ ≤ t^4*B^3 := by
      rw [pow_succ B 2]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold B; omega))
    _ < _ := (Nat.mul_lt_mul_of_pos_left w (Nat.one_le_pow _ _ ht)).trans_le
      (Nat.mul_le_mul_right _ l)

/-- The failure holds for the actual minimum stream lengths as well. -/
theorem stream_counterexample (C N : ℕ) :
    ∃ n ≥ N, ∃ k l,
      IsLeast (List.length '' streams .relative (cap half) n) k ∧
      IsLeast (List.length '' streams .fixed (cap half) n) l ∧
      C*l < k*width (n+1) := by
  obtain ⟨A,h⟩ := general_bit_budget
  obtain ⟨n,hn,e⟩ := no_log_multiplier (2860*C*A) (N+1)
  obtain ⟨k,hk,r,_⟩ := h .relative (power_rule half) n (by omega)
  obtain ⟨l,hl,_,g⟩ := h .fixed (power_rule half) n (by omega)
  refine ⟨n,by omega,k,l,hk,hl,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 2860)
  calc
    _ ≤ 2860*(C*(A*price .fixed half n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g)
    _ = 2860*C*A*price .fixed half n := by ring
    _ < _ := e
    _ ≤ 2860*k*width (n+1) := Nat.mul_le_mul_right _ r
    _ = _ := by ring

end
end MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
