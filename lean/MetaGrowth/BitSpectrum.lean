import MetaGrowth.BitPower

/-!
# Interleaved strict bit growth spectra

For any rational gap between exponents the faster sharing function
absorbs three logarithmic factors. One is left for strict separation.
All estimates use natural numbers, including at both endpoints.
-/
namespace MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
open Spectrum
noncomputable section

variable {a b : Rate} {n d k : ℕ}

def Strict (F H : ℕ → ℕ) := Compare F H ∧ ¬ Compare H F

theorem large_width (K : ℕ) : ∃ n, 1 ≤ n ∧ K < width (n+1) := by
  refine ⟨2^K,Nat.one_le_two_pow,?_⟩
  have u := rate_mono .fixed (Nat.le_succ (2^K))
  simp only [rate,width,Nat.log2_two_pow] at u
  exact u

/-- Explicit log-power absorption, requiring no asymptotic limit API. -/
theorem log_power (hk : 1 ≤ k) (hn : 1 ≤ n) (e : n ≤ d) :
    width (n+1)^k ≤ (k+1)^k*d := by
  let t := d.log2/k
  have a := Nat.lt_mul_div_succ d.log2 hk
  have b := width_factor .fixed (show n+1 ≤ 2^1*d by omega)
  change width (n+1) ≤ 1+width d at b
  have c : width (n+1) ≤ (k+1)*2^t := by
    refine le_trans ?_ (Nat.mul_le_mul_left (k+1)
      (show t+1 ≤ 2^t from Nat.lt_two_pow_self))
    rw [Nat.succ_mul]
    unfold width at b ⊢
    change d.log2 < k*(t+1) at a
    have := Nat.zero_le t
    omega
  refine (Nat.pow_le_pow_left c k).trans ?_
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_mul_le_self d.log2 k)).trans (Nat.log2_self_le (by omega)))

theorem cap_below {r s : ℕ} (hd : 1 ≤ d)
    (h : ∀ u v, b.upper u v → r*v ≤ u*s) :
    d^r ≤ (2*cap b d)^s := by
  obtain ⟨u,v,e,g⟩ := cap_miss b d
  have hv := (b.valid e).1
  apply (Nat.pow_le_pow_iff_left (by omega : v ≠ 0)).mp
  rw [← pow_mul,← pow_mul,Nat.mul_comm s v]
  refine (Nat.pow_le_pow_right hd (h _ _ e)).trans ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (g.le.trans
    (Nat.pow_le_pow_left (by have := cap_pos b hd; omega) _)) _

theorem gap_volume (h : Gap a b) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n d, 1 ≤ n → n ≤ d →
      width (n+1)^3 * volumeAt a d ≤ K * volumeAt b d := by
  obtain ⟨p,q,r,s,ha,hs,lt,hb⟩ := h
  have hq := (a.valid ha).1
  let k := q*s
  have hk : 1 ≤ k := Nat.mul_pos hq hs
  let C := (3*k+1)^(3*k)
  have hc : 1 ≤ C := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨2*C,by omega,fun n d hn e => ?_⟩
  have hd := hn.trans e
  have u : cap a d ^ k ≤ d^(p*s) := by
    rw [show k = q*s from rfl,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (le_cap.mp le_rfl p q ha) _
  have v : d^(r*q) ≤ (2*cap b d)^k := by
    rw [show k = s*q from Nat.mul_comm _ _,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (cap_below hd hb) _
  have l : (width (n+1)^3)^k ≤ C*d := by
    rw [← pow_mul]; exact log_power (by omega) hn e
  have out : width (n+1)^3*cap a d ≤ C*(2*cap b d) := by
    apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
    rw [mul_pow,mul_pow C]
    calc
      _ ≤ C*d*d^(p*s) := Nat.mul_le_mul l u
      _ = C*d^(p*s+1) := by rw [pow_succ]; ring
      _ ≤ C^k*(2*cap b d)^k := Nat.mul_le_mul
        (by simpa using Nat.pow_le_pow_right hc hk)
        ((Nat.pow_le_pow_right hd lt).trans v)
  unfold volumeAt
  rw [Nat.mul_left_comm, Nat.mul_left_comm (2*C)]
  exact Nat.mul_le_mul_left _ (out.trans_eq (by ring))

theorem rel_bounds (a : Rate) (hn : 1 ≤ n) :
    n*n ≤ volumeAt a (price .relative a n) ∧
    volumeAt a (price .relative a n) ≤ 8*(n*n) := by
  simpa [rate] using And.intro (volume_lower .relative a n) (volume_upper .relative a hn)

theorem fixed_strict (a : Rate) :
    Strict (envelope .fixed a) (envelope .relative a) := by
  constructor
  · apply (compare_scale (power_rule a) (power_rule a)).mpr
    refine ⟨1,fun n _ => ?_⟩
    rw [Nat.one_mul,scale_le]
    obtain ⟨l,u⟩ := fits .fixed (power_rule a) n
    have e : rate .relative (n+1) ≤ rate .fixed (n+1) := positive _ _
    exact ⟨(Nat.mul_le_mul_left _ e).trans l,(Nat.mul_le_mul_left _ e).trans u⟩
  · intro bad
    obtain ⟨C,e⟩ := (compare_scale (power_rule a) (power_rule a)).mp bad
    let K := C+1
    obtain ⟨n,hn,w⟩ := large_width (2*K*K*8)
    have hd := hn.trans (index_le .relative (power_rule a) n)
    have u := volume_compare a hd (Nat.succ_pos C) ((e n hn).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ C)))
    have y : n*n*width (n+1) ≤ 2*K*K*(8*(n*n)) :=
      (volume_lower .fixed a n).trans (u.trans (Nat.mul_le_mul_left _ (rel_bounds a hn).2))
    rw [← Nat.mul_assoc (2*K*K),Nat.mul_comm _ (n*n)] at y
    exact w.not_ge (Nat.le_of_mul_le_mul_left y (Nat.mul_pos hn hn))

theorem cross_strict (h : Gap a b) :
    Strict (envelope .relative a) (envelope .fixed b) := by
  obtain ⟨K,hK,g⟩ := gap_volume h
  constructor
  · apply (compare_scale (power_rule a) (power_rule b)).mpr
    refine ⟨8*K,fun n hn => ?_⟩
    let d := price .relative a n
    let x := price .fixed b n
    let r := width (n+1)
    have hr : 1 ≤ r := Nat.succ_pos _
    have nd : n ≤ d := index_le _ _ _
    change x ≤ 8*K*d
    rcases le_total x d with e|e
    · exact e.trans (Nat.le_mul_of_pos_left _ (by omega))
    apply Nat.le_of_mul_le_mul_right _ (cap_pos b (hn.trans nd))
    calc
      _ ≤ volumeAt b x := Nat.mul_le_mul_left _ (cap_mono b e)
      _ ≤ 8*(n*n*r^2) := volume_upper .fixed b hn
      _ ≤ 8*(volumeAt a d*r^3) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul (rel_bounds a hn).1 (Nat.pow_le_pow_right hr (by decide)))
      _ = 8*(r^3*volumeAt a d) := by rw [Nat.mul_comm (volumeAt a d)]
      _ ≤ 8*(K*volumeAt b d) := Nat.mul_le_mul_left _ (g n d hn nd)
      _ = _ := by unfold volumeAt; ring
  · intro bad
    obtain ⟨C,e⟩ := (compare_scale (power_rule b) (power_rule a)).mp bad
    let U := C+1
    obtain ⟨n,hn,w⟩ := large_width (K*(2*U*U)*8)
    let x := price .fixed b n
    let d := price .relative a n
    let r := width (n+1)
    have nx : n ≤ x := index_le _ _ _
    have nd : n ≤ d := index_le _ _ _
    have v : volumeAt b d ≤ 2*U*U*volumeAt b x :=
      volume_compare b (hn.trans nx) (Nat.succ_pos C) ((e n hn).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ C)))
    have z : n*n*r^2*r ≤ n*n*r^2*(K*(2*U*U)*8) := by
      calc
        _ = r^3*(n*n) := by ring
        _ ≤ r^3*volumeAt a d := Nat.mul_le_mul_left _ (rel_bounds a hn).1
        _ ≤ K*volumeAt b d := g n d hn nd
        _ ≤ K*(2*U*U*(8*(n*n*r^2))) := Nat.mul_le_mul_left _
          (v.trans (Nat.mul_le_mul_left _ (volume_upper .fixed b hn)))
        _ = _ := by ring
    exact w.not_ge (Nat.le_of_mul_le_mul_left z
      (Nat.mul_pos (Nat.mul_pos hn hn) (Nat.one_le_pow _ _ (Nat.succ_pos _))))

/-- Every positive exponent gap gives all three strict comparisons. -/
theorem bit_growth_spectrum (h : Gap a b) :
    Strict (envelope .fixed a) (envelope .relative a) ∧
    Strict (envelope .relative a) (envelope .fixed b) ∧
    Strict (envelope .fixed b) (envelope .relative b) :=
  ⟨fixed_strict a,cross_strict h,fixed_strict b⟩

end
end MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
