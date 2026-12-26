import MetaGrowth.DagScale
import MetaGrowth.DagGeneral

/-!
# Growth at a fixed sharing rate

The envelope is the least positive strict bound on the least standard
witnesses of all affordable PA descriptions. This also handles an empty
budget. Existence follows from the uniform DAG witness theorem.
-/
namespace MetaGrowth.Hardy.PA.Dag.Spectrum
open Build Fm

/-- Power caps use the same envelope and threshold convention as the
general theorem. -/
abbrev Limits (a : Rate) := General.Limits (cap a)

theorem finite (a : Rate) (L : ℕ) : ∃ v, Limits a L v := General.finite _ _

noncomputable abbrev G (a : Rate) := General.G (cap a)

theorem limits_iff {a : Rate} {L v : ℕ} : G a L ≤ v ↔ Limits a L v :=
  General.limits_iff

theorem monotone (a : Rate) : Monotone (G a) := General.monotone _

theorem crossing {a : Rate} {L n : ℕ} (hn : 1 ≤ n) :
    Fe0 n < G a L ↔ ∃ k ∈ priced (cap a) n, k ≤ L :=
  General.crossing hn

theorem power_rule (a : Rate) : General.Rule (cap a) :=
  ⟨cap_mono a,cap_pos a le_rfl⟩

/-- The floor in the cap can increase the inverse scale by at most
a factor two, even when the unfloored power is just below an integer. -/
theorem power_scale (a : Rate) {n : ℕ} (hn : 1 ≤ n) :
    target a n ≤ General.scale (power_rule a) n ∧
    General.scale (power_rule a) n ≤ 2*target a n := by
  let t := target a n
  have fit : Fits a t n := target_fits a n
  have nt : n ≤ t := fits_size fit
  constructor
  · have e := (General.scale_least (power_rule a) n).1
    exact target_le.mpr (fits_of_product le_rfl e.2)
  · have bad : ¬ Allows a t (cap a t + 1) := (cap_exists a t).choose_spec.2.1
    unfold Allows at bad
    push Not at bad
    obtain ⟨p,q,r,hp⟩ := bad
    have hq := (a.valid r).1
    have h1 : n*n ≤ t*(cap a t+1) := by
      apply (Nat.pow_le_pow_iff_left (by omega : q ≠ 0)).mp
      refine (fit p q r).trans ?_
      rw [pow_add,mul_pow]
      exact Nat.mul_le_mul_left _ hp.le
    apply (General.scale_le (power_rule a)).mpr
    refine ⟨by change n ≤ 2*t; omega,h1.trans ?_⟩
    change t*(cap a t+1) ≤ 2*t*cap a (2*t)
    rw [show 2*t*cap a (2*t) = t*(2*cap a (2*t)) by ring]
    have := cap_pos a (hn.trans nt)
    have := cap_mono a (show t ≤ 2*t by omega)
    exact Nat.mul_le_mul_left _ (by omega)

/-- The general rule gives the power spectrum budget for every positive
index. The original direct proof in DagScale starts at 512. -/
theorem spectrum_budget_all :
    ∃ A : ℕ, ∀ (a : Rate) (n : ℕ), 1 ≤ n →
      ∃ k, IsLeast (priced (cap a) n) k ∧ target a n ≤ 256*k ∧ k ≤ A*target a n := by
  obtain ⟨A,hA⟩ := General.general_budget
  refine ⟨A*2,fun a n hn => ?_⟩
  obtain ⟨k,hk,l,u⟩ := hA (power_rule a) n hn
  obtain ⟨e,f⟩ := power_scale a hn
  rw [Nat.mul_assoc]
  exact ⟨k,hk,e.trans l,u.trans (Nat.mul_le_mul_left A f)⟩

theorem height_double (a : Rate) (L : ℕ) :
    2 * height a L ≤ height a (4*L) := by
  apply le_height.mpr
  intro p q r
  have e := (le_height.mp (le_refl (height a L))) p q r
  rw [show 2*height a L*(2*height a L) = 4*(height a L*height a L) by ring,
    mul_pow 4,mul_pow 4 L]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)) e

noncomputable def calibrated (a : Rate) (L : ℕ) := Fe0 (height a L)

theorem upper_envelope (a : Rate) (L : ℕ) :
    G a L ≤ calibrated a (1024*L+1024) := by
  let n := height a (1024*L+1024)
  have hn : 32 ≤ n := le_height.mpr (fits_square a (by omega))
  have h : 2 * height a (256*L) ≤ n :=
    (height_double a (256*L)).trans (height_mono a (by omega))
  apply le_of_not_gt
  intro e
  obtain ⟨k,hk,ek⟩ := (crossing (a := a) (by omega : 1 ≤ n)).mp e
  have bad : n ≤ height a (256*L) :=
    le_height.mpr (target_le.mp ((lower hn hk).trans (Nat.mul_le_mul_left _ ek)))
  omega

theorem lower_envelope :
    ∃ A : ℕ, ∀ (a : Rate) (L : ℕ), calibrated a L < G a (A*L+A*(512*512)) := by
  obtain ⟨A,hA⟩ := adaptive_family
  refine ⟨A,fun a L => ?_⟩
  let n := max 512 (height a L)
  have hn : 512 ≤ n := le_max_left _ _
  have e : Fits a (L+512*512) n := by
    unfold n
    rcases le_total 512 (height a L) with h|h
    · rw [max_eq_right h]
      exact fits_mono (le_height.mp le_rfl) (by omega)
    · rw [max_eq_left h]
      exact fits_square a (by omega)
  obtain ⟨k,hk,ek⟩ := hA a n hn
  refine (fe_strict.monotone (le_max_right 512 (height a L))).trans_lt ?_
  apply (crossing (by omega : 1 ≤ n)).mpr
  rw [← Nat.mul_add]
  exact ⟨k,hk,ek.trans (Nat.mul_le_mul_left A (target_le.mpr e))⟩

theorem growth_spectrum (a : Rate) :
    Compare (G a) (calibrated a) ∧ Compare (calibrated a) (G a) := by
  obtain ⟨A,h⟩ := lower_envelope
  exact ⟨⟨1024,1024,upper_envelope a⟩,⟨A,A*(512*512),fun L => (h a L).le⟩⟩

end MetaGrowth.Hardy.PA.Dag.Spectrum
