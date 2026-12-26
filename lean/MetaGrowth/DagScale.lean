import MetaGrowth.DagPowers

/-!
# The size-dependent sharing rule

Select the cap at a smaller scale than the target. The finite-sharing
lower bound forces even the unlabelled record count of the constructed
graph above this smaller scale. No padding, unused records or reference
to the desired witness is required in the definition of the format.
-/
namespace MetaGrowth.Hardy.PA.Dag.Spectrum
open Build

variable {a : Rate} {b d n t : ℕ}

theorem fits_of_product (h : b ≤ cap a d) (e : n*n ≤ d*b) : Fits a d n := by
  intro p q r
  apply (Nat.pow_le_pow_left e q).trans
  rw [mul_pow,pow_add]
  exact Nat.mul_le_mul_left _ (le_cap.mp h p q r)

/-- Estimate the effect of rounding a power down at the smaller scale.
Only the upper endpoint α ≤ 1 enters the constant. -/
theorem scale_product (h : Fits a t n) (hd : 1 ≤ d) (ht : t ≤ 512*d) :
    n*n ≤ t*(1024*cap a d) := by
  have bad : ¬ Allows a d (cap a d + 1) := (cap_exists a d).choose_spec.2.1
  unfold Allows at bad
  push Not at bad
  obtain ⟨p,q,r,hp⟩ := bad
  obtain ⟨hq,ep⟩ := a.valid r
  apply (Nat.pow_le_pow_iff_left (by omega : q ≠ 0)).mp
  refine (h p q r).trans ?_
  rw [pow_add,mul_pow]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (512*d)^p := Nat.pow_le_pow_left ht _
    _ = 512^p * d^p := mul_pow _ _ _
    _ ≤ 512^q * (2*cap a d)^q := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ep)
      (hp.le.trans (Nat.pow_le_pow_left (by have := cap_pos a hd; omega) _))
    _ = (1024*cap a d)^q := by rw [← mul_pow]; congr 1; ring

theorem lower {k : ℕ} (hn : 32 ≤ n) (h : k ∈ priced (cap a) n) :
    target a n ≤ 256*k := by
  obtain ⟨δ,p,s,e,hs,rfl,r⟩ := h
  have pos : 1 ≤ cost s p := by
    have := e.2.2.1
    unfold cost
    omega
  have f := (hs.lower (cap_pos a pos) hn e r).2
  apply target_le.mpr
  have hk := cost_le s p
  apply fits_of_product (b := cap a (cost s p)) (cap_mono a (by omega))
  exact f.le.trans (by
    rw [Nat.mul_assoc 256 (structural s p), Nat.mul_comm (structural s p)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk))

theorem adaptive_family :
    ∃ A : ℕ, ∀ (a : Rate) (n : ℕ), 512 ≤ n →
      ∃ k ∈ priced (cap a) n, k ≤ A*target a n := by
  obtain ⟨C,hC⟩ := bounded_family
  refine ⟨C*1025,fun a n hn => ?_⟩
  let t := target a n
  let d := (t-1)/256
  let b := cap a d
  have ft : Fits a t n := target_fits a n
  have nt : n ≤ t := fits_size ft
  have hd : 1 ≤ d := by unfold d; omega
  have small : 256*d ≤ t-1 := by unfold d; omega
  have large : t ≤ 512*d := by unfold d; omega
  have hb : 1 ≤ b := cap_pos a hd
  obtain ⟨s,p,e,r,h,price⟩ := hC b n hb (by omega)
  have enough : d ≤ cost s p := by
    by_contra! low
    have h1 := (h.lower hb (by omega) e r).2
    have h2 : Fits a (t-1) n := by
      apply fits_of_product (b := b) (cap_mono a (by omega : d ≤ t-1))
      calc
        _ ≤ 256*(b*cost s p) := h1.le
        _ = 256*cost s p*b := by ring
        _ ≤ (t-1)*b := Nat.mul_le_mul_right _ (by omega)
    have bad : t ≤ t-1 := target_le.mpr h2
    omega
  refine ⟨structural s p,⟨_,p,s,e,h.mono (cap_mono a enough),rfl,r⟩,?_⟩
  have h2 : n*n ≤ t*(1024*b) := scale_product ft hd large
  apply Nat.le_of_mul_le_mul_left _ hb
  refine price.trans ?_
  calc
    _ ≤ C*(b*t+t*(1024*b)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ nt) h2)
    _ = b*(C*1025*t) := by ring

/-- Uniform in the exponent, including both endpoints. -/
theorem spectrum_budget :
    ∃ A : ℕ, ∀ (a : Rate) (n : ℕ), 512 ≤ n →
      ∃ k, IsLeast (priced (cap a) n) k ∧ target a n ≤ 256*k ∧ k ≤ A*target a n := by
  classical
  obtain ⟨C,hC⟩ := adaptive_family
  refine ⟨C,fun a n hn => ?_⟩
  obtain ⟨k,hk,e⟩ := hC a n hn
  have h : ∃ k, k ∈ priced (cap a) n := ⟨_,hk⟩
  exact ⟨Nat.find h,⟨Nat.find_spec h,fun _ g => Nat.find_min' h g⟩,
    lower (by omega) (Nat.find_spec h),(Nat.find_min' h hk).trans e⟩

end MetaGrowth.Hardy.PA.Dag.Spectrum
