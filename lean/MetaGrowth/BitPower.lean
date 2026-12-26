import MetaGrowth.BitEnvelope
import MetaGrowth.DagSpectrum

/-! Power laws for actual streams. Only the reference demand pays the
width factor. The sharing cap is evaluated before division by width. -/
namespace MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
open Spectrum
noncomputable section

variable {a b : Rate} {m : Mode} {n d C : ℕ}

abbrev price (m : Mode) (a : Rate) (n : ℕ) := scale m (power_rule a) n
abbrev envelope (m : Mode) (a : Rate) := G m (power_rule a)

/-- Integer version of d ≥ max(nr, (n²r)^(1/(1+α))). -/
def PowerFits (m : Mode) (a : Rate) (n d : ℕ) :=
  n*rate m (n+1) ≤ d ∧
    ∀ p q, a.upper p q → (n*n*rate m (n+1))^q ≤ d^(q+p)

theorem rational_test {p q : ℕ} (hq : 1 ≤ q) (hp : p ≤ q) (hd : 1 ≤ d) :
    PowerFits m (rational p q hq hp) n d ↔
      n*rate m (n+1) ≤ d ∧ (n*n*rate m (n+1))^q ≤ d^(q+p) := by
  unfold PowerFits
  apply and_congr_right
  intro _
  refine ⟨fun h => h p q ⟨hq,hp,le_rfl⟩,fun h u v r => change_power hd hq ?_ h⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm q v]
  exact Nat.add_le_add_left r.2.2 _

theorem price_fits (m : Mode) (a : Rate) (n : ℕ) : PowerFits m a n (price m a n) := by
  obtain ⟨u,v⟩ := fits m (power_rule a) n
  refine ⟨u,fun p q r => (Nat.pow_le_pow_left v q).trans ?_⟩
  rw [mul_pow,pow_add]
  exact Nat.mul_le_mul_left _ (le_cap.mp le_rfl p q r)

def target (m : Mode) (a : Rate) (n : ℕ) := by
  classical
  exact Nat.find (show ∃ d, PowerFits m a n d from ⟨_,price_fits m a n⟩)

theorem target_least (m : Mode) (a : Rate) (n : ℕ) :
    IsLeast {d | PowerFits m a n d} (target m a n) := by
  classical
  have ex : ∃ d, PowerFits m a n d := ⟨_,price_fits m a n⟩
  exact ⟨Nat.find_spec ex,fun _ e => Nat.find_min' ex e⟩

theorem cap_miss (a : Rate) (d : ℕ) :
    ∃ p q, a.upper p q ∧ d^p < (cap a d + 1)^q := by
  have e : ¬ Allows a d (cap a d + 1) := (cap_exists a d).choose_spec.2.1
  unfold Allows at e
  push Not at e
  exact e

theorem power_price (m : Mode) (a : Rate) (hn : 1 ≤ n) :
    target m a n ≤ price m a n ∧ price m a n ≤ 2*target m a n := by
  let t := target m a n
  have e : PowerFits m a n t := (target_least m a n).1
  have ht := hn.trans ((Nat.le_mul_of_pos_right _ (positive _ _)).trans e.1)
  obtain ⟨p,q,r,lt⟩ := cap_miss a t
  have u : n*n*rate m (n+1) ≤ t*(cap a t+1) := by
    apply (Nat.pow_le_pow_iff_left (by have := (a.valid r).1; omega : q ≠ 0)).mp
    refine (e.2 p q r).trans ?_
    rw [mul_pow,pow_add]
    exact Nat.mul_le_mul_left _ lt.le
  refine ⟨(target_least m a n).2 (price_fits m a n),(scale_le (power_rule a)).mpr ?_⟩
  change Fits m (cap a) (2*t) n
  refine ⟨e.1.trans (by omega),u.trans ?_⟩
  rw [show 2*t*cap a (2*t) = t*(2*cap a (2*t)) by ring]
  have := cap_pos a ht
  have := cap_mono a (show t ≤ 2*t by omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem spectrum_budget :
    ∃ A : ℕ, ∀ (m : Mode) (a : Rate) (n : ℕ), 1 ≤ n →
      ∃ k, IsLeast (List.length '' streams m (cap a) n) k ∧
        target m a n ≤ 2860*k ∧ k ≤ A*target m a n := by
  obtain ⟨A,v⟩ := general_bit_budget
  refine ⟨A*2,fun m a n hn => ?_⟩
  obtain ⟨k,e,l,u⟩ := v m (power_rule a) n hn
  obtain ⟨x,y⟩ := power_price m a hn
  rw [Nat.mul_assoc]
  exact ⟨k,e,x.trans l,u.trans (Nat.mul_le_mul_left _ y)⟩

/-- For fixed fields the square-root term has one logarithm in the
denominator, independent of the exponent, with a separate linear ceiling. -/
def powerHeight (m : Mode) (a : Rate) (L : ℕ) :=
  min (L/rate m L) (Nat.sqrt (L*cap a L/rate m L))

theorem growth_spectrum (m : Mode) (a : Rate) :
    Compare (envelope m a) (fun L => Fe0 (powerHeight m a L)) ∧
    Compare (fun L => Fe0 (powerHeight m a L)) (envelope m a) :=
  growth m (power_rule a)

theorem relative_growth (a : Rate) :
    Compare (envelope .relative a) (Spectrum.G a) ∧
    Compare (Spectrum.G a) (envelope .relative a) := by
  obtain ⟨u,v⟩ := growth .relative (power_rule a)
  obtain ⟨g,h⟩ := General.general_growth (power_rule a)
  have e : calibrated .relative (cap a) = General.calibration (cap a) := by
    funext L
    simp [calibrated,height,rate,General.calibration,General.height]
  rw [e] at u v
  exact ⟨u.trans h,g.trans v⟩

theorem cap_self (a : Rate) (d : ℕ) : cap a d ≤ d := by
  simpa using (le_cap.mp (le_refl (cap a d)) 1 1 a.top)

theorem cap_expand (a : Rate) (hd : 1 ≤ d) (hc : 1 ≤ C) :
    cap a (C*d) ≤ 2*C*cap a d := by
  obtain ⟨p,q,r,u⟩ := cap_miss a d
  obtain ⟨hq,hp⟩ := a.valid r
  apply (Nat.pow_le_pow_iff_left (by omega : q ≠ 0)).mp
  refine (le_cap.mp le_rfl p q r).trans ?_
  rw [mul_pow,show 2*C*cap a d = C*(2*cap a d) by ring,mul_pow C]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hc hp)
    (u.le.trans (Nat.pow_le_pow_left (by have := cap_pos a hd; omega) _))

def volumeAt (a : Rate) (d : ℕ) := d*cap a d

theorem volume_mono (a : Rate) : Monotone (volumeAt a) :=
  fun _ _ e => Nat.mul_le_mul e (cap_mono a e)

theorem volume_compare (a : Rate) {x : ℕ} (hd : 1 ≤ d) (hc : 1 ≤ C) (e : x ≤ C*d) :
    volumeAt a x ≤ 2*C*C*volumeAt a d := by
  exact (Nat.mul_le_mul e ((cap_mono a e).trans (cap_expand a hd hc))).trans_eq
    (by unfold volumeAt; ring)

theorem volume_lower (m : Mode) (a : Rate) (n : ℕ) :
    n*n*rate m (n+1) ≤ volumeAt a (price m a n) := (fits m (power_rule a) n).2

/-- At the minimum scale either the linear constraint or the product
constraint failed one slot earlier. This gives a uniform upper bound
including the endpoint α = 1. -/
theorem volume_upper (m : Mode) (a : Rate) (hn : 1 ≤ n) :
    volumeAt a (price m a n) ≤ 8*(n*n*(rate m (n+1))^2) := by
  let d := price m a n
  let r := rate m (n+1)
  have hr : 1 ≤ r := positive _ _
  have hd : n ≤ d := index_le _ _ _
  have h1 : 1 ≤ n*r := Nat.mul_pos hn hr
  by_cases e : d ≤ n*r
  · have v := Nat.mul_le_mul e ((cap_self a d).trans e)
    change volumeAt a d ≤ 8*(n*n*r^2)
    exact v.trans ((show n*r*(n*r) = n*n*r^2 by ring).le.trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  have bad : ¬ Fits m (cap a) (d-1) n := fun h =>
    (show ¬ d ≤ d-1 by omega) ((scale_le (power_rule a)).mpr h)
  have v : volumeAt a (d-1) ≤ n*n*r := le_of_not_gt fun z =>
    bad ⟨by change n*r ≤ d-1; omega,z.le⟩
  refine (volume_compare a (show 1 ≤ d-1 by omega) (show 1 ≤ 2 by decide)
    (show d ≤ 2*(d-1) by omega)).trans ?_
  exact Nat.mul_le_mul_left 8 (v.trans (Nat.mul_le_mul_left _ (by
    rw [pow_two]; exact Nat.le_mul_of_pos_right _ hr)))

end
end MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
