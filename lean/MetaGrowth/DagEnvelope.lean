import MetaGrowth.DagScale

/-!
# Growth at a fixed sharing rate

The envelope is the least positive strict bound on the least standard
witnesses of all affordable PA descriptions. This also handles an empty
budget. Existence follows from the uniform DAG witness theorem.
-/
namespace MetaGrowth.Hardy.PA.Dag.Spectrum
open Build Fm

theorem fe_strict : StrictMono Fe0 := by
  intro i j e
  rw [Fe0,Fe0,F_eq_H,F_eq_H]
  exact (H_strictMono _ e).trans_le
    (H_reach (reach_tower_le j (show i+2 ≤ j+2 by omega)))

theorem fe_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ Fe0 n := by
  rw [Fe0,F_eq_H]
  exact h.trans (H_ge _ _)

def Limits (a : Rate) (L v : ℕ) :=
  1 ≤ v ∧ ∀ (δ : Fm) (p : Book) (s : List Node), Eligible δ p →
    Shared s p (cap a (cost s p)) → structural s p ≤ L →
    ∃ z < v, sat δ (scons z (fun _ => 0))

theorem finite (a : Rate) (L : ℕ) : ∃ v, Limits a L v := by
  refine ⟨Fe0 (2*L+4),fe_pos (by omega),?_⟩
  rintro δ p s ⟨hb,_,hp,hl⟩ hs e
  have := cost_le s p
  exact witness_bound hs.1 δ hb hp hl _ (by omega)

noncomputable def G (a : Rate) (L : ℕ) : ℕ := by
  classical
  exact Nat.find (finite a L)

theorem limits_iff {a : Rate} {L v : ℕ} : G a L ≤ v ↔ Limits a L v := by
  classical
  refine ⟨fun h => ?_,Nat.find_min' (finite a L)⟩
  have f : Limits a L (G a L) := Nat.find_spec (finite a L)
  refine ⟨f.1.trans h,fun δ p s e m c => ?_⟩
  obtain ⟨z,hz,r⟩ := f.2 δ p s e m c
  exact ⟨z,hz.trans_le h,r⟩

theorem monotone (a : Rate) : Monotone (G a) := by
  intro L M h
  have f : Limits a M (G a M) := limits_iff.mp le_rfl
  exact limits_iff.mpr ⟨f.1,fun δ p s e m c => f.2 δ p s e m (c.trans h)⟩

/-- Exact inverse relationship, including the strict threshold convention. -/
theorem crossing {a : Rate} {L n : ℕ} (hn : 1 ≤ n) :
    Fe0 n < G a L ↔ ∃ k ∈ priced (cap a) n, k ≤ L := by
  constructor
  · intro h
    by_contra bad
    apply (Nat.not_le_of_lt h)
    refine limits_iff.mpr ⟨fe_pos hn,fun δ p s e m c => ?_⟩
    by_contra! hs
    apply bad
    refine ⟨_,⟨δ,p,s,e,m,rfl,?_⟩,c⟩
    intro z hz
    exact le_of_not_gt fun lt => hs z lt hz
  · rintro ⟨k,⟨δ,p,s,e,m,rfl,hr⟩,c⟩
    apply lt_of_not_ge
    intro h
    obtain ⟨z,hz,r⟩ := (limits_iff.mp h).2 δ p s e m c
    exact (Nat.not_le_of_lt hz) (hr z r)

theorem height_double (a : Rate) (L : ℕ) :
    2 * height a L ≤ height a (4*L) := by
  apply le_height.mpr
  intro p q r
  have e := (le_height.mp (le_refl (height a L))) p q r
  rw [show 2*height a L*(2*height a L) = 4*(height a L*height a L) by ring,
    mul_pow 4,mul_pow 4 L]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)) e

/-- The calibration uses integer floor and the same affine preorder
as the natural-valued case of MetaGrowth.LinLe. -/
def Compare (f g : ℕ → ℕ) := ∃ c d : ℕ, ∀ L : ℕ, f L ≤ g (c*L+d)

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
