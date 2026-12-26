import MetaGrowth.DagStaircase

/-! The exact comparison rule. Fixed and relative references give
two ordered copies of the inclusion order. Structural cost is equivalent
to relative cost for the same sharing rule. -/
namespace MetaGrowth.Hardy.PA.Dag.Inclusion
open Bits Bits.Adaptive
open Spectrum (Compare)

variable {a b c : Code} {m u : Mode}

theorem Almost.refl (a : Code) : Almost a a := ⟨0,fun _ _ e => e⟩

theorem Almost.trans (h : Almost a b) (k : Almost b c) : Almost a c := by
  obtain ⟨i,v⟩ := h
  obtain ⟨j,w⟩ := k
  exact ⟨max i j,fun n hn e => w n (by omega) (v n (by omega) e)⟩

/-- The only forbidden direction is relative to fixed. -/
def rankMode : Mode → Bool
  | .fixed => false
  | .relative => true

theorem rate_order (h : rankMode m ≤ rankMode u) (n : ℕ) : rate u n ≤ rate m n := by
  cases m <;> cases u <;> first
  | exact le_rfl
  | exact positive _ _
  | exact ((show ¬ true ≤ false by decide) h).elim

theorem sufficient (h : Almost a b) (v : rankMode m ≤ rankMode u) :
    Compare (G m (rule a)) (G u (rule b)) := by
  obtain ⟨K,hK,w⟩ := eventual_bound h
  apply (compare_scale (rule a) (rule b)).mpr
  refine ⟨K,fun n _ => ?_⟩
  let d := scale m (rule a) n
  have e : d ≤ K*d := Nat.le_mul_of_pos_left _ hK
  obtain ⟨l,r⟩ := fits m (rule a) n
  have y := rate_order v (n+1)
  apply (scale_le (rule b)).mpr
  refine ⟨(Nat.mul_le_mul_left n y).trans (l.trans e),?_⟩
  calc
    _ ≤ n*n*rate m (n+1) := Nat.mul_le_mul_left _ y
    _ ≤ d*limit a d := r
    _ ≤ d*(K*limit b d) := Nat.mul_le_mul_left _ (w d)
    _ = K*d*limit b d := by ring
    _ ≤ K*d*limit b (K*d) := Nat.mul_le_mul_left _ ((rule b).mono e)

/-- The common even jumps separate the two modes even when the
relative code is a strict subset of the absolute code. -/
theorem no_reverse (a b : Code) :
    ¬ Compare (G .relative (rule a)) (G .fixed (rule b)) := by
  intro h
  obtain ⟨K,e⟩ := (compare_scale (rule a) (rule b)).mp h
  obtain ⟨i,_,w⟩ := large_width K
  let n := jump (2*i)
  have u : i+1 ≤ n+1 := by unfold n; have := jump_bound (2*i); omega
  have hn : 1 ≤ n := by omega
  have v : K < width (n+1) := w.trans_le (rate_mono .fixed u)
  have bad := e n hn
  unfold n at bad
  rw [exact_jump _ (even b i),exact_jump _ (even a i),rate,rate,Nat.mul_one,Nat.mul_comm K] at bad
  exact v.not_ge (Nat.le_of_mul_le_mul_left bad hn)

theorem bit_comparison (m u : Mode) (a b : Code) :
    Compare (G m (rule a)) (G u (rule b)) ↔
      Almost a b ∧ rankMode m ≤ rankMode u := by
  refine ⟨fun v => ⟨forces v,?_⟩,fun h => sufficient h.1 h.2⟩
  cases m <;> cases u <;> first
  | decide
  | exact (no_reverse a b v).elim

inductive Format where
  | structural | relative | fixed
  deriving DecidableEq

def mode : Format → Mode
  | .structural | .relative => .relative
  | .fixed => .fixed

noncomputable def curve (s : Format) (a : Code) : ℕ → ℕ :=
  match s with
  | .structural => General.G (limit a)
  | .relative => G .relative (rule a)
  | .fixed => G .fixed (rule a)

theorem compare_refl (f : ℕ → ℕ) : Compare f f :=
  ⟨1,0,fun i => by simp⟩

theorem bridge (s : Format) (a : Code) :
    Compare (curve s a) (G (mode s) (rule a)) ∧ Compare (G (mode s) (rule a)) (curve s a) := by
  cases s with
  | relative | fixed => exact ⟨compare_refl _,compare_refl _⟩
  | structural =>
    obtain ⟨g,h⟩ := General.general_growth (rule a)
    obtain ⟨x,y⟩ := growth .relative (rule a)
    have e : calibrated .relative (limit a) = General.calibration (limit a) := by
      funext L
      simp [calibrated,height,rate,General.calibration,General.height]
    rw [e] at x y
    exact ⟨g.trans y,x.trans h⟩

theorem comparison (s t : Format) (a b : Code) :
    Compare (curve s a) (curve t b) ↔
      Almost a b ∧ rankMode (mode s) ≤ rankMode (mode t) := by
  rw [← bit_comparison]
  obtain ⟨x,y⟩ := bridge s a
  obtain ⟨p,q⟩ := bridge t b
  exact ⟨fun h => (y.trans h).trans p,fun h => (x.trans h).trans q⟩

theorem inclusion_iff (s : Format) (a b : Code) :
    Compare (curve s a) (curve s b) ↔ Almost a b := by
  rw [comparison,and_iff_left le_rfl]

end MetaGrowth.Hardy.PA.Dag.Inclusion
