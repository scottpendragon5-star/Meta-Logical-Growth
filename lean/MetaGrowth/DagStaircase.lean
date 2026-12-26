import MetaGrowth.DagBitSpectrum

/-!
# Sparse sharing rules coding inclusion modulo finite sets

A code is the characteristic function of a subset of the naturals.
All codes jump at even stages. At stage 2i+1 the jump is taken exactly
when i belongs to the code. The next threshold is the fourth power
of the current one. A bounded scan stops at the first oversized threshold.
-/
namespace MetaGrowth.Hardy.PA.Dag.Inclusion
open Bits Bits.Adaptive

abbrev Code := ℕ → Bool

def Almost (a b : Code) := ∃ N : ℕ, ∀ i ≥ N, a i = true → b i = true

def jump : ℕ → ℕ
  | 0 => 2
  | i+1 => jump i ^ 4

def enabled (a : Code) (i : ℕ) := if i%2 = 0 then true else a (i/2)

def scan (a : Code) (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, i =>
    if jump i ≤ d then
      max (if enabled a i then jump i else 1) (scan a d k (i+1))
    else 1

def limit (a : Code) (d : ℕ) := scan a d d 0

variable {a b : Code} {d i j k n C : ℕ}

theorem jump_bound (i : ℕ) : i+2 ≤ jump i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := Nat.pow_lt_pow_right (show 1 < jump i by omega) (show 1 < 4 by decide)
    rw [pow_one] at h
    rw [jump]; omega

theorem jump_strict : StrictMono jump := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := jump_bound i
  rw [jump]
  simpa using Nat.pow_lt_pow_right (show 1 < jump i by omega) (show 1 < 4 by decide)

@[simp] theorem even (a : Code) (i : ℕ) : enabled a (2*i) = true := by
  simp [enabled]

@[simp] theorem odd (a : Code) (i : ℕ) : enabled a (2*i+1) = a i := by
  rw [enabled,ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

private theorem scan_spec (a : Code) (d k i z : ℕ) :
    scan a d k i ≤ z ↔ 1 ≤ z ∧
      ∀ j, i ≤ j → j < i+k → jump j ≤ d → enabled a j = true → jump j ≤ z := by
  induction k generalizing i with
  | zero =>
    rw [scan]
    exact ⟨fun h => ⟨h,by intros; omega⟩,fun h => h.1⟩
  | succ k ih =>
    rw [scan]
    split
    · rename_i h
      rw [max_le_iff,ih]
      constructor
      · rintro ⟨u,v,w⟩
        refine ⟨v,fun j l r e m => ?_⟩
        rcases Nat.eq_or_lt_of_le l with rfl|l
        · rwa [ite_eq_left m] at u
        · exact w _ l (by omega) e m
      · rintro ⟨u,v⟩
        refine ⟨?_,u,fun j l r => v j (by omega) (by omega)⟩
        split
        · exact v i le_rfl (by omega) h (by assumption)
        · exact u
    · rename_i h
      refine ⟨fun u => ⟨u,fun j l _ r _ => ?_⟩,fun u => u.1⟩
      exact (h ((jump_strict.monotone l).trans r)).elim

theorem limit_le {z : ℕ} :
    limit a d ≤ z ↔ 1 ≤ z ∧ ∀ i, jump i ≤ d → enabled a i = true → jump i ≤ z := by
  rw [limit,scan_spec]
  refine ⟨fun h => ⟨h.1,fun i u => h.2 i (Nat.zero_le _) ?_ u⟩,
    fun h => ⟨h.1,fun i _ _ => h.2 i⟩⟩
  have := jump_bound i
  omega

theorem active (a : Code) (h : jump i ≤ d) (v : enabled a i = true) :
    jump i ≤ limit a d := (limit_le.mp le_rfl).2 i h v

theorem rule (a : Code) : General.Rule (limit a) := by
  constructor
  · intro x y h
    exact limit_le.mpr ⟨(limit_le.mp le_rfl).1,fun _ e => active a (e.trans h)⟩
  · exact (limit_le.mp le_rfl).1

theorem limit_size (a : Code) (hd : 1 ≤ d) : limit a d ≤ d :=
  limit_le.mpr ⟨hd,fun _ e _ => e⟩

theorem skipped (a : Code) (e : enabled a (i+1) ≠ true) (h : d < jump (i+1+1)) :
    limit a d ≤ jump i := by
  refine limit_le.mpr ⟨by have := jump_bound i; omega,fun j hj v => ?_⟩
  have l := jump_strict.lt_iff_lt.mp (hj.trans_lt h)
  have g : j ≠ i+1 := fun z => e (z ▸ v)
  exact jump_strict.monotone (by omega)

/-- Membership differences below a cutoff cost at most a constant factor. -/
theorem eventual_bound (e : Almost a b) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ d, limit a d ≤ K*limit b d := by
  obtain ⟨N,h⟩ := e
  have u : 1 ≤ jump (2*N) := by have := jump_bound (2*N); omega
  refine ⟨_,u,fun d => ?_⟩
  have hb : 1 ≤ limit b d := (limit_le.mp le_rfl).1
  refine limit_le.mpr ⟨Nat.mul_pos u hb,fun i hi v => ?_⟩
  by_cases early : i ≤ 2*N
  · exact (jump_strict.monotone early).trans (Nat.le_mul_of_pos_right _ hb)
  refine (active b hi ?_).trans (Nat.le_mul_of_pos_left _ u)
  unfold enabled at v ⊢
  split
  · rfl
  · rename_i g
    rw [ite_eq_right g] at v
    exact h _ (by omega) v

/-- Taking a jump realizes the linear constraint with equality. -/
theorem exact_jump (m : Mode) (h : enabled a i = true) :
    scale m (rule a) (jump i) = jump i * rate m (jump i+1) := by
  refine le_antisymm ((scale_le (rule a)).mpr ⟨le_rfl,?_⟩) (fits m (rule a) _).1
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_left _ (active _ (Nat.le_mul_of_pos_right _ (positive _ _)) h)

/-- A fourth-power gap beats both the preceding level and the width.
The extra width makes this usable across formats in either direction. -/
private theorem gap (m : Mode) (e : 3*C < jump i) :
    C*rate m (jump (i+1)+1)*jump i < jump (i+1) := by
  let t := jump i
  let n := jump (i+1)
  have ht : 1 ≤ t := by have := jump_bound i; unfold t; omega
  have hn : 1 ≤ n := Nat.one_le_pow 4 t ht
  have w : rate m (n+1) ≤ 3*t^2 := by
    have u : width (n+1) ≤ 3*t^2 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      refine (log_power (show 1 ≤ 2 by decide) hn le_rfl).trans_eq ?_
      change (2+1)^2*t^4 = (3*t^2)^2
      ring
    cases m with
    | fixed => exact u
    | relative =>
      have := Nat.one_le_pow 2 t ht
      change 1 ≤ 3*t^2
      omega
  calc
    _ ≤ C*(3*t^2)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C w)
    _ = 3*C*t^3 := by ring
    _ < t*t^3 := Nat.mul_lt_mul_of_pos_right e (Nat.one_le_pow _ _ ht)
    _ = jump (i+1) := by change t*t^3 = t^4; ring

theorem missed_jump (m u : Mode) (ha : enabled a (i+1) = true)
    (hb : enabled b (i+1) ≠ true) (e : 3*C < jump i) :
    C*scale m (rule a) (jump (i+1)) < scale u (rule b) (jump (i+1)) := by
  rw [exact_jump m ha]
  let n := jump (i+1)
  let w := rate m (n+1)
  let d := C*(n*w)
  have hn : 1 ≤ n := by unfold n; have := jump_bound (i+1); omega
  have h : C*w*jump i < n := gap m e
  have r : d < jump (i+1+1) := by
    have l : C*w < n := (Nat.le_mul_of_pos_right _ (show 1 ≤ jump i by omega)).trans_lt h
    calc
      d = n*(C*w) := by unfold d; ring
      _ < n*n := Nat.mul_lt_mul_of_pos_left l hn
      _ ≤ n^4 := by rw [← pow_two]; exact Nat.pow_le_pow_right hn (by decide)
      _ = _ := rfl
  have v : d*limit b d < n*n := by
    calc
      _ ≤ d*jump i := Nat.mul_le_mul_left _ (skipped b hb r)
      _ = n*(C*w*jump i) := by unfold d; ring
      _ < n*n := Nat.mul_lt_mul_of_pos_left h hn
  apply lt_of_not_ge
  intro bad
  have q : Fits u (limit b) d n := (scale_le (rule b)).mp bad
  exact v.not_ge ((Nat.le_mul_of_pos_right _ (positive _ _)).trans q.2)

/-- Any affine domination forces inclusion beyond a finite cutoff. -/
theorem forces {m u : Mode} (h : Spectrum.Compare (G m (rule a)) (G u (rule b))) :
    Almost a b := by
  obtain ⟨C,hC⟩ := (compare_scale (rule a) (rule b)).mp h
  refine ⟨3*C,fun i hi ha => ?_⟩
  by_contra hb
  have u1 := jump_bound (2*i)
  have u2 := jump_bound (2*i+1)
  exact (missed_jump m u (i := 2*i) (a := a) (b := b) (C := C)
    (by simpa using ha) (by simpa using hb) (by omega)).not_ge (hC _ (by omega))

end MetaGrowth.Hardy.PA.Dag.Inclusion
