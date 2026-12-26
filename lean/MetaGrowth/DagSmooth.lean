import MetaGrowth.DagAntichain

/-!
# Smoothing sharing caps

The greatest minorant starting at zero with upward steps at most one
preserves the growth degree. A single delayed jump gives the exact
worst-case loss on inverse scales, including both bit modes.
-/
namespace MetaGrowth.Hardy.PA.Dag.Smoothing
open Bits Bits.Adaptive Inclusion

variable {f g : ℕ → ℕ} {d k n : ℕ}

/-- Only positive record counts are used in a proof. Start at zero
so the smoothed cap also satisfies the physical bound at every size. -/
def smooth (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => min (f (d+1)) (smooth f d + 1)

def UnitSteps (g : ℕ → ℕ) : Prop :=
  g 0 = 0 ∧ ∀ d, g (d+1) ≤ g d + 1

theorem steps (f : ℕ → ℕ) : UnitSteps (smooth f) :=
  ⟨rfl, fun d => by rw [smooth]; exact min_le_right _ _⟩

theorem below (f : ℕ → ℕ) : smooth f ≤ f := by
  intro d
  cases d with
  | zero => exact Nat.zero_le _
  | succ d => rw [smooth]; exact min_le_left _ _

theorem greatest (u : UnitSteps g) (v : g ≤ f) : g ≤ smooth f := by
  intro d
  induction d with
  | zero => rw [u.1, smooth]
  | succ d ih =>
    rw [smooth]
    exact le_min (v _) ((u.2 d).trans (Nat.succ_le_succ ih))

theorem idempotent (f : ℕ → ℕ) : smooth (smooth f) = smooth f :=
  le_antisymm (below _) (greatest (steps f) le_rfl)

theorem rule (h : General.Rule f) : General.Rule (smooth f) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro d
    rw [smooth]
    exact le_min ((below f d).trans (h.mono (Nat.le_succ d))) (Nat.le_succ _)
  · simpa [smooth] using h.positive

theorem unit_increment (h : General.Rule f) (d : ℕ) :
    smooth f (d+1) = smooth f d ∨ smooth f (d+1) = smooth f d + 1 := by
  have hm : smooth f d ≤ smooth f (d+1) := (rule h).mono (Nat.le_succ d)
  have := (steps f).2 d
  omega

theorem spread (f : ℕ → ℕ) (d k : ℕ) : smooth f (d+k) ≤ smooth f d + k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ((steps f).2 _).trans (Nat.succ_le_succ ih)

theorem physical (f : ℕ → ℕ) (d : ℕ) : smooth f d ≤ d := by
  simpa [smooth] using spread f 0 d

/-- At a jump at d ≥ 2, the previous record already allows one use. -/
theorem catch_up (h : General.Rule f) (hd : 2 ≤ d) (k : ℕ) :
    min (f d) (k+2) ≤ smooth f (d+k) := by
  induction k with
  | zero =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.add_comm 2 i, Nat.add_zero, smooth]
    exact min_le_min_left _ (Nat.succ_le_succ ((rule h).pos (Nat.succ_pos i)))
  | succ k ih =>
    change min (f d) (k+1+2) ≤ smooth f (d+k+1)
    rw [smooth]
    exact le_min ((min_le_left _ _).trans (h.mono (by omega))) (by omega)

/-- The switch cap realizes the worst possible delay. -/
theorem switch_upper (d k : ℕ) :
    smooth (General.switchAt d) (d+k) ≤ k+2 := by
  apply (spread _ d k).trans
  cases d with
  | zero => simp [smooth]
  | succ i =>
    have a := below (General.switchAt (i+1)) i
    simp [General.switchAt] at a
    have b := (steps (General.switchAt (i+1))).2 i
    omega

/-- Even for an unbounded cap, the linear constraint bounds the product. -/
theorem square_bound (m : Mode) (a : n * rate m (n+1) ≤ d) :
    n*n*rate m (n+1) ≤ d*d := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right _ (positive _ _)).trans a) a

theorem transfer (m : Mode) (h : General.Rule f) (v : Fits m f d n)
    (b : n*n*rate m (n+1) ≤ (d+k)*(k+2)) : Fits m (smooth f) (d+k) n := by
  refine ⟨v.1.trans (Nat.le_add_right _ _),?_⟩
  by_cases hd : 2 ≤ d
  · have w := catch_up h hd k
    rcases le_total (f d) (k+2) with e | e
    · rw [min_eq_left e] at w
      exact v.2.trans (Nat.mul_le_mul (Nat.le_add_right _ _) w)
    · rw [min_eq_right e] at w
      exact b.trans (Nat.mul_le_mul_left _ w)
  · apply (square_bound m v.1).trans
    apply Nat.mul_le_mul (Nat.le_add_right _ _)
    by_cases z : d = 0
    · exact z ▸ Nat.zero_le _
    exact (show d ≤ 1 by omega).trans ((rule h).pos (by omega))

/-- Exact universal transfer test. The input budget d must be at
least the linear floor, otherwise the universal statement is vacuous. -/
theorem sharp_transfer (m : Mode) (a : n*rate m (n+1) ≤ d) :
    (∀ (f : ℕ → ℕ) (h : General.Rule f),
      scale m h n ≤ d → scale m (rule h) n ≤ d+k) ↔
    n*n*rate m (n+1) ≤ (d+k)*(k+2) := by
  constructor
  · intro H
    have v : Fits m (General.switchAt d) d n :=
      ⟨a, by simpa [General.switchAt] using square_bound m a⟩
    have w := (scale_le _).mp (H _ (General.switch_rule d) ((scale_le _).mpr v))
    exact w.2.trans (Nat.mul_le_mul_left _ (switch_upper d k))
  · exact fun b _ h e => (scale_le _).mpr (transfer m h ((scale_le _).mp e) b)

theorem scale_bounds (m : Mode) (h : General.Rule f) (n : ℕ) :
    scale m h n ≤ scale m (rule h) n ∧ scale m (rule h) n ≤ 2 * scale m h n := by
  constructor
  · obtain ⟨l,r⟩ := fits m (rule h) n
    exact (scale_le h).mpr ⟨l,r.trans (Nat.mul_le_mul_left _ (below f _))⟩
  · rw [two_mul]
    have a := (fits m h n).1
    exact (sharp_transfer m a).mpr ((square_bound m a).trans
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))) f h le_rfl

theorem structural_bounds (h : General.Rule f) (n : ℕ) :
    General.scale h n ≤ General.scale (rule h) n ∧
    General.scale (rule h) n ≤ 2 * General.scale h n := by
  simpa only [relative_scale] using scale_bounds .relative h n

/-- Worst-case overhead simultaneously for every target and format.
Necessity already holds for relative references at target d. -/
theorem uniform_iff (d k : ℕ) :
    (∀ (m : Mode) (n : ℕ) (f : ℕ → ℕ) (h : General.Rule f),
      scale m h n ≤ d → scale m (rule h) n ≤ d+k) ↔
    d*d ≤ (d+k)*(k+2) := by
  constructor
  · intro H
    have a : d*rate .relative (d+1) ≤ d := by simp [rate]
    simpa [rate] using (sharp_transfer (k := k) .relative a).mp (H .relative d)
  · intro b m i f h e
    have a := ((scale_le h).mp e).1
    exact (sharp_transfer m a).mpr ((square_bound m a).trans b) f h e

/-- The exact rational cut for the optimal uniform multiplier is
the golden ratio. Write the proposed multiplier as (q+p)/q. -/
theorem golden_iff (p q : ℕ) (hq : 0 < q) :
    (∀ (m : Mode) (n : ℕ) (f : ℕ → ℕ) (h : General.Rule f),
      q * scale m (rule h) n ≤ (q+p) * scale m h n) ↔ q*q ≤ (q+p)*p := by
  constructor
  · intro H
    let x := 2*(q+p)+1
    have hx : 0 < x := Nat.succ_pos _
    have u := (uniform_iff (q*x) (p*x)).mp (by
      intro m i f h e
      apply Nat.le_of_mul_le_mul_left _ hq
      exact (H m i f h).trans ((Nat.mul_le_mul_left _ e).trans_eq (by ring)))
    have b : q*q*x ≤ (q+p)*p*x + 2*(q+p) := by
      apply Nat.le_of_mul_le_mul_right _ hx
      calc
        _ = q*x*(q*x) := by ring
        _ ≤ _ := u
        _ = _ := by ring
    by_contra! bad
    have v := Nat.mul_le_mul_right x (show (q+p)*p+1 ≤ q*q from bad)
    rw [Nat.add_mul,one_mul] at v
    unfold x at *
    omega
  · intro b m i f h
    let d := scale m h i
    let k := p*d/q
    have w : d*d ≤ (d+k)*(k+2) := by
      by_cases z : d = 0
      · simp [z]
      have a : p*d ≤ q*(k+1) := by
        exact (Nat.lt_mul_div_succ (p*d) hq).le
      have c : (q+p)*d ≤ q*(d+k+1) := by
        rw [Nat.add_mul,Nat.mul_add q (d+k),Nat.mul_add q d]
        rw [Nat.mul_add] at a
        omega
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hq hq)
      calc
        q*q*(d*d) ≤ (q+p)*p*(d*d) := Nat.mul_le_mul_right _ b
        _ = (q+p)*d*(p*d) := by ring
        _ ≤ q*(d+k+1)*(q*(k+1)) := Nat.mul_le_mul c a
        _ = q*q*((d+k+1)*(k+1)) := by ring
        _ ≤ q*q*((d+k)*(k+2)) := by
          apply Nat.mul_le_mul_left
          rw [Nat.add_mul,one_mul,Nat.mul_succ (d+k) (k+1)]
          omega
    have v := (uniform_iff d k).mpr w m i f h le_rfl
    apply (Nat.mul_le_mul_left q v).trans
    rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add_left (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _) _

/-- A common interface for the three original proof envelopes. -/
noncomputable def envelope (s : Format) (h : General.Rule f) : ℕ → ℕ :=
  match s with
  | .structural => General.G f
  | .relative => G .relative h
  | .fixed => G .fixed h

theorem bit_degree (m : Mode) (h : General.Rule f) :
    degree (G m (rule h)) = degree (G m h) := by
  rw [degree_eq,compare_scale _ _,compare_scale _ _]
  exact ⟨⟨1,fun i _ => by simpa using (scale_bounds m h i).1⟩,
         ⟨2,fun i _ => (scale_bounds m h i).2⟩⟩

theorem structural_degree (h : General.Rule f) :
    degree (General.G (smooth f)) = degree (General.G f) := by
  rw [degree_eq,General.compare_scale (rule h) h,General.compare_scale h (rule h)]
  exact ⟨⟨1,0,fun i => by simpa using (structural_bounds h i).1⟩,
         ⟨2,0,fun i => by simpa using (structural_bounds h i).2⟩⟩

theorem degree_preserved (s : Format) (h : General.Rule f) :
    degree (envelope s (rule h)) = degree (envelope s h) := by
  cases s with
  | structural => exact structural_degree h
  | relative => exact bit_degree .relative h
  | fixed => exact bit_degree .fixed h

/-- Restricting all caps to unit steps leaves the entire spectrum unchanged. -/
theorem spectrum_eq (s : Format) :
    {x : Degree | ∃ (f : ℕ → ℕ) (h : General.Rule f), UnitSteps f ∧ x = degree (envelope s h)} =
    {x : Degree | ∃ (f : ℕ → ℕ) (h : General.Rule f), x = degree (envelope s h)} := by
  ext x
  constructor
  · rintro ⟨f,h,_,e⟩
    exact ⟨f,h,e⟩
  · rintro ⟨f,h,rfl⟩
    exact ⟨smooth f,rule h,steps _,(degree_preserved s h).symm⟩

/-- Executable whenever the membership code is executable. -/
def cap (a : Code) := smooth (limit a)

theorem cap_rule (a : Code) : General.Rule (cap a) ∧ UnitSteps (cap a) :=
  ⟨rule (Inclusion.rule a),steps _⟩

noncomputable def rounded (s : Format) (a : Code) := envelope s (cap_rule a).1

theorem rounded_degree (s : Format) (a : Code) : degree (rounded s a) = degree (curve s a) := by
  refine (degree_preserved s (Inclusion.rule a)).trans ?_
  cases s <;> rfl

theorem comparison (s t : Format) (a b : Code) :
    Spectrum.Compare (rounded s a) (rounded t b) ↔
      Almost a b ∧ rankMode (mode s) ≤ rankMode (mode t) := by
  rw [← degree_le,rounded_degree,rounded_degree,degree_le,Inclusion.comparison]

theorem countable_universality (P : Type*) [PartialOrder P] [Countable P] :
    ∃ a : P → Code, ∀ (s : Format) (x y : P),
      Spectrum.Compare (rounded s (a x)) (rounded s (a y)) ↔ x ≤ y := by
  obtain ⟨a,v⟩ := Inclusion.countable_universality P
  refine ⟨a,fun s x y => ?_⟩
  rw [comparison,← Inclusion.comparison,v]

theorem infinite_antichain (s t : Format) {i j : ℕ} (h : i ≠ j) :
    Incomparable (rounded s (column i)) (rounded t (column j)) := by
  rw [Incomparable,comparison,comparison,column_le,column_le]
  exact ⟨fun e => h e.1,fun e => h e.1.symm⟩

theorem continuum_antichain (s t : Format) {a b : Code} (h : a ≠ b) :
    Incomparable (rounded s (graph a)) (rounded t (graph b)) := by
  rw [Incomparable,comparison,comparison,graph_le,graph_le]
  exact ⟨fun e => h e.1,fun e => h e.1.symm⟩

end MetaGrowth.Hardy.PA.Dag.Smoothing
