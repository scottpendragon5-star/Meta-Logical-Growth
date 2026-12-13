import MetaGrowth.Basic
import Mathlib.Data.Nat.Log

/-!
# Abstract corollaries of Theorem B

* `infinite_hard_values` : the abstract form of Corollary 3.2 — under (M1), (M2) and
  numerals in the target, *any* monotone cost bound `g` that is eventually beaten by the
  envelope (`g (n + c) < G₁ n`) fails on infinitely many integers. In the arithmetic
  instance, `g` ranges over the `A^{(k)}`-computable functions, which are dominated by
  `G₁ ≈ BB^{A^{(k)}}`; that domination fact itself is not formalized here.
* `tau_le_log_of_numeral` : at a *fixed* budget the optimal cost is bounded by the numeral
  cost of the envelope (so `τ(n)/G(n) → 0` when numerals are logarithmic); this is the
  reason Theorem 3 is an input-shift equivalence and not a pointwise one.
-/

open Set

namespace MetaGrowth

open DescSystem

variable {S₁ S₂ : DescSystem} {μ : ℕ → ℕ}

/-- Corollary 3.2, abstract form. -/
theorem infinite_hard_values {c n₁ : ℕ} {g ν : ℕ → ℕ} (hg : Monotone g)
    (M1 : ∀ H : ℕ, (H : ℕ∞) < S₂.K (μ H))
    (M2 : ∀ H : ℕ, S₁.K (μ H) ≤ S₁.K H + c)
    (hν : ∀ m, S₂.K m ≤ ν m)
    (hdom : ∀ n, n₁ ≤ n → g (n + c) < S₁.G n)
    (hunb : ∀ B : ℕ, ∃ n, B < S₁.G n) :
    {m | ∃ k : ℕ, S₁.K m = k ∧ (g k : ℕ∞) < S₂.K m}.Infinite := by
  intro hfin
  -- a bound for `ν` on the (finite) set of hard values
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ m ∈ {m | ∃ k : ℕ, S₁.K m = k ∧ (g k : ℕ∞) < S₂.K m}, ν m ≤ B :=
    ⟨hfin.toFinset.sup ν, fun m hm => Finset.le_sup (f := ν) (hfin.mem_toFinset.2 hm)⟩
  obtain ⟨n₂, hn₂⟩ := hunb (B + 1)
  set n := max n₁ n₂
  have hGn : B + 1 < S₁.G n := lt_of_lt_of_le hn₂ (G_mono (le_max_right _ _))
  set H := S₁.G n - 1
  have hH : S₁.K H ≤ n := K_G_pred_le_of_two_le (by omega)
  -- the witness `μ H`
  have hK1 : S₁.K (μ H) ≤ ((n + c : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]; exact (M2 H).trans (add_le_add_left hH _)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hK1)
  have hkle : k ≤ n + c := by rw [← hk] at hK1; exact_mod_cast hK1
  have hK2 : ((S₁.G n : ℕ) : ℕ∞) ≤ S₂.K (μ H) := by
    have h := Order.add_one_le_of_lt (M1 H)
    have : S₁.G n = H + 1 := by omega
    rw [this]; push_cast; exact h
  have hmem : μ H ∈ {m | ∃ k : ℕ, S₁.K m = k ∧ (g k : ℕ∞) < S₂.K m} := by
    refine ⟨k, hk.symm, lt_of_lt_of_le ?_ hK2⟩
    exact_mod_cast lt_of_le_of_lt (hg hkle) (hdom n (le_max_left _ _))
  have h1 : S₂.K (μ H) ≤ B := (hν _).trans (by exact_mod_cast hB _ hmem)
  have h2 : ((B : ℕ) : ℕ∞) < S₂.K (μ H) :=
    lt_of_lt_of_le (by exact_mod_cast (show B < S₁.G n by omega)) hK2
  exact absurd h1 (not_le.2 h2)

/-- At a fixed budget the optimal cost is at most the numeral cost of the envelope. -/
theorem tau_le_log_of_numeral {a b : ℕ}
    (hν : ∀ m, S₂.K m ≤ ((a * Nat.log 2 (m + 2) + b : ℕ) : ℕ∞)) (n : ℕ) :
    tau S₁ S₂ n ≤ ((a * Nat.log 2 (S₁.G n + 1) + b : ℕ) : ℕ∞) := by
  have hmono : Monotone (fun m => a * Nat.log 2 (m + 2) + b) := by
    intro x y hxy
    have := Nat.log_mono_right (b := 2) (show x + 2 ≤ y + 2 by omega)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a this) b
  have h := tau_le_numeral (S₁ := S₁) hν hmono n
  have hG := one_le_G (S := S₁) n
  rwa [show S₁.G n - 1 + 2 = S₁.G n + 1 by omega] at h

end MetaGrowth
