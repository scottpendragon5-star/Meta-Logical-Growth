import MetaGrowth.PAClassify

/-!
# Paper III, Theorem 6.5 for weighted tree syntax

All five inputs to the base progressiveness argument are ordered PA
proofs. The model construction is used only to establish existence
of fixed proofs, so its cost does not depend on the input n.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Routes Fm Build

theorem base_closure : Base.Closure (lang records) where
  classify := Henkin.classify_pa
  zero := Henkin.leaf_pa
  extendRun := Henkin.extend_pa
  successorRun := Henkin.finish_pa
  limitRun := Henkin.lift_pa

theorem base_progress_pa : PAProves (baseProgress (lang records)) :=
  Base.progress_pa _ base_closure

theorem verified_scripts : Templates (lang records) :=
  four_scripts (l := History.language records.domain (raw records) ((reach records 0 1 2).val p₀))
    base_progress_pa coverage_records

theorem quadratic_upper : UpperBound := Base.upper base_closure

theorem quadratic_family : ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ p : Book,
    0 < p.L ∧ p.line (p.L-1) = exs (History.delta n) ∧
    costOf p (History.delta n) ≤ A*n*n :=
  assemble (l := lang records) verified_scripts

/-- The minimum ranges over all admissible descriptions, not just the
explicit family. The length measure is Upper.costOf. -/
theorem quadratic_budget :
    ∃ A : ℕ, ∀ n : ℕ, 32 ≤ n → ∃ k, IsLeast (costs n) k ∧
      n*n < 128*k ∧ k ≤ A*n*n :=
  Base.minimum base_closure

end MetaGrowth.Hardy.PA.Upper
