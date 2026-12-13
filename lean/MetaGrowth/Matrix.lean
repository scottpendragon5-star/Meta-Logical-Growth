import MetaGrowth.Basic

/-!
# Monotonicity of translation costs (Paper I, Lemma 2.6)

The cost matrix of the five machine description systems (Paper I, Theorem 3.6) is derived
from three direct diagonalizations by two monotonicity principles:

* `tau_source_shift` : if `S₁'` is at most `a` worse than `S₁` (`K_{S₁'} ≤ K_{S₁} + a`),
  then `τ_{S₁→T}(n) ≤ τ_{S₁'→T}(n + a)`;
* `tau_target_shift` : if `T` is at most `b` worse than `T'` (`K_T ≤ K_{T'} + b`),
  then `τ_{S→T}(n) ≤ τ_{S→T'}(n) + b`.

`infinite_hard_of_tau` turns a translation cost that beats `g + C` for every `C` into
infinitely many values with `K_T(m) > g(K_S(m))`.
-/

namespace MetaGrowth

open DescSystem

variable {S S₁ S₁' T T' : DescSystem}

/-- Weakening the source by `a` shifts the cost by `a`. -/
theorem tau_source_shift {a : ℕ} (h : ∀ m, S₁'.K m ≤ S₁.K m + a) (n : ℕ) :
    tau S₁ T n ≤ tau S₁' T (n + a) := by
  rw [tau_le_iff]
  intro m hm
  apply le_tau
  calc S₁'.K m ≤ S₁.K m + a := h m
    _ ≤ (n : ℕ∞) + a := add_le_add_left hm _
    _ = ((n + a : ℕ) : ℕ∞) := by push_cast; ring

/-- Weakening the target by `b` raises the cost by at most `b`. -/
theorem tau_target_shift {b : ℕ} (h : ∀ m, T.K m ≤ T'.K m + b) (n : ℕ) :
    tau S T n ≤ tau S T' n + b := by
  rw [tau_le_iff]
  intro m hm
  exact (h m).trans (add_le_add_left (le_tau hm) _)

/-- If `τ_{S→T}` exceeds `g + C` somewhere for every constant `C`, then infinitely many
values satisfy `K_T(m) > g(K_S(m))`. -/
theorem infinite_hard_of_tau {g : ℕ → ℕ} (hg : Monotone g) (hfin : ∀ m, T.K m ≠ ⊤)
    (hbig : ∀ C : ℕ, ∃ n, (((g n + C : ℕ)) : ℕ∞) < tau S T n) :
    Set.Infinite {m | ∃ k : ℕ, S.K m = k ∧ ((g k : ℕ) : ℕ∞) < T.K m} := by
  intro hF
  set F := {m | ∃ k : ℕ, S.K m = k ∧ ((g k : ℕ) : ℕ∞) < T.K m}
  set C : ℕ := hF.toFinset.sup (fun m => (T.K m).toNat)
  obtain ⟨n, hn⟩ := hbig C
  have hle : tau S T n ≤ ((g n + C : ℕ) : ℕ∞) := by
    rw [tau_le_iff]
    intro m hm
    have hne : S.K m ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hm
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
    have hkn : k ≤ n := by rw [← hk] at hm; exact_mod_cast hm
    by_cases hmF : m ∈ F
    · have h1 : (T.K m).toNat ≤ C := Finset.le_sup (f := fun m => (T.K m).toNat)
        (hF.mem_toFinset.2 hmF)
      have h2 : T.K m = ((T.K m).toNat : ℕ∞) := (ENat.natCast_toNat (hfin m)).symm
      rw [h2]
      exact_mod_cast (h1.trans (Nat.le_add_left _ _))
    · have h3 : T.K m ≤ ((g k : ℕ) : ℕ∞) := by
        by_contra h4
        exact hmF ⟨k, hk.symm, not_le.1 h4⟩
      exact h3.trans (by exact_mod_cast (hg hkn).trans (Nat.le_add_right _ _))
  exact absurd hn (not_lt.2 hle)

end MetaGrowth

namespace MetaGrowth

open DescSystem

variable {S S' T : DescSystem}

/-- Weakening the source by `a` shifts the envelope by `a` (Lemma 2.6(1), envelope part). -/
theorem G_source_shift {a : ℕ} (h : ∀ m, S'.K m ≤ S.K m + a) (n : ℕ) :
    S.G n ≤ S'.G (n + a) := by
  unfold DescSystem.G
  have hsub : S.described n ⊆ S'.described (n + a) := by
    intro m hm
    show S'.K m ≤ ((n + a : ℕ) : ℕ∞)
    calc S'.K m ≤ S.K m + a := h m
      _ ≤ (n : ℕ∞) + a := add_le_add_left hm _
      _ = ((n + a : ℕ) : ℕ∞) := by push_cast; ring
  have := csSup_le_csSup' (S'.described_finite (n + a)).bddAbove hsub
  omega

/-- If the target is at most `b` worse than the source, the cost is at most `n + b`
(Lemma 2.6(3)). -/
theorem tau_le_of_le {b : ℕ} (h : ∀ m, T.K m ≤ S.K m + b) (n : ℕ) :
    tau S T n ≤ ((n + b : ℕ) : ℕ∞) := by
  rw [tau_le_iff]
  intro m hm
  calc T.K m ≤ S.K m + b := h m
    _ ≤ (n : ℕ∞) + b := add_le_add_left hm _
    _ = ((n + b : ℕ) : ℕ∞) := by push_cast; ring

end MetaGrowth
