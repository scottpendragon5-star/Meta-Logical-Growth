import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Description systems, growth envelopes and optimal translation costs

This file formalizes the *abstract* layer of Paper I
("Growth Envelopes and Optimal Translation Costs in the Arithmetical Hierarchy").

* `DescSystem`  : an abstract description system, given by its complexity function
  `K : ℕ → ℕ∞` (`K m = ⊤` means that `m` has no description), such that only finitely
  many integers have descriptions of length `≤ n`.
* `DescSystem.G` : the growth envelope `G(n) = 1 + max {m | K m ≤ n}` (`max ∅ = 0`).
* `DescSystem.Missing` : the least integer with no description of length `≤ n`.
* `tau S₁ S₂` : the optimal (worst-case) translation cost
  `τ(n) = sup {K₂ m | K₁ m ≤ n}`.
* `ShiftLe`, `ShiftEquiv` : comparison up to a constant shift of the input.

Nothing here is specific to arithmetic; the arithmetic instances (witness absorption,
uniform satisfaction formulas, Post's theorem) are *not* formalized.
-/

open Set

namespace MetaGrowth

/-- An abstract description system. -/
structure DescSystem where
  /-- length of a shortest description (`⊤` if there is none) -/
  K : ℕ → ℕ∞
  /-- only finitely many integers have a description of length `≤ n` -/
  finite_le : ∀ n : ℕ, {m | K m ≤ n}.Finite

namespace DescSystem

variable (S : DescSystem)

/-- The integers having a description of length at most `n`. -/
def described (n : ℕ) : Set ℕ := {m | S.K m ≤ n}

lemma described_finite (n : ℕ) : (S.described n).Finite := S.finite_le n

variable {S}

lemma described_mono {n n' : ℕ} (h : n ≤ n') : S.described n ⊆ S.described n' :=
  fun m (hm : S.K m ≤ n) => (show S.K m ≤ n' from le_trans hm (by exact_mod_cast h))

variable (S)

/-- The growth envelope: one more than the largest integer with a description of
length `≤ n` (and `1` if there is none). -/
noncomputable def G (n : ℕ) : ℕ := 1 + sSup (S.described n)

/-- The least integer that has no description of length `≤ n`. -/
noncomputable def Missing (n : ℕ) : ℕ := sInf {m | (n : ℕ∞) < S.K m}

variable {S}

lemma one_le_G (n : ℕ) : 1 ≤ S.G n := by unfold G; omega

lemma lt_G {m n : ℕ} (h : S.K m ≤ n) : m < S.G n := by
  unfold G
  have := le_csSup (S.described_finite n).bddAbove h
  omega

lemma G_mono : Monotone S.G := by
  intro n n' h
  unfold G
  by_cases hne : (S.described n).Nonempty
  · have := csSup_le_csSup (S.described_finite n').bddAbove hne (described_mono h)
    omega
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]
    simp

/-- If something is described within budget `n`, then `G n - 1` is described within `n`. -/
lemma K_G_pred_le {n : ℕ} (hne : (S.described n).Nonempty) : S.K (S.G n - 1) ≤ n := by
  have := Nat.sSup_mem hne (S.described_finite n).bddAbove
  unfold G
  rw [Nat.add_sub_cancel_left]
  exact this

lemma described_nonempty_of_two_le_G {n : ℕ} (h : 2 ≤ S.G n) : (S.described n).Nonempty := by
  by_contra hne
  unfold G at h
  rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty] at h
  simp at h

lemma K_G_pred_le_of_two_le {n : ℕ} (h : 2 ≤ S.G n) : S.K (S.G n - 1) ≤ n :=
  K_G_pred_le (described_nonempty_of_two_le_G h)

/-! ### The `Missing` function (Proposition 3.1(2)) -/

lemma missing_set_nonempty (n : ℕ) : {m | (n : ℕ∞) < S.K m}.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have huniv : S.described n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro m
    by_contra hm
    have h' : (n : ℕ∞) < S.K m := not_le.1 hm
    have : m ∈ {m | (n : ℕ∞) < S.K m} := h'
    rw [h] at this
    exact this
  have := S.described_finite n
  rw [huniv] at this
  exact Set.infinite_univ this

/-- `Missing n` is indeed missing: it has no description of length `≤ n`. -/
lemma lt_K_missing (n : ℕ) : (n : ℕ∞) < S.K (S.Missing n) :=
  Nat.sInf_mem (missing_set_nonempty n)

/-- Every integer below `Missing n` is described within budget `n`. -/
lemma K_le_of_lt_missing {m n : ℕ} (h : m < S.Missing n) : S.K m ≤ n := by
  by_contra h'
  have := Nat.sInf_le (s := {m | (n : ℕ∞) < S.K m}) (not_le.1 h')
  unfold Missing at h
  omega

/-- Pigeonhole upper bound: `Missing n` is at most the number of described integers. -/
theorem missing_le_ncard (n : ℕ) : S.Missing n ≤ (S.described n).ncard := by
  have hsub : (↑(Finset.range (S.Missing n)) : Set ℕ) ⊆ S.described n := by
    intro m hm
    simp only [Finset.coe_range, Set.mem_Iio] at hm
    exact K_le_of_lt_missing hm
  have := Set.ncard_le_ncard hsub (S.described_finite n)
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

/-- Numeral lower bound: if `K m ≤ ν m` for a monotone `ν`, then every `m` with
`ν m ≤ n` lies below `Missing n`. -/
theorem lt_missing_of_numeral {ν : ℕ → ℕ} (hν : ∀ m, S.K m ≤ ν m) (hmono : Monotone ν)
    {m n : ℕ} (h : ν m ≤ n) : m < S.Missing n := by
  by_contra hm
  have h1 := lt_K_missing (S := S) n
  have h2 : S.K (S.Missing n) ≤ n :=
    (hν _).trans (by exact_mod_cast (hmono (not_lt.1 hm)).trans h)
  exact absurd h1 (not_lt.2 h2)

end DescSystem

open DescSystem

/-! ### Optimal translation cost -/

/-- The optimal translation cost `τ_{S₁→S₂}(n) = sup {K₂ m | K₁ m ≤ n}`. -/
noncomputable def tau (S₁ S₂ : DescSystem) (n : ℕ) : ℕ∞ :=
  ⨆ m ∈ S₁.described n, S₂.K m

variable {S₁ S₂ : DescSystem}

lemma le_tau {m n : ℕ} (h : S₁.K m ≤ n) : S₂.K m ≤ tau S₁ S₂ n :=
  le_iSup₂ (f := fun m (_ : m ∈ S₁.described n) => S₂.K m) m h

lemma tau_le_iff {n : ℕ} {x : ℕ∞} : tau S₁ S₂ n ≤ x ↔ ∀ m, S₁.K m ≤ n → S₂.K m ≤ x :=
  iSup₂_le_iff

lemma tau_mono : Monotone (tau S₁ S₂) := by
  intro n n' h
  rw [tau_le_iff]
  intro m hm
  exact le_tau (le_trans hm (by exact_mod_cast h))

/-- Proposition 3.1(1): for monotone `h`, a (not necessarily computable) translation of
cost `h` exists iff `τ ≤ h`. A translation of cost `h` means: every `m` with an
`S₁`-description of length `k` has an `S₂`-description of length `≤ h k`. -/
theorem translation_iff (h : ℕ → ℕ∞) (hh : Monotone h) :
    (∀ m (k : ℕ), S₁.K m = k → S₂.K m ≤ h k) ↔ ∀ n, tau S₁ S₂ n ≤ h n := by
  constructor
  · intro H n
    rw [tau_le_iff]
    intro m hm
    have hne : S₁.K m ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hm
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
    have hkn : k ≤ n := by
      rw [← hk] at hm
      exact_mod_cast hm
    exact (H m k hk.symm).trans (hh hkn)
  · intro H m k hk
    exact (le_tau (S₂ := S₂) (le_of_eq hk)).trans (H k)

/-- Enlarging the target system can only lower the translation cost. -/
lemma tau_anti_target {S₂' : DescSystem} (hle : ∀ m, S₂'.K m ≤ S₂.K m) (n : ℕ) :
    tau S₁ S₂' n ≤ tau S₁ S₂ n := by
  rw [tau_le_iff]
  intro m hm
  exact (hle m).trans (le_tau hm)

/-- If nothing is described within budget `n`, the translation cost at `n` is `0`. -/
lemma tau_eq_zero_of_empty {n : ℕ} (h : S₁.described n = ∅) : tau S₁ S₂ n = 0 := by
  apply le_antisymm _ zero_le
  rw [tau_le_iff]
  intro m hm
  have : m ∈ S₁.described n := hm
  rw [h] at this
  exact absurd this (Set.notMem_empty m)

/-- Proposition 3.1(3): if the target has "numerals" (`K₂ m ≤ ν m`, `ν` monotone), then
`τ(n) ≤ ν(G₁(n) - 1)`, the cost of the trivial translation that writes out the value. -/
theorem tau_le_numeral {ν : ℕ → ℕ} (hν : ∀ m, S₂.K m ≤ ν m) (hmono : Monotone ν) (n : ℕ) :
    tau S₁ S₂ n ≤ ν (S₁.G n - 1) := by
  rw [tau_le_iff]
  intro m hm
  have := lt_G hm
  exact (hν m).trans (by exact_mod_cast hmono (by omega))

/-! ### Comparison up to an input shift -/

/-- `f ≤ g` up to a constant shift of the input. -/
def ShiftLe (f g : ℕ → ℕ∞) : Prop := ∃ c : ℕ, ∀ n, f n ≤ g (n + c)

/-- Input-shift equivalence `f ≈_{+O(1)} g`: `f(n) ≤ g(n+c)` and `g(n) ≤ f(n+c)`.
This is *not* a bound on `|f(n) - g(n)|`. -/
def ShiftEquiv (f g : ℕ → ℕ∞) : Prop := ShiftLe f g ∧ ShiftLe g f

lemma ShiftLe.refl (f : ℕ → ℕ∞) : ShiftLe f f := ⟨0, fun n => by simp⟩

lemma ShiftLe.trans {f g h : ℕ → ℕ∞} (h₁ : ShiftLe f g) (h₂ : ShiftLe g h) : ShiftLe f h := by
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨c', hc'⟩ := h₂
  exact ⟨c + c', fun n => (hc n).trans (by simpa [add_assoc] using hc' (n + c))⟩

lemma ShiftEquiv.refl (f : ℕ → ℕ∞) : ShiftEquiv f f := ⟨.refl f, .refl f⟩

lemma ShiftEquiv.symm {f g : ℕ → ℕ∞} (h : ShiftEquiv f g) : ShiftEquiv g f := ⟨h.2, h.1⟩

lemma ShiftEquiv.trans {f g h : ℕ → ℕ∞} (h₁ : ShiftEquiv f g) (h₂ : ShiftEquiv g h) :
    ShiftEquiv f h := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Linear comparison `f ≤_Lin g`: `f(n) ≤ g(an+b)` for all `n`. -/
def LinLe (f g : ℕ → ℕ∞) : Prop := ∃ a b : ℕ, ∀ n, f n ≤ g (a * n + b)

lemma ShiftLe.linLe {f g : ℕ → ℕ∞} (h : ShiftLe f g) : LinLe f g := by
  obtain ⟨c, hc⟩ := h
  exact ⟨1, c, fun n => by simpa using hc n⟩

lemma LinLe.trans {f g h : ℕ → ℕ∞} (hg : Monotone h) (h₁ : LinLe f g) (h₂ : LinLe g h) :
    LinLe f h := by
  obtain ⟨a, b, hab⟩ := h₁
  obtain ⟨a', b', hab'⟩ := h₂
  refine ⟨a' * a, a' * b + b', fun n => (hab n).trans ((hab' _).trans (hg (le_of_eq ?_)))⟩
  ring

/-! ### Theorem B: the missing-value diagonalization principle -/

section TheoremB

variable {μ : ℕ → ℕ}

/-- Theorem B, lower bound. Assume
* (M1) `μ H` has no `S₂`-description of length `≤ H`, and
* (M2) `S₁` describes `μ H` uniformly from any description of `H` at extra cost `c`.
Then `G₁(n) ≤ τ(n + c)` whenever `G₁(n) ≥ 2`. -/
theorem diag_lower {c : ℕ}
    (M1 : ∀ H : ℕ, (H : ℕ∞) < S₂.K (μ H))
    (M2 : ∀ H : ℕ, S₁.K (μ H) ≤ S₁.K H + c)
    {n : ℕ} (hn : 2 ≤ S₁.G n) :
    (S₁.G n : ℕ∞) ≤ tau S₁ S₂ (n + c) := by
  set H := S₁.G n - 1 with hHdef
  have hH : S₁.K H ≤ n := K_G_pred_le_of_two_le hn
  have hμ : S₁.K (μ H) ≤ ((n + c : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]
    exact (M2 H).trans (add_le_add_left hH _)
  have h1 : S₂.K (μ H) ≤ tau S₁ S₂ (n + c) := le_tau hμ
  have h2 : ((H : ℕ) : ℕ∞) + 1 ≤ S₂.K (μ H) := Order.add_one_le_of_lt (M1 H)
  have hG : (S₁.G n : ℕ∞) = (H : ℕ∞) + 1 := by
    rw [hHdef]
    have : S₁.G n = S₁.G n - 1 + 1 := by omega
    conv_lhs => rw [this]
    push_cast
    rfl
  rw [hG]
  exact h2.trans h1

/-- Theorem B, upper bound. If `S₂` has numerals (`K₂ ≤ ν`, `ν` monotone) and `S₁`
describes some `f H > ν H` uniformly from `H` at extra cost `c'`, then `τ(n) < G₁(n+c')`. -/
theorem diag_upper {ν f : ℕ → ℕ} {c' : ℕ}
    (hν : ∀ m, S₂.K m ≤ ν m) (hmono : Monotone ν)
    (hf : ∀ H, ν H < f H) (hL : ∀ H, S₁.K (f H) ≤ S₁.K H + c') (n : ℕ) :
    tau S₁ S₂ n < S₁.G (n + c') := by
  by_cases hne : (S₁.described n).Nonempty
  · set H := S₁.G n - 1
    have hH : S₁.K H ≤ n := K_G_pred_le hne
    have hfH : S₁.K (f H) ≤ ((n + c' : ℕ) : ℕ∞) := by
      rw [Nat.cast_add]
      exact (hL H).trans (add_le_add_left hH _)
    have hlt : ν H < S₁.G (n + c') := (hf H).trans (lt_G hfH)
    exact lt_of_le_of_lt (tau_le_numeral hν hmono n) (by exact_mod_cast hlt)
  · rw [tau_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.1 hne)]
    have := one_le_G (S := S₁) (n + c')
    exact_mod_cast (show 0 < S₁.G (n + c') by omega)

/-- Theorem B (input-shift form): under (M1), (M2), numerals in `S₂`, linear closure of
`S₁` (in the form of `f`), and a non-degeneracy condition for small budgets,
`τ_{S₁→S₂} ≈_{+O(1)} G_{S₁}`. -/
theorem diag_shiftEquiv {c c' : ℕ} {ν f : ℕ → ℕ}
    (M1 : ∀ H : ℕ, (H : ℕ∞) < S₂.K (μ H))
    (M2 : ∀ H : ℕ, S₁.K (μ H) ≤ S₁.K H + c)
    (hν : ∀ m, S₂.K m ≤ ν m) (hmono : Monotone ν)
    (hf : ∀ H, ν H < f H) (hL : ∀ H, S₁.K (f H) ≤ S₁.K H + c')
    {n₀ m₀ : ℕ} (h₀ : S₁.K m₀ ≤ n₀) (h₀' : 1 ≤ S₂.K m₀) :
    ShiftEquiv (fun n => (S₁.G n : ℕ∞)) (tau S₁ S₂) := by
  refine ⟨⟨c + n₀, fun n => ?_⟩, ⟨c', fun n => (diag_upper hν hmono hf hL n).le⟩⟩
  by_cases hn : 2 ≤ S₁.G n
  · exact (diag_lower M1 M2 hn).trans (tau_mono (by omega))
  · have hG : S₁.G n = 1 := by have := one_le_G (S := S₁) n; omega
    show (S₁.G n : ℕ∞) ≤ _
    rw [hG]
    have : S₂.K m₀ ≤ tau S₁ S₂ (n + (c + n₀)) :=
      le_tau (le_trans h₀ (by exact_mod_cast (show n₀ ≤ n + (c + n₀) by omega)))
    exact_mod_cast h₀'.trans this

/-- The "missing value" construction: if `V H` is a finite set containing every integer
with an `S₂`-description of length `≤ H` (e.g. the least solutions of all formulas of
the target class of length `≤ H`), then `μ H := min (ℕ \ V H)` satisfies (M1). -/
theorem M1_of_cover (V : ℕ → Set ℕ) (hV : ∀ H, (V H).Finite)
    (hcover : ∀ (H : ℕ) m, S₂.K m ≤ H → m ∈ V H) :
    ∀ H : ℕ, (H : ℕ∞) < S₂.K (sInf (V H)ᶜ) := by
  intro H
  have hne : (V H)ᶜ.Nonempty := (hV H).infinite_compl.nonempty
  have hmem : sInf (V H)ᶜ ∈ (V H)ᶜ := Nat.sInf_mem hne
  by_contra hle
  exact hmem (hcover H _ (not_lt.1 hle))

/-- Corollary 3.4(1), corrected form: (M1) is inherited by every *subsystem* of the
target, i.e. by any `S₂` whose descriptions are among those of `S₂'` (`K₂' ≤ K₂`).
No decidability of the subclass is needed. -/
theorem M1_of_le {S₂' : DescSystem} (hle : ∀ m, S₂'.K m ≤ S₂.K m)
    (M1 : ∀ H : ℕ, (H : ℕ∞) < S₂'.K (μ H)) : ∀ H : ℕ, (H : ℕ∞) < S₂.K (μ H) :=
  fun H => (M1 H).trans_le (hle _)

/-- The trivial choice `μ = Missing_{S₂}` always satisfies (M1). -/
theorem M1_missing : ∀ H : ℕ, (H : ℕ∞) < S₂.K (S₂.Missing H) := lt_K_missing

end TheoremB

end MetaGrowth
