import Mathlib

/-!
# Machine dependence of the cost `Min → Co` (Paper I, Theorem 3.14(2))

Paper I, Theorem 3.14(2) builds, from an arbitrary printing machine `V₀` and a family of
`Π₂` gates, a printing machine `V` that is optimal by prefixing and whose optimal
translation cost `τ = τ_{Min→Co}` satisfies, for all large `n`,

  `τ(n) = ℓ*ₙ - 1` if the gate with index `n - 3` is open, and `τ(n) = ℓ*ₙ` otherwise,

where `ℓ*ₙ = 2^(lit x* + 2) * (2(n-3)+1)` and `x*` is the largest `Min` value of a `V₀`
program of length `≤ n - 4`. The degree-theoretic conclusions then follow, because
`ℓ*ₙ` is computable from `X'` and the gate index `n - 3` ranges over all numbers.

This file verifies the combinatorial content of that proof at the level of printed sets:

* `Forbid.spec` : downward forbidding inside a finite interval
  (the candidates `d_s(ℓ)`);
* `Mover.isCo_iff`, `Mover.exists_hole` : the `Π₂` mover, i.e. a gated literal is a
  co-singleton description exactly when its gate fires infinitely often;
* `Machine.V` : the machine, with `Machine.V_universal` (optimality by prefixing);
* `Machine.KCo_d` : the exact co-singleton complexity of the diagonal values
  (the Claim in the proof);
* `Machine.tau_eq` : the displayed formula for `τ(n)`.

Machines are modelled by their stage-wise printed finite sets `P r s` (monotone in `s`);
the printed set is their union. Computability of the construction relative to `X`, and the
complexity calculations (`ℓ*ₙ` is `X'`-computable, the gate is `Π₂(X)`), are not
formalized.

One difference from the paper's wording: at each stage the forbidding process acts at most
once instead of repeating until no rule applies. The limit has the same properties, and
the paper now uses the one-action form.
-/

namespace MetaGrowth.MinToCo

/-! ## Downward forbidding -/

namespace Forbid

variable {α : Type*} [DecidableEq α] (lo hi : ℕ) (Q : Finset α) (P : α → ℕ → Finset ℕ)

/-- One stage of the process: if some unused competitor `q ∈ Q` currently leaves exactly
the candidate uncovered in `J = [lo, hi)`, it is marked as used and the candidate moves
down by one. -/
noncomputable def step (s : ℕ) (st : ℕ × Finset α) : ℕ × Finset α := by
  classical
  exact if h : ∃ q ∈ Q, q ∉ st.2 ∧ Finset.Ico lo hi \ P q s = {st.1} then
    (st.1 - 1, insert (Classical.choose h) st.2) else st

/-- The state (candidate, used competitors) after `s` stages. -/
noncomputable def state : ℕ → ℕ × Finset α
  | 0 => (hi - 1, ∅)
  | s + 1 => step lo hi Q P s (state s)

/-- The candidate at stage `s`. -/
noncomputable def cand (s : ℕ) : ℕ := (state lo hi Q P s).1

/-- The printed set of a competitor. -/
def W (q : α) : Set ℕ := {j | ∃ s, j ∈ P q s}

variable {lo hi Q P}

lemma step_cases (s : ℕ) (st : ℕ × Finset α) :
    step lo hi Q P s st = st ∨
      ∃ q ∈ Q, q ∉ st.2 ∧ Finset.Ico lo hi \ P q s = {st.1} ∧
        step lo hi Q P s st = (st.1 - 1, insert q st.2) := by
  classical
  unfold step
  split_ifs with h
  · right
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
    exact ⟨_, h1, h2, h3, rfl⟩
  · left; rfl

variable (hQ : lo + Q.card < hi)
include hQ

/-- Invariant: the used competitors lie in `Q`, and candidate plus number of used
competitors is `hi - 1`. -/
lemma invariant (s : ℕ) :
    (state lo hi Q P s).2 ⊆ Q ∧
      (state lo hi Q P s).1 + (state lo hi Q P s).2.card = hi - 1 := by
  classical
  induction s with
  | zero => simp [state]
  | succ s ih =>
    obtain ⟨hsub, hsum⟩ := ih
    have e : state lo hi Q P (s + 1) = step lo hi Q P s (state lo hi Q P s) := rfl
    rw [e]
    rcases step_cases s (state lo hi Q P s) with h | ⟨q, hq, hnot, -, h⟩
    · rw [h]; exact ⟨hsub, hsum⟩
    · rw [h]
      have hlt : (state lo hi Q P s).2.card < Q.card :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2 ⟨q, hq, hnot⟩)
      refine ⟨Finset.insert_subset hq hsub, ?_⟩
      show (state lo hi Q P s).1 - 1 + (insert q (state lo hi Q P s).2).card = hi - 1
      rw [Finset.card_insert_of_notMem hnot]
      omega

lemma used_subset (s : ℕ) : (state lo hi Q P s).2 ⊆ Q := (invariant hQ s).1

lemma cand_add_card (s : ℕ) :
    cand lo hi Q P s + (state lo hi Q P s).2.card = hi - 1 := (invariant hQ s).2

lemma card_used_le (s : ℕ) : (state lo hi Q P s).2.card ≤ Q.card :=
  Finset.card_le_card (used_subset hQ s)

/-- The candidate always lies in `J = [lo, hi)`. -/
lemma cand_mem (s : ℕ) : cand lo hi Q P s ∈ Finset.Ico lo hi := by
  have h1 := cand_add_card hQ (P := P) s
  have h2 := card_used_le hQ (P := P) s
  simp only [Finset.mem_Ico]
  omega

omit hQ in
lemma used_mono (s : ℕ) : (state lo hi Q P s).2 ⊆ (state lo hi Q P (s + 1)).2 := by
  show _ ⊆ (step lo hi Q P s (state lo hi Q P s)).2
  rcases step_cases s (state lo hi Q P s) with h | ⟨q, -, -, -, h⟩
  · rw [h]
  · rw [h]; exact Finset.subset_insert _ _

omit hQ in
lemma used_mono' {s t : ℕ} (h : s ≤ t) :
    (state lo hi Q P s).2 ⊆ (state lo hi Q P t).2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (used_mono _)

lemma cand_anti {s t : ℕ} (h : s ≤ t) : cand lo hi Q P t ≤ cand lo hi Q P s := by
  have h1 := cand_add_card hQ (P := P) s
  have h2 := cand_add_card hQ (P := P) t
  have h3 := Finset.card_le_card (used_mono' (lo := lo) (hi := hi) (Q := Q) (P := P) h)
  omega

/-- The process stabilizes. -/
lemma eventually_const :
    ∃ s₀, ∀ s ≥ s₀, state lo hi Q P s = state lo hi Q P s₀ := by
  classical
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ s, (state lo hi Q P s).2.card ≤ (state lo hi Q P s₀).2.card := by
    by_contra h
    push Not at h
    have hk : ∀ k, ∃ s, k ≤ (state lo hi Q P s).2.card := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨s, hs⟩ := ih
        obtain ⟨t, ht⟩ := h s
        exact ⟨t, by omega⟩
    obtain ⟨s, hs⟩ := hk (Q.card + 1)
    have := card_used_le hQ (P := P) s
    omega
  refine ⟨s₀, fun s hs => ?_⟩
  have hsub := used_mono' (lo := lo) (hi := hi) (Q := Q) (P := P) hs
  have heq : (state lo hi Q P s).2 = (state lo hi Q P s₀).2 :=
    (Finset.eq_of_subset_of_card_le hsub (hs₀ s)).symm
  have h1 := cand_add_card hQ (P := P) s
  have h2 := cand_add_card hQ (P := P) s₀
  rw [heq] at h1
  exact Prod.ext (by unfold cand at h1 h2; omega) heq

/-- **Downward forbidding.** The candidate reaches a limit `d ∈ [lo, hi)`, lies above it at
every stage, and no competitor with monotone approximations prints exactly `ℕ ∖ {d}`. -/
theorem spec (hP : ∀ q, Monotone (P q)) :
    ∃ d ∈ Finset.Ico lo hi, (∃ s₀, ∀ s ≥ s₀, cand lo hi Q P s = d) ∧
      (∀ s, d ≤ cand lo hi Q P s) ∧ ∀ q ∈ Q, ¬ ∀ j, j ∈ W P q ↔ j ≠ d := by
  classical
  obtain ⟨s₀, hs₀⟩ := eventually_const hQ (P := P)
  set d := cand lo hi Q P s₀ with hd
  have hconst : ∀ s ≥ s₀, cand lo hi Q P s = d := fun s hs => by
    simp only [hd, cand, hs₀ s hs]
  have hle : ∀ s, d ≤ cand lo hi Q P s := fun s => by
    rcases le_total s s₀ with h | h
    · exact cand_anti hQ h
    · exact (hconst s h).ge
  refine ⟨d, cand_mem hQ s₀, ⟨s₀, hconst⟩, hle, fun q hq hco => ?_⟩
  have hdW : d ∉ W P q := fun h => (hco d).1 h rfl
  by_cases hused : q ∈ (state lo hi Q P s₀).2
  · -- `q` was used at some stage `t`
    obtain ⟨t, hnt, ht⟩ : ∃ t, q ∉ (state lo hi Q P t).2 ∧ q ∈ (state lo hi Q P (t + 1)).2 := by
      by_contra hcon
      push Not at hcon
      have : ∀ t, q ∉ (state lo hi Q P t).2 := by
        intro t
        induction t with
        | zero => simp [state]
        | succ t ih => exact fun h => (hcon t ih) h
      exact this s₀ hused
    have hstep : state lo hi Q P (t + 1) = step lo hi Q P t (state lo hi Q P t) := rfl
    rcases step_cases t (state lo hi Q P t) with h | ⟨q', -, hq'not, hJ, h⟩
    · rw [hstep, h] at ht; exact hnt ht
    · rw [hstep, h] at ht
      have hqq : q = q' := by
        rcases Finset.mem_insert.1 ht with h' | h'
        · exact h'
        · exact absurd h' hnt
      subst hqq
      -- the candidate dropped below `cand t`
      have hlt : d < cand lo hi Q P t := by
        have h1 := cand_add_card hQ (P := P) t
        have h2 := cand_add_card hQ (P := P) (t + 1)
        have h3 : (state lo hi Q P (t + 1)).2.card = (state lo hi Q P t).2.card + 1 := by
          rw [hstep, h]; exact Finset.card_insert_of_notMem hnt
        have h4 := hle (t + 1)
        omega
      have hdJ : d ∈ Finset.Ico lo hi := cand_mem hQ s₀
      have : d ∈ P q t := by
        by_contra hn
        have : d ∈ Finset.Ico lo hi \ P q t := Finset.mem_sdiff.2 ⟨hdJ, hn⟩
        rw [hJ, Finset.mem_singleton] at this
        exact absurd this (ne_of_lt hlt)
      exact hdW ⟨t, this⟩
  · -- `q` is never used, yet eventually leaves exactly `d` uncovered
    have hfin : ∃ s₁, ∀ j ∈ Finset.Ico lo hi, j ≠ d → j ∈ P q s₁ := by
      have : ∀ j ∈ (Finset.Ico lo hi).erase d, ∃ s, j ∈ P q s := fun j hj =>
        (hco j).2 (Finset.ne_of_mem_erase hj)
      choose! f hf using this
      refine ⟨((Finset.Ico lo hi).erase d).sup f, fun j hj hjd => ?_⟩
      have hj' : j ∈ (Finset.Ico lo hi).erase d := Finset.mem_erase.2 ⟨hjd, hj⟩
      exact hP q (Finset.le_sup hj') (hf j hj')
    obtain ⟨s₁, hs₁⟩ := hfin
    set s := max s₀ s₁
    have hJ : Finset.Ico lo hi \ P q s = {cand lo hi Q P s} := by
      rw [hconst s (le_max_left _ _)]
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hjn⟩
        by_contra hjd
        exact hjn (hP q (le_max_right _ _) (hs₁ j hj hjd))
      · rintro rfl
        exact ⟨cand_mem hQ s₀, fun h => hdW ⟨s, h⟩⟩
    have hqs : q ∉ (state lo hi Q P s).2 := by rwa [hs₀ s (le_max_left _ _)]
    have hstep : state lo hi Q P (s + 1) = step lo hi Q P s (state lo hi Q P s) := rfl
    have hgrow : (state lo hi Q P s).2.card < (state lo hi Q P (s + 1)).2.card := by
      rcases step_cases s (state lo hi Q P s) with h | ⟨q', -, hq'n, -, h⟩
      · exfalso
        unfold step at h
        rw [dite_eq_left ⟨q, hq, hqs, hJ⟩] at h
        have := congrArg Prod.snd h
        simp only at this
        exact (Finset.insert_ne_self.2 (Classical.choose_spec
          (⟨q, hq, hqs, hJ⟩ : ∃ q ∈ Q, q ∉ (state lo hi Q P s).2 ∧
            Finset.Ico lo hi \ P q s = {(state lo hi Q P s).1})).2.1) this
      · rw [hstep, h, Finset.card_insert_of_notMem hq'n]; omega
    rw [hs₀ (s + 1) (by omega), hs₀ s (le_max_left _ _)] at hgrow
    exact lt_irrefl _ hgrow

end Forbid


/-! ## The `Π₂` mover (gated literals) -/

namespace Mover

open Classical

variable (v : ℕ) (G : ℕ → Prop)

/-- A fresh mover: larger than `s` and `y`, and different from `v`. -/
def fresh (s y : ℕ) : ℕ := if max s y + 1 = v then max s y + 2 else max s y + 1

/-- The mover at stage `s`; it is replaced at every stage at which the gate `G` fires. -/
noncomputable def y : ℕ → ℕ
  | 0 => if v = 0 then 1 else 0
  | s + 1 => if G s then fresh v s (y s) else y s

/-- The set printed by a gated literal for `v`: at stage `s` every number `< s` except `v`
and the current mover, and the current mover when the gate fires. -/
def gateSet : Set ℕ :=
  {j | ∃ s, (j < s ∧ j ≠ v ∧ j ≠ y v G s) ∨ (G s ∧ j = y v G s)}

variable {v G}

lemma fresh_ne (s y : ℕ) : fresh v s y ≠ v := by
  unfold fresh; split_ifs <;> omega

lemma lt_fresh (s y : ℕ) : max s y < fresh v s y := by
  unfold fresh; split_ifs <;> omega

lemma y_ne (s : ℕ) : y v G s ≠ v := by
  induction s with
  | zero => simp only [y]; split_ifs <;> omega
  | succ s ih => simp only [y]; split_ifs; exacts [fresh_ne _ _, ih]

lemma y_succ_of_not {s : ℕ} (h : ¬ G s) : y v G (s + 1) = y v G s := by
  simp [y, h]

lemma y_le_succ (s : ℕ) : y v G s ≤ y v G (s + 1) := by
  by_cases h : G s
  · simp only [y, h, ite_true]; exact (le_max_right _ _).trans (lt_fresh _ _).le
  · rw [y_succ_of_not h]

lemma y_mono {s t : ℕ} (h : s ≤ t) : y v G s ≤ y v G t := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (y_le_succ _)

lemma lt_y_succ {s : ℕ} (h : G s) : max s (y v G s) < y v G (s + 1) := by
  simp only [y, h, ite_true]; exact lt_fresh _ _

/-- Once the mover has changed after stage `s`, it is larger than `s`. -/
lemma y_eq_or_lt {s t : ℕ} (h : s ≤ t) : y v G t = y v G s ∨ s < y v G t := by
  induction t, h using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ t hst ih =>
    by_cases hg : G t
    · right; have := lt_y_succ (v := v) hg; omega
    · rw [y_succ_of_not hg]; exact ih

lemma not_mem_self : v ∉ gateSet v G := by
  rintro ⟨s, ⟨-, h, -⟩ | ⟨-, h⟩⟩
  · exact h rfl
  · exact y_ne s h.symm

/-- **The mover.** A gated literal for `v` prints exactly `ℕ ∖ {v}` iff its gate fires
infinitely often. -/
theorem isCo_iff : (∀ j, j ∈ gateSet v G ↔ j ≠ v) ↔ {s | G s}.Infinite := by
  constructor
  · intro hco
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨s₀, hs₀⟩ := hfin.bddAbove
    have hno : ∀ s, s₀ < s → ¬ G s := fun s hs hg => absurd (hs₀ hg) (by omega)
    set ys := y v G (s₀ + 1)
    have hconst : ∀ s ≥ s₀ + 1, y v G s = ys := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ t ht ih => rw [y_succ_of_not (hno t (by omega)), ih]
    have hmem := (hco ys).2 (y_ne _)
    obtain ⟨s, ⟨hlt, -, hne⟩ | ⟨hg, heq⟩⟩ := hmem
    · rcases le_total s (s₀ + 1) with h | h
      · rcases y_eq_or_lt (v := v) (G := G) h with h' | h'
        · exact hne h'
        · omega
      · exact hne (hconst s h).symm
    · have hs : s ≤ s₀ := hs₀ hg
      have h1 := lt_y_succ (v := v) hg
      have h2 := y_mono (v := v) (G := G) (show s + 1 ≤ s₀ + 1 by omega)
      omega
  · intro hinf j
    refine ⟨fun hj hjv => not_mem_self (hjv ▸ hj), fun hjv => ?_⟩
    by_cases hj : j = y v G (j + 1)
    · -- wait for the next gate stage; the mover does not change before it
      have hex : ∃ t, j + 1 ≤ t ∧ G t := by
        obtain ⟨t, ht, hlt⟩ := hinf.exists_gt (j + 1)
        exact ⟨t, hlt.le, ht⟩
      let t := Nat.find hex
      have ht : j + 1 ≤ t ∧ G t := Nat.find_spec hex
      have hconst : ∀ u, j + 1 ≤ u → u ≤ t → y v G u = y v G (j + 1) := by
        intro u hu hut
        induction u, hu using Nat.le_induction with
        | base => rfl
        | succ u hu ih =>
          have hng : ¬ G u := fun hg => Nat.find_min hex (by omega : u < t) ⟨hu, hg⟩
          rw [y_succ_of_not hng, ih (by omega)]
      exact ⟨t, Or.inr ⟨ht.2, by rw [hconst t ht.1 le_rfl]; exact hj⟩⟩
    · exact ⟨j + 1, Or.inl ⟨Nat.lt_succ_self _, hjv, hj⟩⟩

/-- A gated literal misses at most one number besides `v`. -/
theorem exists_hole : ∃ y', ∀ j, j ≠ v → j ≠ y' → j ∈ gateSet v G := by
  by_cases hinf : {s | G s}.Infinite
  · exact ⟨v, fun j hj _ => (isCo_iff.2 hinf j).2 hj⟩
  · rw [Set.not_infinite] at hinf
    obtain ⟨s₀, hs₀⟩ := hinf.bddAbove
    have hno : ∀ s, s₀ < s → ¬ G s := fun s hs hg => absurd (hs₀ hg) (by omega)
    refine ⟨y v G (s₀ + 1), fun j hjv hjy => ?_⟩
    have hconst : ∀ s ≥ s₀ + 1, y v G s = y v G (s₀ + 1) := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ t ht ih => rw [y_succ_of_not (hno t (by omega)), ih]
    refine ⟨max (j + 1) (s₀ + 1), Or.inl ⟨by omega, hjv, ?_⟩⟩
    rw [hconst _ (le_max_right _ _)]; exact hjy

end Mover


/-! ## Literal lengths, the intervals `J_ℓ`, and the levels `ℓ(x,k)` -/

namespace Arith

/-- The length of the literal `01w` describing `m`: `⌊log₂(m+1)⌋ + 2`. -/
def lit (m : ℕ) : ℕ := Nat.log 2 (m + 1) + 2

/-- `J_ℓ = [2^(ℓ-2) - 1, 2^(ℓ-1) - 1)`, the numbers whose literal has length `ℓ`. -/
def J (ℓ : ℕ) : Finset ℕ := Finset.Ico (2 ^ (ℓ - 2) - 1) (2 ^ (ℓ - 1) - 1)

/-- The level of the special value built from `x` with special part of length `k`. -/
def ell (x k : ℕ) : ℕ := 2 ^ (lit x + 2) * (2 * k + 1)

/-- The gate index of a level: the `k` with `ℓ = 2^a (2k+1)`. -/
def kappa (ℓ : ℕ) : ℕ := ℓ / 2 ^ padicValNat 2 ℓ / 2

lemma lit_mono : Monotone lit := fun _ _ h => by
  unfold lit; have := Nat.log_mono_right (b := 2) (Nat.add_le_add_right h 1); omega

lemma two_le_lit (m : ℕ) : 2 ≤ lit m := by unfold lit; omega

lemma lit_two : lit 2 = 3 := by
  unfold lit
  have : Nat.log 2 3 = 1 := by
    rw [Nat.log_eq_iff (Or.inl one_ne_zero)]; norm_num
  rw [this]

lemma lit_eq_iff {m L : ℕ} : lit m = L + 2 ↔ 2 ^ L ≤ m + 1 ∧ m + 1 < 2 ^ (L + 1) := by
  unfold lit
  rw [← Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  omega

lemma mem_J_iff {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) : m ∈ J ℓ ↔ lit m = ℓ := by
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 2 := ⟨ℓ - 2, by omega⟩
  rw [lit_eq_iff, J, Finset.mem_Ico]
  have h1 : L + 2 - 2 = L := by omega
  have h2 : L + 2 - 1 = L + 1 := by omega
  rw [h1, h2]
  have := Nat.one_le_two_pow (n := L)
  have := Nat.one_le_two_pow (n := L + 1)
  omega

lemma card_J {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (J ℓ).card = 2 ^ (ℓ - 2) := by
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 2 := ⟨ℓ - 2, by omega⟩
  rw [J, Nat.card_Ico]
  have h1 : L + 2 - 2 = L := by omega
  have h2 : L + 2 - 1 = L + 1 := by omega
  rw [h1, h2, pow_succ]
  have := Nat.one_le_two_pow (n := L)
  omega

lemma lt_of_mem_J {ℓ ℓ' a b : ℕ} (hℓ : 2 ≤ ℓ) (h : ℓ < ℓ') (ha : a ∈ J ℓ) (hb : b ∈ J ℓ') :
    a < b := by
  rw [mem_J_iff hℓ] at ha
  rw [mem_J_iff (by omega)] at hb
  by_contra hba
  have := lit_mono (not_lt.1 hba)
  omega

lemma pos_of_mem_J {ℓ a : ℕ} (hℓ : 3 ≤ ℓ) (ha : a ∈ J ℓ) : 1 ≤ a := by
  rw [mem_J_iff (by omega)] at ha
  by_contra h
  have : a = 0 := by omega
  subst this
  simp [lit] at ha
  omega

lemma lit_add_two_le_ell (x k : ℕ) : lit x + 2 ≤ ell x k := by
  unfold ell
  have h1 : lit x + 2 < 2 ^ (lit x + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (lit x + 2) ≤ 2 ^ (lit x + 2) * (2 * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma sixteen_le_ell (x k : ℕ) : 16 ≤ ell x k := by
  unfold ell
  have : 2 ^ 4 ≤ 2 ^ (lit x + 2) := Nat.pow_le_pow_right (by norm_num) (by have := two_le_lit x; omega)
  have h2 : 2 ^ (lit x + 2) ≤ 2 ^ (lit x + 2) * (2 * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  norm_num at this
  omega

/-- The levels of all special values other than the top one are at least two below it. -/
lemma ell_gap {x x' k k' : ℕ} (hx : lit x ≤ lit x') (hk : k ≤ k')
    (hne : ¬ (lit x = lit x' ∧ k = k')) : ell x k + 2 ≤ ell x' k' := by
  unfold ell
  set a := lit x
  set b := lit x'
  have hb2 : 4 ≤ 2 ^ (b + 2) := by
    have : 2 ^ 2 ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  by_cases hab : a = b
  · have hkk : k < k' := by omega
    rw [hab]
    have : 2 ^ (b + 2) * (2 * k + 1) + 2 ^ (b + 2) * 2 ≤ 2 ^ (b + 2) * (2 * k' + 1) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  · have hlt : a + 1 ≤ b := by omega
    have h1 : 2 ^ (a + 2) * 2 ≤ 2 ^ (b + 2) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (a + 2) * (2 * k + 1) * 2 ≤ 2 ^ (b + 2) * (2 * k' + 1) := by
      calc 2 ^ (a + 2) * (2 * k + 1) * 2 = 2 ^ (a + 2) * 2 * (2 * k + 1) := by ring
        _ ≤ 2 ^ (b + 2) * (2 * k' + 1) := Nat.mul_le_mul h1 (by omega)
    have h3 : 2 ≤ 2 ^ (a + 2) * (2 * k + 1) := by
      have : 4 ≤ 2 ^ (a + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have : 2 ^ (a + 2) ≤ 2 ^ (a + 2) * (2 * k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega

lemma kappa_ell (x k : ℕ) : kappa (ell x k) = k := by
  unfold kappa ell
  have hodd : padicValNat 2 (2 * k + 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  have hv : padicValNat 2 (2 ^ (lit x + 2) * (2 * k + 1)) = lit x + 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow, hodd, add_zero]
  rw [hv, Nat.mul_div_cancel_left _ (by positivity)]
  omega

/-! ### Strings and literals -/

/-- All strings of length exactly `n`. -/
def strsEq : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (strsEq n).image (List.cons false) ∪ (strsEq n).image (List.cons true)

lemma mem_strsEq {n : ℕ} {q : List Bool} : q ∈ strsEq n ↔ q.length = n := by
  induction n generalizing q with
  | zero => simp [strsEq]
  | succ n ih =>
    cases q with
    | nil => simp [strsEq]
    | cons b q => cases b <;> simp [strsEq, ih]

lemma card_strsEq (n : ℕ) : (strsEq n).card ≤ 2 ^ n := by
  induction n with
  | zero => simp [strsEq]
  | succ n ih =>
    simp only [strsEq]
    calc _ ≤ ((strsEq n).image (List.cons false)).card +
          ((strsEq n).image (List.cons true)).card := Finset.card_union_le _ _
      _ ≤ (strsEq n).card + (strsEq n).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega

/-- All strings of length `≤ L`. -/
def strs (L : ℕ) : Finset (List Bool) := (Finset.range (L + 1)).biUnion strsEq

lemma mem_strs {L : ℕ} {q : List Bool} : q ∈ strs L ↔ q.length ≤ L := by
  simp only [strs, Finset.mem_biUnion, Finset.mem_range, mem_strsEq]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨q.length, by omega, rfl⟩

lemma sum_two_pow_lt (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma card_strs_lt (L : ℕ) : (strs L).card < 2 ^ (L + 1) :=
  calc (strs L).card ≤ ∑ i ∈ Finset.range (L + 1), (strsEq i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (L + 1), 2 ^ i := Finset.sum_le_sum fun i _ => card_strsEq i
    _ < 2 ^ (L + 1) := sum_two_pow_lt _

/-- A bijection between strings of length `L` and `Fin (2^L)`. -/
noncomputable def vecEquiv (L : ℕ) : List.Vector Bool L ≃ Fin (2 ^ L) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The number named by the literal string `w`: length-lexicographic order. -/
noncomputable def iota (w : List Bool) : ℕ :=
  2 ^ w.length - 1 + (vecEquiv w.length ⟨w, rfl⟩ : ℕ)

lemma lit_iota (w : List Bool) : lit (iota w) = w.length + 2 := by
  rw [lit_eq_iff, iota]
  have h1 := (vecEquiv w.length ⟨w, rfl⟩).isLt
  have h2 := Nat.one_le_two_pow (n := w.length)
  rw [pow_succ]
  omega

lemma vec_key {L : ℕ} (u : List.Vector Bool L) :
    (vecEquiv u.1.length ⟨u.1, rfl⟩ : ℕ) = (vecEquiv L u : ℕ) := by
  obtain ⟨w, rfl⟩ := u; rfl

lemma exists_iota (m : ℕ) : ∃ w, iota w = m ∧ w.length + 2 = lit m := by
  set L := Nat.log 2 (m + 1)
  have hL1 : 2 ^ L ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
  have hL2 : m + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hi : m + 1 - 2 ^ L < 2 ^ L := by rw [pow_succ] at hL2; omega
  set v := (vecEquiv L).symm ⟨m + 1 - 2 ^ L, hi⟩
  refine ⟨v.1, ?_, by rw [v.2]; rfl⟩
  rw [iota, vec_key, Equiv.apply_symm_apply, v.2]
  simp only
  omega

end Arith


/-! ## The machine `V` and the cost `τ` -/

namespace Machine

open Arith Classical

-- `P₀ q s`: the numbers printed by the given machine `V₀` on `q` within `s` steps.
-- `G κ s`: the gate with index `κ` fires at stage `s`.
variable (P₀ : List Bool → ℕ → Finset ℕ) (G : ℕ → ℕ → Prop)

/-- The printed sets of `V₀`. -/
def W₀ (q : List Bool) : Set ℕ := Forbid.W P₀ q

/-- The candidate `d_s(ℓ)`: downward forbidding in `J_ℓ` against the `V₀` programs of
length `≤ ℓ - 5` (the universal programs `0001q` of `V` of length `< ℓ`). -/
noncomputable def dstate (ℓ s : ℕ) : ℕ :=
  Forbid.cand (2 ^ (ℓ - 2) - 1) (2 ^ (ℓ - 1) - 1) (strs (ℓ - 5)) P₀ s

/-- The limit `d(ℓ)` of the candidates. -/
noncomputable def dlim (ℓ : ℕ) : ℕ :=
  if h : ∃ d s₀, ∀ s ≥ s₀, dstate P₀ ℓ s = d then Classical.choose h else 0

/-- Parsing the special part `0^j 1 p'`. -/
def strip : List Bool → Option (List Bool)
  | [] => none
  | false :: r => strip r
  | true :: r => some r

/-- The values printed by the special program with part `p = 0^j 1 p'`, `k = |p|`. -/
def specialOf (p' : List Bool) (k : ℕ) : Set ℕ :=
  {v | ∃ s, ∃ h : (P₀ p' s).Nonempty, v = dstate P₀ (ell ((P₀ p' s).min' h) k) s}

/-- The special branch. -/
def special (p : List Bool) : Set ℕ :=
  match strip p with
  | none => ∅
  | some p' => specialOf P₀ p' p.length

/-- **The machine `V`** of Paper I, Theorem 3.14(2), given by its printed sets. -/
noncomputable def V : List Bool → Set ℕ
  | true :: w => Mover.gateSet (iota w) (G (kappa (w.length + 2)))
  | false :: true :: w => {iota w}ᶜ
  | false :: false :: true :: p => special P₀ p
  | false :: false :: false :: true :: q => W₀ P₀ q
  | _ => ∅

/-- `S = ℕ ∖ {m}`. -/
def CoSet (S : Set ℕ) (m : ℕ) : Prop := ∀ j, j ∈ S ↔ j ≠ m

/-- `r` is a co-singleton description of `m`. -/
def CoDesc (r : List Bool) (m : ℕ) : Prop := CoSet (V P₀ G r) m

/-- Co-singleton complexity with respect to `V`. -/
noncomputable def KCo (m : ℕ) : ℕ := sInf {L | ∃ r : List Bool, r.length = L ∧ CoDesc P₀ G r m}

/-- The `Min` ball: values with a `Min` description of length `≤ n`. -/
def ball (n : ℕ) : Set ℕ := {m | ∃ r : List Bool, r.length ≤ n ∧ IsLeast (V P₀ G r) m}

/-- The optimal translation cost `τ_{Min→Co}(n)` for `V`. -/
noncomputable def tau (n : ℕ) : ℕ := sSup (KCo P₀ G '' ball P₀ G n)

/-- `Min` values of `V₀` programs of length `≤ h`. -/
def A₀ (h : ℕ) : Set ℕ := {m | ∃ q : List Bool, q.length ≤ h ∧ IsLeast (W₀ P₀ q) m}

/-- `x*ₙ`, the largest `Min` value of a `V₀` program of length `≤ n - 4`. -/
noncomputable def xstar (n : ℕ) : ℕ := sSup (A₀ P₀ (n - 4))

/-- The gate of level `ℓ` fires infinitely often. -/
def Open (ℓ : ℕ) : Prop := {s | G (kappa ℓ) s}.Infinite

variable {P₀ G}

/-- **Optimality by prefixing**: `V` simulates `V₀` behind the prefix `0001`. -/
theorem V_universal (q : List Bool) : V P₀ G (false :: false :: false :: true :: q) = W₀ P₀ q :=
  rfl

lemma V_cases (r : List Bool) :
    (∃ w, r = true :: w) ∨ (∃ w, r = false :: true :: w) ∨
      (∃ p, r = false :: false :: true :: p) ∨ (∃ q, r = false :: false :: false :: true :: q) ∨
        V P₀ G r = ∅ := by
  match r with
  | true :: w => exact Or.inl ⟨w, rfl⟩
  | false :: true :: w => exact Or.inr (Or.inl ⟨w, rfl⟩)
  | false :: false :: true :: p => exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
  | false :: false :: false :: true :: q => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩)))
  | [] => simp [V]
  | [false] => simp [V]
  | [false, false] => simp [V]
  | [false, false, false] => simp [V]
  | false :: false :: false :: false :: _ => simp [V]

/-! ### The candidates -/

lemma hQ {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : 2 ^ (ℓ - 2) - 1 + (strs (ℓ - 5)).card < 2 ^ (ℓ - 1) - 1 := by
  have h1 := card_strs_lt (ℓ - 5)
  have h2 : 2 ^ (ℓ - 5 + 1) ≤ 2 ^ (ℓ - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (ℓ - 1) = 2 * 2 ^ (ℓ - 2) := by
    rw [← pow_succ']; congr 1; omega
  have := Nat.one_le_two_pow (n := ℓ - 2)
  omega

lemma dstate_mem {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (s : ℕ) : dstate P₀ ℓ s ∈ J ℓ :=
  Forbid.cand_mem (hQ hℓ) s

lemma dlim_spec (hP : ∀ q, Monotone (P₀ q)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    dlim P₀ ℓ ∈ J ℓ ∧ (∃ s₀, ∀ s ≥ s₀, dstate P₀ ℓ s = dlim P₀ ℓ) ∧
      (∀ s, dlim P₀ ℓ ≤ dstate P₀ ℓ s) ∧
        ∀ q : List Bool, q.length ≤ ℓ - 5 → ¬ CoSet (W₀ P₀ q) (dlim P₀ ℓ) := by
  obtain ⟨d, hdJ, ⟨s₀, hs₀⟩, hle, hno⟩ := Forbid.spec (hQ hℓ) (P := P₀) hP
  have hex : ∃ d s₀, ∀ s ≥ s₀, dstate P₀ ℓ s = d := ⟨d, s₀, hs₀⟩
  have hd : dlim P₀ ℓ = d := by
    obtain ⟨s₁, hs₁⟩ := Classical.choose_spec hex
    have e1 : dstate P₀ ℓ (max s₀ s₁) = Classical.choose hex := hs₁ _ (le_max_right _ _)
    have e2 : dstate P₀ ℓ (max s₀ s₁) = d := hs₀ _ (le_max_left _ _)
    rw [dlim, dite_eq_left hex, ← e1, e2]
  rw [hd]
  exact ⟨hdJ, ⟨s₀, hs₀⟩, hle, fun q hq => hno q (mem_strs.2 hq)⟩

lemma lit_dlim (hP : ∀ q, Monotone (P₀ q)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : lit (dlim P₀ ℓ) = ℓ :=
  (mem_J_iff (by omega)).1 (dlim_spec hP hℓ).1

lemma ell_lt_of_lit_lt {x x' k : ℕ} (h : lit x < lit x') : ell x k < ell x' k := by
  unfold ell
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by omega)

/-! ### The special branch -/

lemma strip_length : ∀ {p p' : List Bool}, strip p = some p' → p'.length < p.length
  | [], _, h => by simp [strip] at h
  | false :: r, p', h => by
    simp only [strip] at h
    have := strip_length h
    simp only [List.length_cons]; omega
  | true :: r, p', h => by
    simp only [strip, Option.some.injEq] at h
    subst h; simp

lemma strip_replicate (j : ℕ) (p' : List Bool) :
    strip (List.replicate j false ++ true :: p') = some p' := by
  induction j with
  | zero => simp [strip]
  | succ j ih => simpa [List.replicate_succ, strip] using ih

lemma special_eq {p p' : List Bool} (h : strip p = some p') :
    special P₀ p = specialOf P₀ p' p.length := by
  simp [special, h]

lemma special_pos {p : List Bool} {v : ℕ} (hv : v ∈ special P₀ p) : 1 ≤ v := by
  unfold special at hv
  split at hv
  · exact absurd hv (Set.notMem_empty _)
  · obtain ⟨s, h, rfl⟩ := hv
    have h16 := sixteen_le_ell ((P₀ _ s).min' h) p.length
    exact pos_of_mem_J (by omega) (dstate_mem (by omega) s)

lemma least_of_nonempty {S : Set ℕ} (h : S.Nonempty) : IsLeast S (sInf S) :=
  ⟨Nat.sInf_mem h, fun _ hj => Nat.sInf_le hj⟩

/-- The least value printed by a special program is the diagonal value `d(ℓ(x,k))`. -/
lemma specialOf_least (hP : ∀ q, Monotone (P₀ q)) {p' : List Bool} {x k : ℕ}
    (hx : IsLeast (W₀ P₀ p') x) : IsLeast (specialOf P₀ p' k) (dlim P₀ (ell x k)) := by
  have hℓ : 3 ≤ ell x k := by have := sixteen_le_ell x k; omega
  obtain ⟨hdJ, ⟨s₀, hs₀⟩, hle, -⟩ := dlim_spec hP hℓ
  obtain ⟨s₁, hs₁⟩ := hx.1
  constructor
  · have hxs : x ∈ P₀ p' (max s₀ s₁) := hP p' (le_max_right _ _) hs₁
    have hne : (P₀ p' (max s₀ s₁)).Nonempty := ⟨x, hxs⟩
    have hmin : (P₀ p' (max s₀ s₁)).min' hne = x :=
      le_antisymm (Finset.min'_le _ _ hxs)
        (Finset.le_min' _ _ _ fun y hy => hx.2 (show y ∈ W₀ P₀ p' from ⟨_, hy⟩))
    refine ⟨max s₀ s₁, hne, ?_⟩
    rw [hmin, hs₀ _ (le_max_left _ _)]
  · rintro v ⟨s, hne, rfl⟩
    have hxs : x ≤ (P₀ p' s).min' hne :=
      hx.2 (show _ ∈ W₀ P₀ p' from ⟨s, Finset.min'_mem _ _⟩)
    rcases (lit_mono hxs).lt_or_eq with hlt | heq
    · have hlt' := ell_lt_of_lit_lt (k := k) hlt
      have h16 := sixteen_le_ell ((P₀ p' s).min' hne) k
      exact (lt_of_mem_J (by omega) hlt' hdJ (dstate_mem (by omega) s)).le
    · have : ell ((P₀ p' s).min' hne) k = ell x k := by unfold ell; rw [heq]
      rw [this]; exact hle s

/-! ### Co-singleton complexity of the diagonal values (the Claim) -/

lemma KCo_le_lit (m : ℕ) : KCo P₀ G m ≤ lit m := by
  obtain ⟨w, hw, hlen⟩ := exists_iota m
  apply Nat.sInf_le
  refine ⟨false :: true :: w, by simp; omega, fun j => ?_⟩
  show j ∈ ({iota w}ᶜ : Set ℕ) ↔ _
  rw [hw]; exact Set.mem_compl_singleton_iff

/-- No program shorter than `ℓ` describes `d(ℓ)` negatively, except the gated literal of
length `ℓ - 1` when the gate of `ℓ` is open. -/
lemma codesc_short (hP : ∀ q, Monotone (P₀ q)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {r : List Bool}
    (hco : CoDesc P₀ G r (dlim P₀ ℓ)) (hlt : r.length < ℓ) :
    r.length + 1 = ℓ ∧ Open G ℓ := by
  obtain ⟨hdJ, -, -, hno⟩ := dlim_spec hP hℓ
  have hlit : lit (dlim P₀ ℓ) = ℓ := (mem_J_iff (by omega)).1 hdJ
  have hpos : 1 ≤ dlim P₀ ℓ := pos_of_mem_J hℓ hdJ
  rcases V_cases (P₀ := P₀) (G := G) r with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩ | hV
  · have hco' : ∀ j, j ∈ Mover.gateSet (iota w) (G (kappa (w.length + 2))) ↔
        j ≠ dlim P₀ ℓ := hco
    have hiota : iota w = dlim P₀ ℓ := by
      by_contra hne; exact Mover.not_mem_self ((hco' _).2 hne)
    have hlen : w.length + 2 = ℓ := by rw [← lit_iota, hiota, hlit]
    rw [← hiota] at hco'
    refine ⟨by simp; omega, ?_⟩
    have := Mover.isCo_iff.1 hco'
    unfold Open; rwa [← hlen]
  · have hco' : ∀ j, j ∈ ({iota w}ᶜ : Set ℕ) ↔ j ≠ dlim P₀ ℓ := hco
    have hiota : iota w = dlim P₀ ℓ := by
      by_contra hne; exact (Set.mem_compl_singleton_iff.1 ((hco' _).2 hne)) rfl
    have := lit_iota w
    rw [hiota, hlit] at this
    simp at hlt; omega
  · have h0 : 0 ∈ special P₀ p := (hco 0).2 (by omega)
    exact absurd (special_pos h0) (by omega)
  · exact absurd hco (hno q (by simp at hlt; omega))
  · have := (hco (dlim P₀ ℓ + 1)).2 (by omega)
    rw [hV] at this; exact absurd this (Set.notMem_empty _)

/-- **Claim.** `K_Co(d(ℓ)) = ℓ - 1` if the gate of `ℓ` is open, and `= ℓ` otherwise. -/
theorem KCo_dlim (hP : ∀ q, Monotone (P₀ q)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    KCo P₀ G (dlim P₀ ℓ) = ℓ - if Open G ℓ then 1 else 0 := by
  have hlit := lit_dlim hP hℓ
  obtain ⟨w, hw, hlen⟩ := exists_iota (dlim P₀ ℓ)
  apply IsLeast.csInf_eq
  constructor
  · split_ifs with hop
    · refine ⟨true :: w, by simp; omega, ?_⟩
      show ∀ j, j ∈ Mover.gateSet (iota w) (G (kappa (w.length + 2))) ↔ j ≠ dlim P₀ ℓ
      rw [← hw]
      apply Mover.isCo_iff.2
      rw [hlen, hlit]; exact hop
    · refine ⟨false :: true :: w, by simp; omega, fun j => ?_⟩
      show j ∈ ({iota w}ᶜ : Set ℕ) ↔ _
      rw [hw]; exact Set.mem_compl_singleton_iff
  · rintro L ⟨r, rfl, hco⟩
    by_contra hlt
    push Not at hlt
    have hlt' : r.length < ℓ := by split_ifs at hlt <;> omega
    obtain ⟨h1, h2⟩ := codesc_short hP hℓ hco hlt'
    rw [ite_eq_left h2] at hlt
    omega

/-! ### The `Min` ball and the value of `τ` -/

lemma A₀_finite (h : ℕ) : (A₀ P₀ h).Finite := by
  apply ((strs h).finite_toSet.image fun q => sInf (W₀ P₀ q)).subset
  rintro m ⟨q, hq, hm⟩
  exact ⟨q, mem_strs.2 hq, hm.csInf_eq⟩

lemma xstar_mem {n : ℕ} (hn : ∃ q : List Bool, q.length + 4 ≤ n ∧ (W₀ P₀ q).Nonempty) :
    xstar P₀ n ∈ A₀ P₀ (n - 4) := by
  obtain ⟨q, hq, hne⟩ := hn
  exact Set.Nonempty.csSup_mem ⟨_, q, by omega, least_of_nonempty hne⟩ (A₀_finite _)

lemma le_xstar {n m : ℕ} (hm : m ∈ A₀ P₀ (n - 4)) : m ≤ xstar P₀ n :=
  le_csSup (A₀_finite _).bddAbove hm

/-- The top element `d(ℓ*ₙ)` lies in the `Min` ball of radius `n`. -/
lemma top_mem (hP : ∀ q, Monotone (P₀ q)) {n : ℕ}
    (hn : ∃ q : List Bool, q.length + 4 ≤ n ∧ (W₀ P₀ q).Nonempty) :
    dlim P₀ (ell (xstar P₀ n) (n - 3)) ∈ ball P₀ G n := by
  have hn4 : 4 ≤ n := by obtain ⟨q, hq, -⟩ := hn; omega
  obtain ⟨p', hp', hx⟩ := xstar_mem hn
  refine ⟨false :: false :: true :: (List.replicate (n - 4 - p'.length) false ++ true :: p'),
    by simp; omega, ?_⟩
  have hlen : (List.replicate (n - 4 - p'.length) false ++ true :: p').length = n - 3 := by
    simp; omega
  show IsLeast (special P₀ (List.replicate (n - 4 - p'.length) false ++ true :: p')) _
  rw [special_eq (strip_replicate _ _), hlen]
  exact specialOf_least hP hx

/-- Every other element of the ball has co-singleton complexity at most `ℓ*ₙ - 2`. -/
lemma ball_bound (hP : ∀ q, Monotone (P₀ q)) {n m : ℕ} (hm : m ∈ ball P₀ G n) :
    KCo P₀ G m + 2 ≤ ell (xstar P₀ n) (n - 3) ∨ m = dlim P₀ (ell (xstar P₀ n) (n - 3)) := by
  obtain ⟨r, hr, hleast⟩ := hm
  have hbig := lit_add_two_le_ell (xstar P₀ n) (n - 3)
  have h16 := sixteen_le_ell (xstar P₀ n) (n - 3)
  have small : ∀ m, m ≤ 2 → KCo P₀ G m + 2 ≤ ell (xstar P₀ n) (n - 3) := fun m hm => by
    have h1 := KCo_le_lit (P₀ := P₀) (G := G) m
    have h2 := lit_mono hm
    rw [lit_two] at h2
    omega
  rcases V_cases (P₀ := P₀) (G := G) r with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨p, rfl⟩ | ⟨q, rfl⟩ | hV
  · left; apply small
    obtain ⟨y', hy'⟩ := Mover.exists_hole (v := iota w) (G := G (kappa (w.length + 2)))
    have : ∃ j ≤ 2, j ∈ V P₀ G (true :: w) := by
      by_cases h0 : (0 : ℕ) ≠ iota w ∧ (0 : ℕ) ≠ y'
      · exact ⟨0, by omega, hy' 0 h0.1 h0.2⟩
      by_cases h1 : (1 : ℕ) ≠ iota w ∧ (1 : ℕ) ≠ y'
      · exact ⟨1, by omega, hy' 1 h1.1 h1.2⟩
      · exact ⟨2, le_rfl, hy' 2 (by omega) (by omega)⟩
    obtain ⟨j, hj, hjV⟩ := this
    exact (hleast.2 hjV).trans hj
  · left; apply small
    have : ∃ j ≤ 2, j ∈ V P₀ G (false :: true :: w) := by
      by_cases h0 : (0 : ℕ) = iota w
      · exact ⟨1, by omega, show (1 : ℕ) ∈ ({iota w}ᶜ : Set ℕ) by
          rw [Set.mem_compl_singleton_iff]; omega⟩
      · exact ⟨0, by omega, show (0 : ℕ) ∈ ({iota w}ᶜ : Set ℕ) by
          rw [Set.mem_compl_singleton_iff]; omega⟩
    obtain ⟨j, hj, hjV⟩ := this
    exact (hleast.2 hjV).trans hj
  · have hleast' : IsLeast (special P₀ p) m := hleast
    cases hs : strip p with
    | none =>
      have : special P₀ p = ∅ := by simp [special, hs]
      rw [this] at hleast'; exact absurd hleast'.1 (Set.notMem_empty _)
    | some p' =>
      rw [special_eq hs] at hleast'
      obtain ⟨s, ⟨y0, hy0⟩, -⟩ := hleast'.1
      have hW : (W₀ P₀ p').Nonempty := ⟨y0, s, hy0⟩
      have hx' := least_of_nonempty hW
      have hm' : m = dlim P₀ (ell (sInf (W₀ P₀ p')) p.length) :=
        hleast'.unique (specialOf_least hP hx')
      have hplen := strip_length hs
      have hrlen : p.length + 3 ≤ n := by simp at hr; omega
      have hxle : sInf (W₀ P₀ p') ≤ xstar P₀ n := le_xstar ⟨p', by omega, hx'⟩
      by_cases htop : lit (sInf (W₀ P₀ p')) = lit (xstar P₀ n) ∧ p.length = n - 3
      · right; rw [hm']; congr 1; unfold ell; rw [htop.1, htop.2]
      · left
        have hgap := ell_gap (lit_mono hxle) (by omega : p.length ≤ n - 3) htop
        have hl3 : 3 ≤ ell (sInf (W₀ P₀ p')) p.length := by
          have := sixteen_le_ell (sInf (W₀ P₀ p')) p.length; omega
        subst hm'
        have := KCo_le_lit (P₀ := P₀) (G := G) (dlim P₀ (ell (sInf (W₀ P₀ p')) p.length))
        rw [lit_dlim hP hl3] at this
        omega
  · left
    have hleast' : IsLeast (W₀ P₀ q) m := hleast
    have hA : m ∈ A₀ P₀ (n - 4) := ⟨q, by simp at hr; omega, hleast'⟩
    have h1 := KCo_le_lit (P₀ := P₀) (G := G) m
    have h2 := lit_mono (le_xstar hA)
    omega
  · rw [hV] at hleast; exact absurd hleast.1 (Set.notMem_empty _)

/-- **The value of `τ`** (Paper I, Theorem 3.14(2)): once `V₀` has a `Min` description of
length `≤ n - 4`,
`τ(n) = ℓ*ₙ - 1` if the gate with index `n - 3` fires infinitely often, and `τ(n) = ℓ*ₙ`
otherwise, where `ℓ*ₙ = ell (xstar n) (n - 3)`. -/
theorem tau_eq (hP : ∀ q, Monotone (P₀ q)) {n : ℕ}
    (hn : ∃ q : List Bool, q.length + 4 ≤ n ∧ (W₀ P₀ q).Nonempty) :
    tau P₀ G n = ell (xstar P₀ n) (n - 3) - if {s | G (n - 3) s}.Infinite then 1 else 0 := by
  have hL3 : 3 ≤ ell (xstar P₀ n) (n - 3) := by
    have := sixteen_le_ell (xstar P₀ n) (n - 3); omega
  have hOpen : Open G (ell (xstar P₀ n) (n - 3)) ↔ {s | G (n - 3) s}.Infinite := by
    unfold Open; rw [kappa_ell]
  have hval : KCo P₀ G (dlim P₀ (ell (xstar P₀ n) (n - 3))) =
      ell (xstar P₀ n) (n - 3) - if {s | G (n - 3) s}.Infinite then 1 else 0 := by
    rw [KCo_dlim hP hL3]
    by_cases h : {s | G (n - 3) s}.Infinite
    · rw [ite_eq_left (hOpen.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hOpen.1 h), ite_eq_right h]
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, top_mem hP hn, hval⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  rcases ball_bound hP hm with h | rfl
  · split_ifs <;> omega
  · rw [hval]

/-- The gate index is read off from `τ(n)` and `ℓ*ₙ`. -/
theorem open_iff_tau (hP : ∀ q, Monotone (P₀ q)) {n : ℕ}
    (hn : ∃ q : List Bool, q.length + 4 ≤ n ∧ (W₀ P₀ q).Nonempty) :
    {s | G (n - 3) s}.Infinite ↔ tau P₀ G n + 1 = ell (xstar P₀ n) (n - 3) := by
  rw [tau_eq hP hn]
  have := sixteen_le_ell (xstar P₀ n) (n - 3)
  split_ifs with h <;> simp only [h, true_iff, false_iff] <;> omega

end Machine

end MetaGrowth.MinToCo
