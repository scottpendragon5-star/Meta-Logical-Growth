
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Find
import Mathlib.Order.Basic

/-!
# Virtual histories and witness absorption (Paper I, Lemma 3.8, combinatorial core)

Paper I, Lemma 3.8 defines formulas that single out the computation of an oracle machine
together with the least witnesses of its positive oracle answers. Its correctness rests on
three combinatorial facts, which we verify here for an abstract deterministic oracle
machine (the arithmetization, i.e. Δ₀-definability of the checks, is not formalized):

* `vhist_unique` : two *correct* virtual histories from the same configuration are equal
  (determinism plus correctness of the recorded answers). Hence canonicity only needs to
  remove the multiplicity of *codes* of one sequence.
* `vhist_selection_fails` : minimality may not be imposed among *different* virtual
  histories with the same output. For a machine that asks one query and then outputs `0`
  whatever the answer, every fixed choice among the virtual histories is incorrect for
  some oracle (the error found in the v0.5 review).
* `wit_unique`, `wit_exists` : the sequence of least witnesses for the positive answers is
  unique, and it exists for every correct history when the oracle is `q ↦ ∃ w, W q w`.

Non-query steps carry the dummy bit `false` and the dummy witness `0`
(review of v0.6, §2.1).
-/

namespace MetaGrowth

/-- An abstract deterministic oracle machine: `step c b` is the next configuration given
the answer bit `b` (ignored at non-query steps), `query c = some q` if `c` asks `q`. -/
structure OracleMachine (C : Type*) where
  step : C → Bool → C
  query : C → Option ℕ
  halted : C → Bool

variable {C : Type*} (M : OracleMachine C)

/-- A *virtual* history starting at `c`: consecutive configurations with recorded bits,
the dummy bit `false` at non-query steps, ending at the first halting configuration.
Bits at query steps are arbitrary (`Hist₀` in the paper). -/
def VHist : C → List (C × Bool) → Prop
  | _, [] => False
  | c, (c', b) :: rest =>
      c' = c ∧ (M.query c = none → b = false) ∧
      (if M.halted c then rest = [] else VHist (M.step c b) rest)

/-- All recorded answers are correct for the oracle `O`. -/
def Correct (O : ℕ → Prop) (l : List (C × Bool)) : Prop :=
  ∀ cb ∈ l, ∀ q, M.query cb.1 = some q → (cb.2 = true ↔ O q)

lemma correct_tail {O : ℕ → Prop} {x : C × Bool} {l : List (C × Bool)}
    (h : Correct M O (x :: l)) : Correct M O l :=
  fun cb hcb => h cb (List.mem_cons_of_mem _ hcb)

/-- **Uniqueness of the correct history.** -/
theorem vhist_unique (O : ℕ → Prop) :
    ∀ (l₁ l₂ : List (C × Bool)) (c : C), VHist M c l₁ → VHist M c l₂ →
      Correct M O l₁ → Correct M O l₂ → l₁ = l₂
  | [], _, _, h₁, _, _, _ => absurd h₁ (by simp [VHist])
  | _ :: _, [], _, _, h₂, _, _ => absurd h₂ (by simp [VHist])
  | (c₁, b₁) :: r₁, (c₂, b₂) :: r₂, c, h₁, h₂, k₁, k₂ => by
    obtain ⟨e₁, n₁, t₁⟩ := h₁
    obtain ⟨e₂, n₂, t₂⟩ := h₂
    subst e₁ e₂
    have hb : b₁ = b₂ := by
      cases hq : M.query c₂ with
      | none => rw [n₁ hq, n₂ hq]
      | some q =>
        have e₁ := k₁ (c₂, b₁) List.mem_cons_self q hq
        have e₂ := k₂ (c₂, b₂) List.mem_cons_self q hq
        simp only at e₁ e₂
        cases b₁ <;> cases b₂ <;> simp_all
    subst hb
    by_cases hh : M.halted c₂ = true
    · simp only [hh, ↓reduceIte] at t₁ t₂
      rw [t₁, t₂]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at t₁ t₂
      rw [vhist_unique O r₁ r₂ _ t₁ t₂ (correct_tail M k₁) (correct_tail M k₂)]

/-! ### Why minimality must not range over different virtual histories -/

/-- One query (`0`) in configuration `0`; answer `true` leads to `1`, `false` to `2`;
both halt (and output `0`, whatever the answer). -/
def oneQuery : OracleMachine ℕ where
  step c b := if c = 0 then (if b then 1 else 2) else c
  query c := if c = 0 then some 0 else none
  halted c := c ≠ 0

lemma vhist_oneQuery_true : VHist oneQuery 0 [(0, true), (1, false)] := by
  simp [VHist, oneQuery]

lemma vhist_oneQuery_false : VHist oneQuery 0 [(0, false), (2, false)] := by
  simp [VHist, oneQuery]

/-- Any choice among the two virtual histories of `oneQuery` (both with output `0`) that
does not look at the oracle is incorrect for some oracle. So "least code among virtual
histories with output `v`" can exclude the true history. -/
theorem vhist_selection_fails :
    ∀ h ∈ [[((0 : ℕ), true), (1, false)], [(0, false), (2, false)]],
      ∃ O : ℕ → Prop, VHist oneQuery 0 h ∧ ¬ Correct oneQuery O h := by
  intro h hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · refine ⟨fun _ => False, vhist_oneQuery_true, fun hc => ?_⟩
    have := hc (0, true) List.mem_cons_self 0 (by simp [oneQuery])
    simp at this
  · refine ⟨fun _ => True, vhist_oneQuery_false, fun hc => ?_⟩
    have := hc (0, false) List.mem_cons_self 0 (by simp [oneQuery])
    simp at this

/-! ### Least witnesses -/

variable (W : ℕ → ℕ → Prop)

/-- Witness condition for one step: least witness at a yes-answer, `0` otherwise. -/
def WitStep (cb : C × Bool) (w : ℕ) : Prop :=
  match M.query cb.1 with
  | some q => if cb.2 then (W q w ∧ ∀ w' < w, ¬ W q w') else w = 0
  | none => w = 0

/-- The witness sequence `ws` fits the history `l`. -/
def WitOK (l : List (C × Bool)) (ws : List ℕ) : Prop := List.Forall₂ (WitStep M W) l ws

lemma witStep_unique {cb : C × Bool} {w₁ w₂ : ℕ} (h₁ : WitStep M W cb w₁)
    (h₂ : WitStep M W cb w₂) : w₁ = w₂ := by
  unfold WitStep at h₁ h₂
  cases hq : M.query cb.1 with
  | none => rw [hq] at h₁ h₂; rw [h₁, h₂]
  | some q =>
    rw [hq] at h₁ h₂
    cases hb : cb.2
    · rw [hb] at h₁ h₂; simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂; rw [h₁, h₂]
    · rw [hb] at h₁ h₂
      simp only [↓reduceIte] at h₁ h₂
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact h₂.2 _ hlt h₁.1
      · exact h₁.2 _ hlt h₂.1

/-- **Uniqueness of the witness sequence.** -/
theorem wit_unique {l : List (C × Bool)} {ws₁ ws₂ : List ℕ} (h₁ : WitOK M W l ws₁)
    (h₂ : WitOK M W l ws₂) : ws₁ = ws₂ := by
  induction h₁ generalizing ws₂ with
  | nil => cases h₂; rfl
  | cons hs _ ih =>
    cases h₂ with
    | cons hs' ht' => rw [witStep_unique M W hs hs', ih ht']

/-- **Existence of the witness sequence** for a correct history, when a yes-answer to `q`
means `∃ w, W q w`. -/
theorem wit_exists (l : List (C × Bool)) (hc : Correct M (fun q => ∃ w, W q w) l) :
    ∃ ws, WitOK M W l ws := by
  classical
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons cb rest ih =>
    obtain ⟨ws, hws⟩ := ih (correct_tail M hc)
    have hstep : ∃ w, WitStep M W cb w := by
      unfold WitStep
      cases hq : M.query cb.1 with
      | none => exact ⟨0, rfl⟩
      | some q =>
        cases hb : cb.2
        · exact ⟨0, by simp⟩
        · have hex : ∃ w, W q w := (hc cb List.mem_cons_self q hq).1 hb
          exact ⟨Nat.find hex, by
            simp only [↓reduceIte]
            exact ⟨Nat.find_spec hex, fun w' hw' => Nat.find_min hex hw'⟩⟩
    obtain ⟨w, hw⟩ := hstep
    exact ⟨w :: ws, List.Forall₂.cons hw hws⟩

end MetaGrowth
