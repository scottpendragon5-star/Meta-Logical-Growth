import MetaGrowth.Hardy

/-!
# Controlled ω-arithmetic (Paper III, Appendix B, Lemmas B.2, B.3, B.5, B.6, B.7)

Sentences are represented in higher-order abstract syntax: a quantified sentence `∀x A`
is given by the family `i ↦ A(ī)`.  Sentences treated as atoms (the `Δ₀` sentences of the
paper) carry only their truth value, so value-equivalent sentences are literally equal.
The relation `Der r n α Γ` is `n ⊢^α_r Γ` of the paper.
-/

namespace MetaGrowth.Hardy

open CE

/-! ### Additional ordinal facts -/

theorem succ_fin (k : ℕ) : succ (fin k) = fin (k + 1) := by
  simp [succ, fin, List.replicate_succ]

theorem lt_fin {n a b : ℕ} (h : a < b) : Lt n (fin a) (fin b) := by
  unfold Lt; rw [succ_fin]; exact reach_fin h

theorem add_succ' (α β : CE) : add α (succ β) = succ (add α β) := by
  rcases α with ⟨a⟩; rcases β with ⟨b⟩; simp [add, succ]

theorem succ_eq_add_one (α : CE) : succ α = add α one := by
  rcases α with ⟨a⟩; simp [add, succ, one, zero]

theorem Lt.add_left {n : ℕ} {β' β : CE} (α : CE) (h : Lt n β' β) :
    Lt n (add α β') (add α β) := by
  unfold Lt at *; rw [← add_succ']; exact reach_add α h

theorem lt_add_self {n : ℕ} (α : CE) {β : CE} (hβ : β ≠ zero) : Lt n α (add α β) := by
  unfold Lt; rw [succ_eq_add_one]; exact reach_add α (one_reach n β hβ)

theorem Lt.ne_zero {n : ℕ} {β' β : CE} (h : Lt n β' β) : β ≠ zero := by
  rintro rfl
  have := Reach.of_zero h
  rcases β' with ⟨b⟩; simp [succ, zero] at this

theorem Lt.trans_reach {n : ℕ} {β α α' : CE} (h : Lt n β α) (h' : Reach n α α') :
    Lt n β α' := Reach.trans h h'

theorem reach_succ_self (n : ℕ) (β : CE) : Reach n β (succ β) := by
  rcases β with ⟨b⟩; exact Reach.step n (mk (zero :: b))

theorem lt_succ_self (n : ℕ) (β : CE) : Lt n β (succ β) := Reach.refl n _

theorem reach_total {n : ℕ} {γ δ α : CE} (h1 : Reach n γ α) (h2 : Reach n δ α) :
    Reach n γ δ ∨ Reach n δ γ := by
  obtain ⟨i, rfl⟩ := h1
  obtain ⟨j, rfl⟩ := h2
  rcases le_total i j with h | h
  · right; exact ⟨j - i, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · left; exact ⟨i - j, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩

theorem reach_of_succ {n : ℕ} {β₀ β₁ : CE} (h : Reach n (succ β₀) (succ β₁)) :
    Reach n β₀ β₁ := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    rcases β₀ with ⟨b₀⟩; rcases β₁ with ⟨b₁⟩
    simp only [Function.iterate_zero, id, succ, CE.mk.injEq, List.cons.injEq, true_and] at hk
    rw [hk]; exact Reach.refl _ _
  | succ k =>
    rw [Function.iterate_succ_apply] at hk
    have e : P n (succ β₁) = β₁ := by rcases β₁ with ⟨b⟩; rfl
    rw [e] at hk
    exact (reach_succ_self n β₀).trans ⟨k, hk⟩

theorem lt_join {n : ℕ} {β₀ β₁ α : CE} (h0 : Lt n β₀ α) (h1 : Lt n β₁ α) :
    ∃ γ, Reach n β₀ γ ∧ Reach n β₁ γ ∧ Lt n γ α := by
  rcases reach_total h0 h1 with h | h
  · exact ⟨β₁, reach_of_succ h, Reach.refl _ _, h1⟩
  · exact ⟨β₀, Reach.refl _ _, reach_of_succ h, h0⟩

theorem opow_ne_zero (α : CE) : opow α ≠ zero := by simp [opow, zero]

theorem add_opow_self (γ : CE) : add (opow γ) (opow γ) = mk [γ, γ] := by
  simp [add, opow]

/-! ### Sentences -/

inductive Fml : Type
  | atom : Prop → Fml
  | and : Fml → Fml → Fml
  | or : Fml → Fml → Fml
  | all : (ℕ → Fml) → Fml
  | ex : (ℕ → Fml) → Fml

namespace Fml

def dual : Fml → Fml
  | atom p => atom (¬ p)
  | and A B => or A.dual B.dual
  | or A B => and A.dual B.dual
  | all f => ex (fun i => (f i).dual)
  | ex f => all (fun i => (f i).dual)

theorem dual_dual : ∀ A : Fml, A.dual.dual = A
  | atom p => by simp [dual]
  | and A B => by simp [dual, dual_dual A, dual_dual B]
  | or A B => by simp [dual, dual_dual A, dual_dual B]
  | all f => by simp only [dual]; congr 1; funext i; exact dual_dual (f i)
  | ex f => by simp only [dual]; congr 1; funext i; exact dual_dual (f i)

/-- truth of a sentence. -/
def Tr : Fml → Prop
  | atom p => p
  | and A B => A.Tr ∧ B.Tr
  | or A B => A.Tr ∨ B.Tr
  | all f => ∀ i, (f i).Tr
  | ex f => ∃ i, (f i).Tr

/-- quantifier-free (propositional combinations of atoms). -/
inductive QF : Fml → Prop
  | atom (p : Prop) : QF (atom p)
  | and {A B : Fml} : QF A → QF B → QF (and A B)
  | or {A B : Fml} : QF A → QF B → QF (or A B)

end Fml

open Fml

/-- `RkLe A r`: the rank of `A` is at most `r`; atoms have rank `0`. -/
inductive RkLe : Fml → ℕ → Prop
  | atom (p : Prop) (r : ℕ) : RkLe (Fml.atom p) r
  | and {A B : Fml} {r : ℕ} : RkLe A r → RkLe B r → RkLe (Fml.and A B) (r + 1)
  | or {A B : Fml} {r : ℕ} : RkLe A r → RkLe B r → RkLe (Fml.or A B) (r + 1)
  | all {f : ℕ → Fml} {r : ℕ} : (∀ i, RkLe (f i) r) → RkLe (Fml.all f) (r + 1)
  | ex {f : ℕ → Fml} {r : ℕ} : (∀ i, RkLe (f i) r) → RkLe (Fml.ex f) (r + 1)

theorem RkLe.mono {A : Fml} {r : ℕ} (h : RkLe A r) : ∀ {s : ℕ}, r ≤ s → RkLe A s := by
  induction h with
  | atom p r => intro s _; exact .atom p s
  | and _ _ ih1 ih2 =>
    intro s hs; obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact .and (ih1 (by omega)) (ih2 (by omega))
  | or _ _ ih1 ih2 =>
    intro s hs; obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact .or (ih1 (by omega)) (ih2 (by omega))
  | all _ ih =>
    intro s hs; obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact .all (fun i => ih i (by omega))
  | ex _ ih =>
    intro s hs; obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact .ex (fun i => ih i (by omega))

theorem RkLe.dual {A : Fml} {r : ℕ} (h : RkLe A r) : RkLe A.dual r := by
  induction h with
  | atom p r => exact .atom _ r
  | and _ _ ih1 ih2 => exact .or ih1 ih2
  | or _ _ ih1 ih2 => exact .and ih1 ih2
  | all _ ih => exact .ex ih
  | ex _ ih => exact .all ih

theorem RkLe.zero_atom {A : Fml} (h : RkLe A 0) : ∃ p, A = Fml.atom p := by
  cases h; exact ⟨_, rfl⟩

/-! ### Derivations -/

/-- `Der r n α Γ` is `n ⊢^α_r Γ`. -/
inductive Der (r : ℕ) : ℕ → CE → Set Fml → Prop
  | ax {n : ℕ} {α : CE} {Γ : Set Fml} (p : Prop) : Fml.atom p ∈ Γ → p → Der r n α Γ
  | and {n : ℕ} {α : CE} {Γ : Set Fml} {A B : Fml} {β₀ β₁ : CE} :
      Fml.and A B ∈ Γ → Lt n β₀ α → Lt n β₁ α →
      Der r n β₀ (insert A Γ) → Der r n β₁ (insert B Γ) → Der r n α Γ
  | orl {n : ℕ} {α : CE} {Γ : Set Fml} {A B : Fml} {β : CE} :
      Fml.or A B ∈ Γ → Lt n β α → Der r n β (insert A Γ) → Der r n α Γ
  | orr {n : ℕ} {α : CE} {Γ : Set Fml} {A B : Fml} {β : CE} :
      Fml.or A B ∈ Γ → Lt n β α → Der r n β (insert B Γ) → Der r n α Γ
  | all {n : ℕ} {α : CE} {Γ : Set Fml} {f : ℕ → Fml} (β : ℕ → CE) :
      Fml.all f ∈ Γ → (∀ i, Lt (max n i) (β i) α) →
      (∀ i, Der r (max n i) (β i) (insert (f i) Γ)) → Der r n α Γ
  | ex {n : ℕ} {α : CE} {Γ : Set Fml} {f : ℕ → Fml} {β : CE} (m : ℕ) :
      Fml.ex f ∈ Γ → m ≤ n → Lt n β α → Der r n β (insert (f m) Γ) → Der r n α Γ
  | cut {n : ℕ} {α : CE} {Γ : Set Fml} {β₀ β₁ : CE} (C : Fml) (r' : ℕ) :
      RkLe C r' → r' < r → Lt n β₀ α → Lt n β₁ α →
      Der r n β₀ (insert C Γ) → Der r n β₁ (insert C.dual Γ) → Der r n α Γ
  | grow {n : ℕ} {α : CE} {Γ : Set Fml} {β : CE} :
      Lt n β α → Der r (n + 1) β Γ → Der r n α Γ

/-! ### Lemma B.2 -/

/-- Lemma B.2(a): weakening of sequent, cut rank, control and height. -/
theorem Der.weak {r n : ℕ} {α : CE} {Γ : Set Fml} (h : Der r n α Γ) :
    ∀ {r' n' : ℕ} {α' : CE} {Γ' : Set Fml},
      Γ ⊆ Γ' → r ≤ r' → n ≤ n' → Reach n' α α' → Der r' n' α' Γ' := by
  induction h with
  | ax p hp hpt => intro r' n' α' Γ' hΓ _ _ _; exact .ax p (hΓ hp) hpt
  | and hAB h0 h1 _ _ ih0 ih1 =>
    intro r' n' α' Γ' hΓ hr hn hα
    exact .and (hΓ hAB) ((Lt.mono hn h0).trans_reach hα) ((Lt.mono hn h1).trans_reach hα)
      (ih0 (Set.insert_subset_insert hΓ) hr hn (Reach.refl _ _))
      (ih1 (Set.insert_subset_insert hΓ) hr hn (Reach.refl _ _))
  | orl hAB h0 _ ih0 =>
    intro r' n' α' Γ' hΓ hr hn hα
    exact .orl (hΓ hAB) ((Lt.mono hn h0).trans_reach hα)
      (ih0 (Set.insert_subset_insert hΓ) hr hn (Reach.refl _ _))
  | orr hAB h0 _ ih0 =>
    intro r' n' α' Γ' hΓ hr hn hα
    exact .orr (hΓ hAB) ((Lt.mono hn h0).trans_reach hα)
      (ih0 (Set.insert_subset_insert hΓ) hr hn (Reach.refl _ _))
  | all β hf hβ _ ih =>
    intro r' n' α' Γ' hΓ hr hn hα
    exact .all β (hΓ hf)
      (fun i => (Lt.mono (max_le_max hn le_rfl) (hβ i)).trans_reach
        (Reach.mono (le_max_left _ _) hα))
      (fun i => ih i (Set.insert_subset_insert hΓ) hr (max_le_max hn le_rfl) (Reach.refl _ _))
  | ex m hf hm hβ _ ih =>
    intro r' n' α' Γ' hΓ hr hn hα
    exact .ex m (hΓ hf) (hm.trans hn) ((Lt.mono hn hβ).trans_reach hα)
      (ih (Set.insert_subset_insert hΓ) hr hn (Reach.refl _ _))
  | cut C r'' hC hr'' h0 h1 _ _ ih0 ih1 =>
    intro r' n' α' Γ' hΓ hr hn hα
    exact .cut C r'' hC (lt_of_lt_of_le hr'' hr) ((Lt.mono hn h0).trans_reach hα)
      ((Lt.mono hn h1).trans_reach hα)
      (ih0 (Set.insert_subset_insert hΓ) hr hn (Reach.refl _ _))
      (ih1 (Set.insert_subset_insert hΓ) hr hn (Reach.refl _ _))
  | grow hβ _ ih =>
    intro r' n' α' Γ' hΓ hr hn hα
    exact .grow ((Lt.mono hn hβ).trans_reach hα) (ih hΓ hr (by omega) (Reach.refl _ _))

theorem Der.mono_set {r n : ℕ} {α : CE} {Γ Γ' : Set Fml} (h : Der r n α Γ) (hΓ : Γ ⊆ Γ') :
    Der r n α Γ' := h.weak hΓ le_rfl le_rfl (Reach.refl _ _)

theorem Der.mono_height {r n : ℕ} {α α' : CE} {Γ : Set Fml} (h : Der r n α Γ)
    (hα : Reach n α α') : Der r n α' Γ := h.weak subset_rfl le_rfl le_rfl hα

theorem Der.mono_ctrl {r n n' : ℕ} {α : CE} {Γ : Set Fml} (h : Der r n α Γ) (hn : n ≤ n') :
    Der r n' α Γ := h.weak subset_rfl le_rfl hn (Reach.refl _ _)

private theorem sub_swap {A B X : Fml} {Γ : Set Fml} :
    insert B (insert A Γ \ {X}) ⊆ insert A (insert B (Γ \ {X})) := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
  tauto

private theorem sub_swap2 {A B C X : Fml} {Γ : Set Fml} :
    insert B (insert C (insert A Γ \ {X})) ⊆ insert A (insert B (insert C (Γ \ {X}))) := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
  tauto

private theorem mem_diff_ne {A X : Fml} {Γ : Set Fml} (h : A ∈ Γ) (hne : A ≠ X) (B : Fml) :
    A ∈ insert B (Γ \ {X}) :=
  Set.mem_insert_of_mem _ ⟨h, hne⟩

private theorem mem_diff_ne2 {A X : Fml} {Γ : Set Fml} (h : A ∈ Γ) (hne : A ≠ X) (B C : Fml) :
    A ∈ insert B (insert C (Γ \ {X})) :=
  Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨h, hne⟩)

/-- Lemma B.2(b): a false atom can be deleted. -/
theorem Der.del_false {p : Prop} (hp : ¬ p) {r n : ℕ} {α : CE} {Δ : Set Fml}
    (h : Der r n α Δ) : Der r n α (Δ \ {Fml.atom p}) := by
  induction h with
  | ax q hq hqt =>
    refine .ax q ⟨hq, ?_⟩ hqt
    intro he; simp only [Set.mem_singleton_iff, Fml.atom.injEq] at he; exact hp (he ▸ hqt)
  | and hAB h0 h1 _ _ ih0 ih1 =>
    exact .and ⟨hAB, by simp⟩ h0 h1 (ih0.mono_set (by intro x; simp; tauto))
      (ih1.mono_set (by intro x; simp; tauto))
  | orl hAB h0 _ ih0 => exact .orl ⟨hAB, by simp⟩ h0 (ih0.mono_set (by intro x; simp; tauto))
  | orr hAB h0 _ ih0 => exact .orr ⟨hAB, by simp⟩ h0 (ih0.mono_set (by intro x; simp; tauto))
  | all β hf hβ _ ih =>
    exact .all β ⟨hf, by simp⟩ hβ (fun i => (ih i).mono_set (by intro x; simp; tauto))
  | ex m hf hm hβ _ ih =>
    exact .ex m ⟨hf, by simp⟩ hm hβ (ih.mono_set (by intro x; simp; tauto))
  | cut C r' hC hr' h0 h1 _ _ ih0 ih1 =>
    exact .cut C r' hC hr' h0 h1 (ih0.mono_set (by intro x; simp; tauto))
      (ih1.mono_set (by intro x; simp; tauto))
  | grow hβ _ ih => exact .grow hβ ih

/-- Lemma B.2(c), inversion for `∀`. -/
theorem Der.inv_all {f : ℕ → Fml} (i : ℕ) {r n : ℕ} {α : CE} {Δ : Set Fml}
    (h : Der r n α Δ) : Der r (max n i) α (insert (f i) (Δ \ {Fml.all f})) := by
  induction h with
  | ax p hp hpt => exact .ax p (mem_diff_ne hp (by simp) _) hpt
  | and hAB h0 h1 _ _ ih0 ih1 =>
    exact .and (mem_diff_ne hAB (by simp) _) (Lt.mono (le_max_left _ _) h0)
      (Lt.mono (le_max_left _ _) h1) (ih0.mono_set sub_swap) (ih1.mono_set sub_swap)
  | orl hAB h0 _ ih0 =>
    exact .orl (mem_diff_ne hAB (by simp) _) (Lt.mono (le_max_left _ _) h0)
      (ih0.mono_set sub_swap)
  | orr hAB h0 _ ih0 =>
    exact .orr (mem_diff_ne hAB (by simp) _) (Lt.mono (le_max_left _ _) h0)
      (ih0.mono_set sub_swap)
  | @all n α Γ g β hg hβ _ ih =>
    by_cases hgf : Fml.all g = Fml.all f
    · have hfg : g = f := by simpa using hgf
      subst hfg
      have := ih i
      rw [max_assoc, max_self] at this
      refine (this.mono_set ?_).mono_height (hβ i).reach
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · refine .all β (mem_diff_ne hg hgf _)
        (fun j => Lt.mono (by omega) (hβ j)) (fun j => ((ih j).mono_set sub_swap).mono_ctrl ?_)
      omega
  | ex m hf hm hβ _ ih =>
    exact .ex m (mem_diff_ne hf (by simp) _) (hm.trans (le_max_left _ _))
      (Lt.mono (le_max_left _ _) hβ) (ih.mono_set sub_swap)
  | cut C r' hC hr' h0 h1 _ _ ih0 ih1 =>
    exact .cut C r' hC hr' (Lt.mono (le_max_left _ _) h0) (Lt.mono (le_max_left _ _) h1)
      (ih0.mono_set sub_swap) (ih1.mono_set sub_swap)
  | @grow n α Γ β hβ _ ih =>
    by_cases hi : i ≤ n
    · have e : max (n + 1) i = max n i + 1 := by omega
      rw [e] at ih
      exact .grow (Lt.mono (le_max_left _ _) hβ) ih
    · have e : max (n + 1) i = max n i := by omega
      rw [e] at ih
      exact ih.mono_height (Reach.mono (le_max_left _ _) hβ.reach)

/-- Lemma B.2(c), inversion for `∧`. -/
theorem Der.inv_and {A₀ A₁ : Fml} (b : Bool) {r n : ℕ} {α : CE} {Δ : Set Fml}
    (h : Der r n α Δ) :
    Der r n α (insert (if b then A₁ else A₀) (Δ \ {Fml.and A₀ A₁})) := by
  induction h with
  | ax p hp hpt => exact .ax p (mem_diff_ne hp (by simp) _) hpt
  | @and n α Γ A B β₀ β₁ hAB h0 h1 _ _ ih0 ih1 =>
    by_cases hX : Fml.and A B = Fml.and A₀ A₁
    · simp only [Fml.and.injEq] at hX
      obtain ⟨rfl, rfl⟩ := hX
      cases b
      · refine (ih0.mono_set ?_).mono_height h0.reach
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Bool.false_eq_true, ite_false] at hx ⊢; tauto
      · refine (ih1.mono_set ?_).mono_height h1.reach
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          ite_true] at hx ⊢; tauto
    · exact .and (mem_diff_ne hAB hX _) h0 h1 (ih0.mono_set sub_swap) (ih1.mono_set sub_swap)
  | orl hAB h0 _ ih0 => exact .orl (mem_diff_ne hAB (by simp) _) h0 (ih0.mono_set sub_swap)
  | orr hAB h0 _ ih0 => exact .orr (mem_diff_ne hAB (by simp) _) h0 (ih0.mono_set sub_swap)
  | all β hf hβ _ ih =>
    exact .all β (mem_diff_ne hf (by simp) _) hβ (fun j => (ih j).mono_set sub_swap)
  | ex m hf hm hβ _ ih => exact .ex m (mem_diff_ne hf (by simp) _) hm hβ (ih.mono_set sub_swap)
  | cut C r' hC hr' h0 h1 _ _ ih0 ih1 =>
    exact .cut C r' hC hr' h0 h1 (ih0.mono_set sub_swap) (ih1.mono_set sub_swap)
  | grow hβ _ ih => exact .grow hβ ih

/-- Lemma B.2(c), inversion for `∨`. -/
theorem Der.inv_or {A₀ A₁ : Fml} {r n : ℕ} {α : CE} {Δ : Set Fml} (h : Der r n α Δ) :
    Der r n α (insert A₀ (insert A₁ (Δ \ {Fml.or A₀ A₁}))) := by
  induction h with
  | ax p hp hpt => exact .ax p (mem_diff_ne2 hp (by simp) _ _) hpt
  | and hAB h0 h1 _ _ ih0 ih1 =>
    exact .and (mem_diff_ne2 hAB (by simp) _ _) h0 h1 (ih0.mono_set sub_swap2)
      (ih1.mono_set sub_swap2)
  | @orl n α Γ A B β hAB h0 _ ih0 =>
    by_cases hX : Fml.or A B = Fml.or A₀ A₁
    · simp only [Fml.or.injEq] at hX
      obtain ⟨rfl, rfl⟩ := hX
      refine (ih0.mono_set ?_).mono_height h0.reach
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · exact .orl (mem_diff_ne2 hAB hX _ _) h0 (ih0.mono_set sub_swap2)
  | @orr n α Γ A B β hAB h0 _ ih0 =>
    by_cases hX : Fml.or A B = Fml.or A₀ A₁
    · simp only [Fml.or.injEq] at hX
      obtain ⟨rfl, rfl⟩ := hX
      refine (ih0.mono_set ?_).mono_height h0.reach
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
      tauto
    · exact .orr (mem_diff_ne2 hAB hX _ _) h0 (ih0.mono_set sub_swap2)
  | all β hf hβ _ ih =>
    exact .all β (mem_diff_ne2 hf (by simp) _ _) hβ (fun j => (ih j).mono_set sub_swap2)
  | ex m hf hm hβ _ ih =>
    exact .ex m (mem_diff_ne2 hf (by simp) _ _) hm hβ (ih.mono_set sub_swap2)
  | cut C r' hC hr' h0 h1 _ _ ih0 ih1 =>
    exact .cut C r' hC hr' h0 h1 (ih0.mono_set sub_swap2) (ih1.mono_set sub_swap2)
  | grow hβ _ ih => exact .grow hβ ih

/-- Lemma B.2(d), identity: `n ⊢^{2k}_0 Γ, A, Ā` when `rk A ≤ k`. -/
theorem Der.ident {A : Fml} {k : ℕ} (hA : RkLe A k) :
    ∀ {r n : ℕ} {Γ : Set Fml}, A ∈ Γ → A.dual ∈ Γ → Der r n (fin (2 * k)) Γ := by
  induction hA with
  | atom p k =>
    intro r n Γ h1 h2
    by_cases hp : p
    · exact .ax p h1 hp
    · exact .ax (¬ p) h2 hp
  | @and A B k _ _ ih1 ih2 =>
    intro r n Γ h1 h2
    refine .and (β₀ := fin (2 * k + 1)) (β₁ := fin (2 * k + 1)) h1 (lt_fin (by omega))
      (lt_fin (by omega)) ?_ ?_
    · exact .orl (Set.mem_insert_of_mem _ h2) (lt_fin (by omega))
        (ih1 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
    · exact .orr (Set.mem_insert_of_mem _ h2) (lt_fin (by omega))
        (ih2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
  | @or A B k _ _ ih1 ih2 =>
    intro r n Γ h1 h2
    refine .and (β₀ := fin (2 * k + 1)) (β₁ := fin (2 * k + 1)) h2 (lt_fin (by omega))
      (lt_fin (by omega)) ?_ ?_
    · exact .orl (Set.mem_insert_of_mem _ h1) (lt_fin (by omega))
        (ih1 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact .orr (Set.mem_insert_of_mem _ h1) (lt_fin (by omega))
        (ih2 (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  | @all f k _ ih =>
    intro r n Γ h1 h2
    refine .all (fun _ => fin (2 * k + 1)) h1 (fun i => lt_fin (by omega)) (fun i => ?_)
    exact .ex i (Set.mem_insert_of_mem _ h2) (le_max_right _ _) (lt_fin (by omega))
      (ih i (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
  | @ex f k _ ih =>
    intro r n Γ h1 h2
    refine .all (fun _ => fin (2 * k + 1)) h2 (fun i => lt_fin (by omega)) (fun i => ?_)
    exact .ex i (Set.mem_insert_of_mem _ h1) (le_max_right _ _) (lt_fin (by omega))
      (ih i (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- A true quantifier-free sentence of rank `≤ k` is derivable at height `k`. -/
theorem Der.true_qf {A : Fml} {k : ℕ} (hk : RkLe A k) :
    QF A → A.Tr → ∀ {r n : ℕ} {Γ : Set Fml}, A ∈ Γ → Der r n (fin k) Γ := by
  induction hk with
  | atom p k => intro _ hp r n Γ h; exact .ax p h hp
  | @and A B k _ _ ih1 ih2 =>
    intro hq ht r n Γ h
    cases hq with
    | and q1 q2 =>
      exact .and h (lt_fin (by omega)) (lt_fin (by omega))
        (ih1 q1 ht.1 (Set.mem_insert _ _)) (ih2 q2 ht.2 (Set.mem_insert _ _))
  | @or A B k _ _ ih1 ih2 =>
    intro hq ht r n Γ h
    cases hq with
    | or q1 q2 =>
      rcases ht with ht | ht
      · exact .orl h (lt_fin (by omega)) (ih1 q1 ht (Set.mem_insert _ _))
      · exact .orr h (lt_fin (by omega)) (ih2 q2 ht (Set.mem_insert _ _))
  | all _ _ => intro hq; cases hq
  | ex _ _ => intro hq; cases hq

/-! ### Lemma B.3: raising the control -/

theorem Der.raise {r : ℕ} {Γ : Set Fml} {κ : CE} :
    ∀ (γ : CE) {n n' : ℕ}, Der r n' κ Γ → n ≤ n' → n' ≤ H γ n → Der r n (add κ γ) Γ := by
  intro γ
  induction h : val γ using WellFoundedLT.induction generalizing γ with
  | ind o ih =>
    intro n n' d hn hn'
    by_cases he : n' = n
    · subst he; exact d.mono_height (reach_add_self _ _ _)
    rcases γ with ⟨_ | ⟨e, rest⟩⟩
    · rw [H_zero] at hn'; omega
    rcases e with ⟨_ | ⟨x, xs⟩⟩
    · -- successor
      rw [H_succ] at hn'
      have hlt : val (mk rest) < o := by
        rw [← h, val_cons]; exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
      have d' := ih _ hlt (mk rest) rfl (n := n + 1) d (by omega) hn'
      have e1 : add κ (mk (mk [] :: rest)) = succ (add κ (mk rest)) := by
        rcases κ with ⟨k⟩; simp [add, succ, zero]
      rw [e1]
      exact .grow (lt_succ_self _ _) d'
    · -- limit
      rw [H_lim] at hn'
      have hlt := h ▸ val_P_lt n (mk (x :: xs)) rest
      have d' := ih _ hlt _ rfl d hn hn'
      exact d'.mono_height (reach_add κ (Reach.step n _))

/-! ### Lemma B.5: reduction -/

theorem Der.reduce {C : Fml} {r : ℕ}
    (hC : (∃ f, C = Fml.ex f) ∨ (∃ A B, C = Fml.or A B)) (hCr : RkLe C r)
    {n₀ : ℕ} {α : CE} {Γ : Set Fml} (d₁ : Der r n₀ α (insert C.dual Γ)) :
    ∀ {n : ℕ} {β : CE} {Δ : Set Fml}, Der r n β Δ → n₀ ≤ n →
      Der r n (add α β) ((Δ \ {C}) ∪ Γ) := by
  intro n β Δ h
  induction h with
  | ax p hp hpt =>
    intro _
    refine .ax p (Or.inl ⟨hp, ?_⟩) hpt
    rintro he
    simp only [Set.mem_singleton_iff] at he
    rcases hC with ⟨f, rfl⟩ | ⟨A, B, rfl⟩ <;> cases he
  | @and n β Γ' A B β₀ β₁ hAB h0 h1 _ _ ih0 ih1 =>
    intro hn
    have hne : Fml.and A B ≠ C := by rcases hC with ⟨f, rfl⟩ | ⟨A, B, rfl⟩ <;> simp
    refine .and (Or.inl ⟨hAB, hne⟩) (h0.add_left α) (h1.add_left α)
      ((ih0 hn).mono_set ?_) ((ih1 hn).mono_set ?_) <;>
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        at hx ⊢
      tauto
  | @orl n β Γ' A B β' hAB h0 d0 ih0 =>
    intro hn
    by_cases hX : Fml.or A B = C
    · -- principal reduction
      subst hX
      have hdual : (Fml.or A B).dual = Fml.and A.dual B.dual := rfl
      rw [hdual] at d₁
      have hinv := (d₁.inv_and (A₀ := A.dual) (A₁ := B.dual) false).weak (n' := n) (r' := r) (α' := α)
        (Γ' := insert A.dual ((Γ' \ {Fml.or A B}) ∪ Γ)) ?_ le_rfl hn (Reach.refl _ _)
      · cases hCr with
        | @or _ _ r0 hA _ =>
          refine .cut A r0 hA (by omega) (h0.add_left α) (lt_add_self α h0.ne_zero)
            ((ih0 hn).mono_set ?_) hinv
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
            at hx ⊢
          tauto
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Bool.false_eq_true, ite_false] at hx ⊢
        tauto
    · refine .orl (Or.inl ⟨hAB, hX⟩) (h0.add_left α) ((ih0 hn).mono_set ?_)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        at hx ⊢
      tauto
  | @orr n β Γ' A B β' hAB h0 d0 ih0 =>
    intro hn
    by_cases hX : Fml.or A B = C
    · subst hX
      have hdual : (Fml.or A B).dual = Fml.and A.dual B.dual := rfl
      rw [hdual] at d₁
      have hinv := (d₁.inv_and (A₀ := A.dual) (A₁ := B.dual) true).weak (n' := n) (r' := r) (α' := α)
        (Γ' := insert B.dual ((Γ' \ {Fml.or A B}) ∪ Γ)) ?_ le_rfl hn (Reach.refl _ _)
      · cases hCr with
        | @or _ _ r0 _ hB =>
          refine .cut B r0 hB (by omega) (h0.add_left α) (lt_add_self α h0.ne_zero)
            ((ih0 hn).mono_set ?_) hinv
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
            at hx ⊢
          tauto
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          ite_true] at hx ⊢
        tauto
    · refine .orr (Or.inl ⟨hAB, hX⟩) (h0.add_left α) ((ih0 hn).mono_set ?_)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        at hx ⊢
      tauto
  | @all n β Γ' f β' hf hβ _ ih =>
    intro hn
    have hne : Fml.all f ≠ C := by rcases hC with ⟨f, rfl⟩ | ⟨A, B, rfl⟩ <;> simp
    refine .all (fun i => add α (β' i)) (Or.inl ⟨hf, hne⟩) (fun i => (hβ i).add_left α)
      (fun i => ((ih i (le_trans hn (le_max_left _ _))).mono_set ?_))
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      at hx ⊢
    tauto
  | @ex n β Γ' f β' m hf hm h0 _ ih0 =>
    intro hn
    by_cases hX : Fml.ex f = C
    · subst hX
      have hdual : (Fml.ex f).dual = Fml.all (fun i => (f i).dual) := rfl
      rw [hdual] at d₁
      have hinv := (d₁.inv_all (f := fun i => (f i).dual) m).weak (n' := n) (r' := r) (α' := α)
        (Γ' := insert (f m).dual ((Γ' \ {Fml.ex f}) ∪ Γ)) ?_ le_rfl (by omega)
        (Reach.refl _ _)
      · cases hCr with
        | @ex _ r0 hfr =>
          refine .cut (f m) r0 (hfr m) (by omega) (h0.add_left α) (lt_add_self α h0.ne_zero)
            ((ih0 hn).mono_set ?_) hinv
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
            at hx ⊢
          tauto
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          at hx ⊢
        tauto
    · refine .ex m (Or.inl ⟨hf, hX⟩) hm (h0.add_left α) ((ih0 hn).mono_set ?_)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        at hx ⊢
      tauto
  | @cut n β Γ' β₀ β₁ C' r' hC' hr' h0 h1 _ _ ih0 ih1 =>
    intro hn
    refine .cut C' r' hC' hr' (h0.add_left α) (h1.add_left α) ((ih0 hn).mono_set ?_)
      ((ih1 hn).mono_set ?_) <;>
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        at hx ⊢
      tauto
  | grow hβ _ ih =>
    intro hn
    exact .grow (hβ.add_left α) (ih (by omega))

/-! ### Lemma B.6: elimination -/

theorem Der.elim {r : ℕ} (hr : 1 ≤ r) {n : ℕ} {α : CE} {Γ : Set Fml}
    (h : Der (r + 1) n α Γ) : 2 ≤ n → Der r n (opow α) Γ := by
  induction h with
  | ax p hp hpt => intro _; exact .ax p hp hpt
  | and hAB h0 h1 _ _ ih0 ih1 =>
    intro hn
    exact .and hAB (lemma_h hn h0).2 (lemma_h hn h1).2 (ih0 hn) (ih1 hn)
  | orl hAB h0 _ ih0 => intro hn; exact .orl hAB (lemma_h hn h0).2 (ih0 hn)
  | orr hAB h0 _ ih0 => intro hn; exact .orr hAB (lemma_h hn h0).2 (ih0 hn)
  | all β hf hβ _ ih =>
    intro hn
    exact .all (fun i => opow (β i)) hf
      (fun i => (lemma_h (le_trans hn (le_max_left _ _)) (hβ i)).2)
      (fun i => ih i (le_trans hn (le_max_left _ _)))
  | ex m hf hm hβ _ ih0 => intro hn; exact .ex m hf hm (lemma_h hn hβ).2 (ih0 hn)
  | grow hβ _ ih => intro hn; exact .grow (lemma_h hn hβ).2 (ih (by omega))
  | @cut n α Γ β₀ β₁ C r' hC hr' h0 h1 _ _ ih0 ih1 =>
    intro hn
    have e0 := ih0 hn
    have e1 := ih1 hn
    by_cases hat : ∃ p, C = Fml.atom p
    · obtain ⟨p, rfl⟩ := hat
      exact .cut (Fml.atom p) 0 (.atom p 0) (by omega) (lemma_h hn h0).2 (lemma_h hn h1).2 e0 e1
    obtain ⟨γ, hγ0, hγ1, hγ⟩ := lt_join h0 h1
    have f0 := e0.mono_height (reach_opow hγ0)
    have f1 := e1.mono_height (reach_opow hγ1)
    have hCr : RkLe C r := hC.mono (by omega)
    have hfin : Reach n (add (opow γ) (opow γ)) (opow α) := by
      rw [add_opow_self]; exact (lemma_h hn hγ).1
    rcases C with p | ⟨A, B⟩ | ⟨A, B⟩ | f | f
    · exact absurd ⟨p, rfl⟩ hat
    · -- C = A ∧ B: reduce on its dual
      have d := Der.reduce (C := (Fml.and A B).dual) (Or.inr ⟨_, _, rfl⟩) hCr.dual
        (by rw [Fml.dual_dual]; exact f0) f1 le_rfl
      exact (d.mono_set (by intro x; simp; tauto)).mono_height hfin
    · have d := Der.reduce (C := Fml.or A B) (Or.inr ⟨_, _, rfl⟩) hCr f1 f0 le_rfl
      exact (d.mono_set (by intro x; simp; tauto)).mono_height hfin
    · have d := Der.reduce (C := (Fml.all f).dual) (Or.inl ⟨_, rfl⟩) hCr.dual
        (by rw [Fml.dual_dual]; exact f0) f1 le_rfl
      exact (d.mono_set (by intro x; simp; tauto)).mono_height hfin
    · have d := Der.reduce (C := Fml.ex f) (Or.inl ⟨_, rfl⟩) hCr f1 f0 le_rfl
      exact (d.mono_set (by intro x; simp; tauto)).mono_height hfin

/-- Lemma B.6, last claim: cuts of rank `0` are cuts on atoms and can be removed. -/
theorem Der.elim0 {n : ℕ} {α : CE} {Γ : Set Fml} (h : Der 1 n α Γ) : Der 0 n α Γ := by
  induction h with
  | ax p hp hpt => exact .ax p hp hpt
  | and hAB h0 h1 _ _ ih0 ih1 => exact .and hAB h0 h1 ih0 ih1
  | orl hAB h0 _ ih0 => exact .orl hAB h0 ih0
  | orr hAB h0 _ ih0 => exact .orr hAB h0 ih0
  | all β hf hβ _ ih => exact .all β hf hβ ih
  | ex m hf hm hβ _ ih0 => exact .ex m hf hm hβ ih0
  | grow hβ _ ih => exact .grow hβ ih
  | @cut n α Γ β₀ β₁ C r' hC hr' h0 h1 _ _ ih0 ih1 =>
    have hr0 : r' = 0 := by omega
    subst hr0
    obtain ⟨p, rfl⟩ := hC.zero_atom
    by_cases hp : p
    · have := ih1.del_false (p := ¬ p) (by simpa using hp)
      exact (this.mono_set (by intro x; simp [Fml.dual]; tauto)).mono_height h1.reach
    · have := ih0.del_false hp
      exact (this.mono_set (by intro x; simp; tauto)).mono_height h0.reach

/-! ### Lemma B.7: bounding -/

/-- `Σ₁` sentences: quantifier-free, or `∃x δ(x)` with `δ` quantifier-free. -/
def Sig1 (A : Fml) : Prop := QF A ∨ ∃ f, A = Fml.ex f ∧ ∀ i, QF (f i)

/-- truth with the existential witness bounded by `N`. -/
def BTr (N : ℕ) : Fml → Prop
  | Fml.atom p => p
  | Fml.and A B => A.Tr ∧ B.Tr
  | Fml.or A B => A.Tr ∨ B.Tr
  | Fml.all f => ∀ i, (f i).Tr
  | Fml.ex f => ∃ m ≤ N, (f m).Tr

theorem BTr.mono {N N' : ℕ} (hN : N ≤ N') : ∀ {A : Fml}, BTr N A → BTr N' A
  | Fml.atom _, h => h
  | Fml.and _ _, h => h
  | Fml.or _ _, h => h
  | Fml.all _, h => h
  | Fml.ex _, ⟨m, hm, h⟩ => ⟨m, hm.trans hN, h⟩

theorem BTr.of_qf {N : ℕ} {A : Fml} (hq : QF A) : BTr N A ↔ A.Tr := by
  cases hq <;> rfl

theorem Der.bound {n : ℕ} {α : CE} {Γ : Set Fml} (h : Der 0 n α Γ) :
    (∀ A ∈ Γ, Sig1 A) → ∃ A ∈ Γ, BTr (H α n) A := by
  induction h with
  | ax p hp hpt => intro _; exact ⟨_, hp, hpt⟩
  | @and n α Γ A B β₀ β₁ hAB h0 h1 _ _ ih0 ih1 =>
    intro hΓ
    have hq : QF (Fml.and A B) := by
      rcases hΓ _ hAB with hq | ⟨f, hf, _⟩
      · exact hq
      · cases hf
    cases hq with
    | and qA qB =>
      have hs : ∀ X, Sig1 X → ∀ Y ∈ Γ, Sig1 Y := fun _ _ Y hY => hΓ Y hY
      obtain ⟨X, hX, hXt⟩ := ih0 (by
        intro Y hY; rcases hY with rfl | hY; exact Or.inl qA; exact hΓ Y hY)
      obtain ⟨Y, hY, hYt⟩ := ih1 (by
        intro Z hZ; rcases hZ with rfl | hZ; exact Or.inl qB; exact hΓ Z hZ)
      rcases hX with rfl | hX
      · rcases hY with rfl | hY
        · exact ⟨_, hAB, ⟨(BTr.of_qf qA).1 hXt, (BTr.of_qf qB).1 hYt⟩⟩
        · exact ⟨Y, hY, hYt.mono (H_reach h1.reach)⟩
      · exact ⟨X, hX, hXt.mono (H_reach h0.reach)⟩
  | @orl n α Γ A B β hAB h0 _ ih0 =>
    intro hΓ
    have hq : QF (Fml.or A B) := by
      rcases hΓ _ hAB with hq | ⟨f, hf, _⟩
      · exact hq
      · cases hf
    cases hq with
    | or qA qB =>
      obtain ⟨X, hX, hXt⟩ := ih0 (by
        intro Y hY; rcases hY with rfl | hY; exact Or.inl qA; exact hΓ Y hY)
      rcases hX with rfl | hX
      · exact ⟨_, hAB, Or.inl ((BTr.of_qf qA).1 hXt)⟩
      · exact ⟨X, hX, hXt.mono (H_reach h0.reach)⟩
  | @orr n α Γ A B β hAB h0 _ ih0 =>
    intro hΓ
    have hq : QF (Fml.or A B) := by
      rcases hΓ _ hAB with hq | ⟨f, hf, _⟩
      · exact hq
      · cases hf
    cases hq with
    | or qA qB =>
      obtain ⟨X, hX, hXt⟩ := ih0 (by
        intro Y hY; rcases hY with rfl | hY; exact Or.inl qB; exact hΓ Y hY)
      rcases hX with rfl | hX
      · exact ⟨_, hAB, Or.inr ((BTr.of_qf qB).1 hXt)⟩
      · exact ⟨X, hX, hXt.mono (H_reach h0.reach)⟩
  | all β hf _ _ _ =>
    intro hΓ
    rcases hΓ _ hf with hq | ⟨g, hg, _⟩
    · cases hq
    · cases hg
  | @ex n α Γ f β m hf hm h0 _ ih0 =>
    intro hΓ
    have hq : ∀ i, QF (f i) := by
      rcases hΓ _ hf with hq | ⟨g, hg, hg'⟩
      · cases hq
      · cases hg; exact hg'
    obtain ⟨X, hX, hXt⟩ := ih0 (by
      intro Y hY; rcases hY with rfl | hY; exact Or.inl (hq m); exact hΓ Y hY)
    rcases hX with rfl | hX
    · exact ⟨_, hf, m, hm.trans (H_ge α n), (BTr.of_qf (hq m)).1 hXt⟩
    · exact ⟨X, hX, hXt.mono (H_reach h0.reach)⟩
  | cut C r' _ hr' => intro _; omega
  | @grow n α Γ β hβ _ ih =>
    intro hΓ
    obtain ⟨X, hX, hXt⟩ := ih hΓ
    refine ⟨X, hX, hXt.mono ?_⟩
    have e : H β (n + 1) = H (succ β) n := by rcases β with ⟨b⟩; simp [succ, zero, H_succ]
    rw [e]; exact H_reach hβ

/-! ### Iterated elimination and the comparison with `ε₀` -/

/-- `ω_k`: `ω_0 = 1`, `ω_{k+1} = ω^{ω_k}`. -/
def tower : ℕ → CE
  | 0 => one
  | k + 1 => opow (tower k)

/-- `F_{ε₀}(x) = F_{ε₀[x]}(x)` with `ε₀[x] = ω_{x+1}`. -/
def Fe0 (x : ℕ) : ℕ := F (tower (x + 1)) x

/-- `ω³·k`. -/
def omul3 (k : ℕ) : CE := mk (List.replicate k (fin 3))

/-- `ω_k(α)`: `k`-fold exponentiation. -/
def iterOp : ℕ → CE → CE
  | 0, α => α
  | k + 1, α => opow (iterOp k α)

theorem iterOp_opow (α : CE) : ∀ k, iterOp k (opow α) = iterOp (k + 1) α
  | 0 => rfl
  | k + 1 => by simp only [iterOp]; rw [iterOp_opow α k]; rfl

theorem iterOp_tower (j : ℕ) : ∀ k, iterOp k (tower j) = tower (j + k)
  | 0 => rfl
  | k + 1 => by simp only [iterOp]; rw [iterOp_tower j k]; rfl

theorem reach_iterOp {n : ℕ} {β α : CE} (h : Reach n β α) : ∀ k, Reach n (iterOp k β) (iterOp k α)
  | 0 => h
  | k + 1 => reach_opow (reach_iterOp h k)

theorem tower_ne_zero : ∀ k, tower k ≠ zero
  | 0 => by simp [tower, one, zero]
  | k + 1 => opow_ne_zero _

theorem reach_tower_succ (n : ℕ) : ∀ k, Reach n (tower k) (tower (k + 1))
  | 0 => one_reach n _ (tower_ne_zero 1)
  | k + 1 => reach_opow (reach_tower_succ n k)

theorem reach_tower_le (n : ℕ) {j k : ℕ} (h : j ≤ k) : Reach n (tower j) (tower k) := by
  induction k, h using Nat.le_induction with
  | base => exact Reach.refl _ _
  | succ k _ ih => exact ih.trans (reach_tower_succ n k)

theorem reach_replicate_le (n : ℕ) (x : CE) {a b : ℕ} (h : a ≤ b) :
    Reach n (mk (List.replicate a x)) (mk (List.replicate b x)) := by
  induction b, h using Nat.le_induction with
  | base => exact Reach.refl _ _
  | succ b _ ih =>
    refine ih.trans ?_
    rw [replicate_add]; exact reach_add_self _ _ _

theorem comparison {ℓ x : ℕ} (hx : ℓ + 4 ≤ x) :
    Reach x (iterOp ℓ (omul3 ℓ)) (tower (x + 1)) := by
  have h1 : Reach x (omul3 ℓ) (omul3 (x + 1)) := reach_replicate_le x _ (by omega)
  have h2 : Reach x (omul3 (x + 1)) (opow (fin 4)) := by
    have : P x (opow (fin 4)) = omul3 (x + 1) := by
      simp [opow, fin, omul3, P, List.replicate_succ, zero]
    rw [← this]; exact Reach.step _ _
  have h3 : Reach x (opow (fin 4)) (tower 2) := by
    refine reach_opow (fin_reach x (by omega) _ ?_)
    simp [tower, opow, IsFin, one, zero]
  have h4 : Reach x (tower 2) (tower (x + 1 - ℓ)) := reach_tower_le x (by omega)
  have h5 := reach_iterOp (h1.trans (h2.trans (h3.trans h4))) ℓ
  rw [iterOp_tower] at h5
  rwa [show x + 1 - ℓ + ℓ = x + 1 by omega] at h5

theorem H_tower_le (x : ℕ) : H (tower (x + 1)) x ≤ Fe0 x := by
  unfold Fe0
  rw [show tower (x + 1) = opow (tower x) from rfl, ← F_eq_H, F_eq_H, F_eq_H]
  exact H_reach (reach_opow (reach_tower_succ x x))

theorem Der.elim_iter {x : ℕ} (hx : 2 ≤ x) {Γ : Set Fml} :
    ∀ (k : ℕ) {α : CE}, Der (k + 1) x α Γ → Der 1 x (iterOp k α) Γ
  | 0, _, h => h
  | k + 1, α, h => by
    have h' := Der.elim (r := k + 1) (by omega) h hx
    have := Der.elim_iter hx k h'
    rwa [iterOp_opow] at this

/-- Cut elimination, bounding and the comparison together: a derivation of a `Σ₁` sequent
with control `x ≥ ℓ+4`, cut rank `ℓ+1` and height `ω³·ℓ` has a witness below `F_{ε₀}(x)`. -/
theorem upper_core {ℓ x : ℕ} (hx : ℓ + 4 ≤ x) {Γ : Set Fml}
    (h : Der (ℓ + 1) x (omul3 ℓ) Γ) (hΓ : ∀ A ∈ Γ, Sig1 A) : ∃ A ∈ Γ, BTr (Fe0 x) A := by
  have h1 := Der.elim_iter (by omega) ℓ h
  obtain ⟨A, hA, hAt⟩ := h1.elim0.bound hΓ
  exact ⟨A, hA, hAt.mono ((H_reach (comparison hx)).trans (H_tower_le x))⟩

end MetaGrowth.Hardy
