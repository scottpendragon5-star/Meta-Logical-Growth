import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fundamental sequences and Hardy functions (Paper III, Lemma B.1)

Formal Cantor expressions `mk [e₁, …, e_k]` (smallest term first) stand for
`ω ^ e_k + ⋯ + ω ^ e₁`.  The fundamental step `P n` acts on the smallest term, with Freund's
fundamental sequences `(δ + ω^(γ+1))[n] = δ + ω^γ·(n+1)` and `(δ + ω^μ)[n] = δ + ω^(μ[n])`.
The sum `δ + α` of Lemma B.1 (normal sums) is concatenation `add δ α`; no normal-form
hypothesis is needed for the statements below.  The denotation `val` into `Ordinal` is used
only for well-founded recursion.
-/

namespace MetaGrowth.Hardy

inductive CE : Type
  | mk : List CE → CE

open CE Ordinal

def zero : CE := mk []
def one : CE := mk [zero]
/-- `add δ α` is the (normal) sum `δ + α`. -/
def add : CE → CE → CE
  | mk d, mk a => mk (a ++ d)
/-- `opow α` is `ω ^ α`. -/
def opow (α : CE) : CE := mk [α]
/-- `succ β` is `β + 1`. -/
def succ : CE → CE
  | mk b => mk (zero :: b)
/-- the finite ordinal `k`. -/
def fin (k : ℕ) : CE := mk (List.replicate k zero)

/-- the fundamental step `P_n`. -/
def P (n : ℕ) : CE → CE
  | mk [] => mk []
  | mk (mk [] :: rest) => mk rest
  | mk (mk (mk [] :: erest) :: rest) => mk (List.replicate (n + 1) (mk erest) ++ rest)
  | mk (mk (mk (x :: xs) :: erest) :: rest) => mk (P n (mk (mk (x :: xs) :: erest)) :: rest)

/-- denotation, used for well-founded recursion. -/
noncomputable def val : CE → Ordinal.{0}
  | mk [] => 0
  | mk (e :: rest) => val (mk rest) + ω ^ val e

theorem val_cons (e : CE) (rest : List CE) : val (mk (e :: rest)) = val (mk rest) + ω ^ val e := by
  rw [val]

theorem val_nil : val (mk []) = 0 := by rw [val]

theorem val_replicate (x : CE) (rest : List CE) :
    ∀ k : ℕ, val (mk (List.replicate k x ++ rest)) = val (mk rest) + ω ^ val x * k
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, val_cons, val_replicate x rest k, add_assoc,
      Nat.cast_succ, mul_add_one]

theorem val_P_lt (n : ℕ) : ∀ (e : CE) (rest : List CE), val (P n (mk (e :: rest))) < val (mk (e :: rest))
  | mk [], rest => by
    rw [P, val_cons, val_nil, opow_zero]
    exact lt_add_one _
  | mk (mk [] :: erest), rest => by
    rw [P, val_replicate, val_cons, val_cons, val_nil, opow_zero]
    apply (add_lt_add_iff_left _).2
    rw [opow_add, opow_one]
    exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)
  | mk (mk (x :: xs) :: erest), rest => by
    rw [P, val_cons, val_cons]
    apply (add_lt_add_iff_left _).2
    exact (opow_lt_opow_iff_right one_lt_omega0).2 (val_P_lt n (mk (x :: xs)) erest)

theorem val_P_le (n : ℕ) (α : CE) : val (P n α) ≤ val α := by
  rcases α with ⟨_ | ⟨e, rest⟩⟩
  · simp [P]
  · exact (val_P_lt n e rest).le

/-! ### Reachability `β ⪯_n α` -/

def Reach (n : ℕ) (β α : CE) : Prop := ∃ j, (P n)^[j] α = β

/-- `β ⊲_n α`: `β + 1 ⪯_n α`. -/
def Lt (n : ℕ) (β α : CE) : Prop := Reach n (succ β) α

theorem Reach.refl (n : ℕ) (α : CE) : Reach n α α := ⟨0, rfl⟩

theorem Reach.trans {n : ℕ} {γ β α : CE} (h₁ : Reach n γ β) (h₂ : Reach n β α) : Reach n γ α := by
  obtain ⟨i, rfl⟩ := h₁
  obtain ⟨j, rfl⟩ := h₂
  exact ⟨i + j, by rw [Function.iterate_add_apply]⟩

theorem Reach.step (n : ℕ) (α : CE) : Reach n (P n α) α := ⟨1, rfl⟩

theorem Lt.reach {n : ℕ} {β α : CE} (h : Lt n β α) : Reach n β α :=
  (by rcases β with ⟨b⟩; exact Reach.step n (mk (zero :: b)) : Reach n β (succ β)).trans h

theorem P_zero (n : ℕ) : P n zero = zero := by simp [P, zero]

theorem iterate_zero (n j : ℕ) : (P n)^[j] zero = zero := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, P_zero, ih]

theorem Reach.of_zero {n : ℕ} {β : CE} (h : Reach n β zero) : β = zero := by
  obtain ⟨j, rfl⟩ := h; exact iterate_zero n j

/-- every expression reaches `0`. -/
theorem zero_reach (n : ℕ) : ∀ α : CE, Reach n zero α := by
  intro α
  induction h : val α using WellFoundedLT.induction generalizing α with
  | ind o ih =>
    rcases α with ⟨_ | ⟨e, rest⟩⟩
    · exact Reach.refl n _
    · exact (ih _ (h ▸ val_P_lt n e rest) _ rfl).trans (Reach.step n _)

/-! ### (a) sums -/

theorem P_add (n : ℕ) (δ : CE) (e : CE) (rest : List CE) :
    P n (add δ (mk (e :: rest))) = add δ (P n (mk (e :: rest))) := by
  rcases δ with ⟨d⟩
  rcases e with ⟨_ | ⟨x, erest⟩⟩
  · simp [add, P]
  · rcases x with ⟨_ | ⟨y, ys⟩⟩
    · simp [add, P]
    · simp [add, P]

theorem add_zero' (δ : CE) : add δ zero = δ := by
  rcases δ with ⟨d⟩; simp [add, zero]

theorem iterate_add (n : ℕ) (δ : CE) :
    ∀ (j : ℕ) (α : CE), ∃ j', (P n)^[j'] (add δ α) = add δ ((P n)^[j] α)
  | 0, α => ⟨0, rfl⟩
  | j + 1, α => by
    obtain ⟨j', hj'⟩ := iterate_add n δ j α
    rw [Function.iterate_succ_apply']
    rcases hα : (P n)^[j] α with ⟨_ | ⟨e, rest⟩⟩
    · refine ⟨j', ?_⟩
      rw [hj', hα]; simp [P]
    · refine ⟨j' + 1, ?_⟩
      rw [Function.iterate_succ_apply', hj', hα, P_add]

/-- Lemma B.1(a). -/
theorem reach_add {n : ℕ} {β α : CE} (δ : CE) (h : Reach n β α) :
    Reach n (add δ β) (add δ α) := by
  obtain ⟨j, rfl⟩ := h
  obtain ⟨j', hj'⟩ := iterate_add n δ j α
  exact ⟨j', hj'⟩

theorem reach_add_self (n : ℕ) (δ α : CE) : Reach n δ (add δ α) := by
  have := reach_add δ (zero_reach n α)
  rwa [add_zero'] at this

/-! ### finite expressions and (c) -/

def IsFin : CE → Prop
  | mk l => ∀ e ∈ l, e = zero

theorem fin_succ (n k : ℕ) : P n (fin (k + 1)) = fin k := by
  simp [fin, List.replicate_succ, P, zero]

theorem reach_fin {n j : ℕ} : ∀ {k : ℕ}, j ≤ k → Reach n (fin j) (fin k)
  | k, hjk => by
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Reach.refl n _
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact (reach_fin (by omega : j ≤ k')).trans (by rw [← fin_succ n k']; exact Reach.step n _)

theorem isFin_eq {l : List CE} (h : IsFin (mk l)) : mk l = fin l.length := by
  simp only [fin]
  congr 1
  exact List.eq_replicate_iff.2 ⟨rfl, h⟩

theorem P_lim_ne (n : ℕ) (x : CE) (xs erest : List CE) :
    ∃ y ys, P n (mk (mk (x :: xs) :: erest)) = mk (y :: ys) := by
  rcases x with ⟨_ | ⟨z, zs⟩⟩
  · exact ⟨mk xs, List.replicate n (mk xs) ++ erest, by simp [P, List.replicate_succ]⟩
  · exact ⟨_, _, by rw [P]⟩

/-- Lemma B.1(c), first part. -/
theorem fin_reach (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) :
    ∀ α : CE, ¬ IsFin α → Reach n (fin k) α := by
  intro α
  induction h : val α using WellFoundedLT.induction generalizing α with
  | ind o ih =>
    intro hinf
    rcases α with ⟨_ | ⟨e, rest⟩⟩
    · exact absurd (fun e he => by simp at he) hinf
    have IH : ¬ IsFin (P n (mk (e :: rest))) → Reach n (fin k) (mk (e :: rest)) := fun hP =>
      (ih _ (h ▸ val_P_lt n e rest) _ rfl hP).trans (Reach.step n _)
    rcases e with ⟨_ | ⟨x, erest⟩⟩
    · apply IH
      simp only [P]
      intro hrest
      exact hinf (fun e he => by
        rcases List.mem_cons.1 he with rfl | he
        · rfl
        · exact hrest e he)
    · rcases x with ⟨_ | ⟨y, ys⟩⟩
      · -- successor exponent
        by_cases hfin : IsFin (P n (mk (mk (mk [] :: erest) :: rest)))
        · -- then `erest = []` and `rest` finite
          simp only [P, IsFin] at hfin
          have hrest : ∀ e ∈ rest, e = zero := fun e he => hfin e (List.mem_append_right _ he)
          have herest : mk erest = zero := hfin _ (List.mem_append_left _
            (List.mem_replicate.2 ⟨by omega, rfl⟩))
          have hP : P n (mk (mk (mk [] :: erest) :: rest)) = fin (n + 1 + rest.length) := by
            simp only [P]
            rw [isFin_eq (l := List.replicate (n + 1) (mk erest) ++ rest)
              (fun e he => hfin e he)]
            simp
          refine (?_ : Reach n (fin k) (fin (n + 1 + rest.length))).trans ?_
          · exact reach_fin (by omega)
          · rw [← hP]; exact Reach.step n _
        · exact IH hfin
      · obtain ⟨y', ys', hy⟩ := P_lim_ne n y ys erest
        apply IH
        simp only [P, IsFin]
        intro hall
        have := hall _ (List.mem_cons_self ..)
        rw [hy] at this
        simp [zero] at this

/-- Lemma B.1(c), second part. -/
theorem one_reach (n : ℕ) (α : CE) (hα : α ≠ zero) : Reach n one α := by
  by_cases hf : IsFin α
  · rcases α with ⟨l⟩
    rw [isFin_eq hf]
    have : l.length ≠ 0 := fun h0 => hα (by simp [zero, List.length_eq_zero_iff.1 h0])
    exact @reach_fin n 1 l.length (by omega)
  · exact fin_reach n (k := 1) (by omega) α hf

/-! ### (b) powers -/

theorem replicate_add (x : CE) (k : ℕ) :
    mk (List.replicate (k + 1) x) = add (mk (List.replicate k x)) (opow x) := by
  simp [add, opow, List.replicate_succ]

theorem reach_replicate (n : ℕ) (x : CE) : ∀ k : ℕ, Reach n (opow x) (mk (List.replicate (k + 1) x))
  | 0 => by simpa [opow] using Reach.refl n (opow x)
  | k + 1 => by
    refine (reach_replicate n x k).trans ?_
    rw [replicate_add x (k + 1)]
    exact reach_add_self n _ _

theorem reach_opow_step (n : ℕ) (α : CE) : Reach n (opow (P n α)) (opow α) := by
  rcases α with ⟨_ | ⟨e, rest⟩⟩
  · simpa [P] using Reach.refl n (opow (mk []))
  · rcases e with ⟨_ | ⟨x, erest⟩⟩
    · -- α = mk rest + 1
      have : P n (opow (mk (mk [] :: rest))) = mk (List.replicate (n + 1) (mk rest)) := by
        simp [opow, P]
      simp only [P]
      refine (reach_replicate n (mk rest) n).trans ?_
      rw [← this]; exact Reach.step n _
    · rcases x with ⟨_ | ⟨y, ys⟩⟩
      · -- successor exponent: `P α` is a limit expression and `P (ω^α) = ω^(P α)`
        have : P n (opow (mk (mk (mk [] :: erest) :: rest))) =
            opow (P n (mk (mk (mk [] :: erest) :: rest))) := by
          simp only [opow, P]
        rw [← this]; exact Reach.step n _
      · have : P n (opow (mk (mk (mk (y :: ys) :: erest) :: rest))) =
            opow (P n (mk (mk (mk (y :: ys) :: erest) :: rest))) := by
          simp only [opow, P]
        rw [← this]; exact Reach.step n _

/-- Lemma B.1(b). -/
theorem reach_opow {n : ℕ} {β α : CE} (h : Reach n β α) : Reach n (opow β) (opow α) := by
  obtain ⟨j, rfl⟩ := h
  induction j with
  | zero => exact Reach.refl n _
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (reach_opow_step n _).trans ih

/-! ### (d) Bachmann property -/

theorem bachmann (n : ℕ) : ∀ (e : CE) (rest : List CE), e ≠ zero →
    Reach (n + 1) (P n (mk (e :: rest))) (P (n + 1) (mk (e :: rest)))
  | mk [], _, he => absurd rfl he
  | mk (mk [] :: erest), rest, _ => by
    simp only [P]
    have : mk (List.replicate (n + 1 + 1) (mk erest) ++ rest) =
        add (mk (List.replicate (n + 1) (mk erest) ++ rest)) (opow (mk erest)) := by
      simp [add, opow, List.replicate_succ]
    rw [this]; exact reach_add_self _ _ _
  | mk (mk (x :: xs) :: erest), rest, _ => by
    have ih := bachmann n (mk (x :: xs)) erest (by simp [zero])
    have h1 : P n (mk (mk (mk (x :: xs) :: erest) :: rest)) =
        add (mk rest) (opow (P n (mk (mk (x :: xs) :: erest)))) := by
      rw [P]; simp [add, opow]
    have h2 : P (n + 1) (mk (mk (mk (x :: xs) :: erest) :: rest)) =
        add (mk rest) (opow (P (n + 1) (mk (mk (x :: xs) :: erest)))) := by
      rw [P]; simp [add, opow]
    rw [h1, h2]
    exact reach_add _ (reach_opow ih)

theorem reach_P_succ (n : ℕ) (α : CE) : Reach (n + 1) (P n α) α := by
  rcases α with ⟨_ | ⟨e, rest⟩⟩
  · simpa [P] using Reach.refl (n + 1) (mk [])
  · by_cases he : e = zero
    · subst he
      have : P n (mk (zero :: rest)) = P (n + 1) (mk (zero :: rest)) := by simp [P, zero]
      rw [this]; exact Reach.step _ _
    · exact (bachmann n e rest he).trans (Reach.step _ _)

/-- Lemma B.1(d), one step. -/
theorem Reach.succ_ctrl {n : ℕ} {β α : CE} (h : Reach n β α) : Reach (n + 1) β α := by
  obtain ⟨j, rfl⟩ := h
  induction j generalizing α with
  | zero => exact Reach.refl _ _
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (α := P n α)).trans (reach_P_succ n α)

/-- Lemma B.1(d). -/
theorem Reach.mono {n n' : ℕ} (hn : n ≤ n') {β α : CE} (h : Reach n β α) : Reach n' β α := by
  induction n', hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ_ctrl

theorem Lt.mono {n n' : ℕ} (hn : n ≤ n') {β α : CE} (h : Lt n β α) : Lt n' β α :=
  Reach.mono hn h

/-! ### Hardy functions -/

/-- the Hardy hierarchy `H_α`. -/
def H : CE → ℕ → ℕ
  | mk [], n => n
  | mk (mk [] :: rest), n => H (mk rest) (n + 1)
  | mk (mk (x :: xs) :: rest), n => H (P n (mk (mk (x :: xs) :: rest))) n
termination_by α => val α
decreasing_by
  · rw [val_cons, val_nil, opow_zero]; exact lt_add_one _
  · exact val_P_lt n _ _

theorem H_zero (n : ℕ) : H (mk []) n = n := by rw [H]

theorem H_succ (rest : List CE) (n : ℕ) : H (mk (mk [] :: rest)) n = H (mk rest) (n + 1) := by
  rw [H]

theorem H_lim (x : CE) (xs rest : List CE) (n : ℕ) :
    H (mk (mk (x :: xs) :: rest)) n = H (P n (mk (mk (x :: xs) :: rest))) n := by
  rw [H]

/-- the induction statement for Lemma B.1(e). -/
def HProp (α : CE) : Prop :=
  (∀ n, n ≤ H α n) ∧ (∀ n, H α n < H α (n + 1)) ∧ (∀ n, H (P n α) n ≤ H α n)

theorem H_reach_of {o : Ordinal} (hQ : ∀ γ : CE, val γ ≤ o → HProp γ) {n : ℕ} :
    ∀ (j : ℕ) (α : CE), val α ≤ o → H ((P n)^[j] α) n ≤ H α n
  | 0, _, _ => le_rfl
  | j + 1, α, hα => by
    rw [Function.iterate_succ_apply]
    exact (H_reach_of hQ j (P n α) ((val_P_le n α).trans hα)).trans ((hQ α hα).2.2 n)

theorem hprop : ∀ α : CE, HProp α := by
  intro α
  induction h : val α using WellFoundedLT.induction generalizing α with
  | ind o ih =>
    have IH : ∀ γ : CE, val γ < o → HProp γ := fun γ hγ => ih _ hγ γ rfl
    rcases α with ⟨_ | ⟨e, rest⟩⟩
    · refine ⟨fun n => by rw [H_zero], fun n => by rw [H_zero, H_zero]; omega,
        fun n => by simp [P]⟩
    have hlt : val (mk rest) < o := by
      rw [← h, val_cons]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    rcases e with ⟨_ | ⟨x, xs⟩⟩
    · obtain ⟨h1, h2, -⟩ := IH _ hlt
      refine ⟨fun n => by rw [H_succ]; exact (Nat.le_succ n).trans (h1 _),
        fun n => by rw [H_succ, H_succ]; exact h2 _, fun n => ?_⟩
      simp only [P]; rw [H_succ]; exact (h2 n).le
    · have hPlt : ∀ m, val (P m (mk (mk (x :: xs) :: rest))) < o := fun m =>
        h ▸ val_P_lt m _ rest
      refine ⟨fun n => ?_, fun n => ?_, fun n => by rw [H_lim]⟩
      · rw [H_lim]; exact (IH _ (hPlt n)).1 n
      · -- strict monotonicity at a limit
        rw [H_lim, H_lim]
        have hb := bachmann n (mk (x :: xs)) rest (by simp [zero])
        obtain ⟨j, hj⟩ := hb
        have h2 := (IH _ (hPlt n)).2.1 n
        have h3 : H (P n (mk (mk (x :: xs) :: rest))) (n + 1) ≤
            H (P (n + 1) (mk (mk (x :: xs) :: rest))) (n + 1) := by
          rw [← hj]
          exact H_reach_of (o := val (P (n + 1) (mk (mk (x :: xs) :: rest))))
            (fun γ hγ => IH γ (lt_of_le_of_lt hγ (hPlt _))) j _ le_rfl
        exact lt_of_lt_of_le h2 h3

/-- Lemma B.1(e). -/
theorem H_ge (α : CE) (n : ℕ) : n ≤ H α n := (hprop α).1 n

theorem H_strictMono (α : CE) : StrictMono (H α) :=
  strictMono_nat_of_lt_succ (hprop α).2.1

theorem H_reach {n : ℕ} {β α : CE} (h : Reach n β α) : H β n ≤ H α n := by
  obtain ⟨j, rfl⟩ := h
  exact H_reach_of (o := val α) (fun γ _ => hprop γ) j α le_rfl

/-- Lemma B.1(f): `H_{δ+α} = H_δ ∘ H_α` for normal sums. -/
theorem H_add (δ : CE) : ∀ (α : CE) (n : ℕ), H (add δ α) n = H δ (H α n) := by
  intro α
  induction h : val α using WellFoundedLT.induction generalizing α with
  | ind o ih =>
    intro n
    rcases δ with ⟨d⟩
    rcases α with ⟨_ | ⟨e, rest⟩⟩
    · simp [add, H_zero]
    rcases e with ⟨_ | ⟨x, xs⟩⟩
    · have hlt : val (mk rest) < o := by
        rw [← h, val_cons]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      have := ih _ hlt (mk rest) rfl (n + 1)
      simp only [add, List.cons_append] at this ⊢
      rw [H_succ, H_succ, this]
    · have hlt := h ▸ val_P_lt n (mk (x :: xs)) rest
      have := ih _ hlt (P n (mk (mk (x :: xs) :: rest))) rfl n
      have hP := P_add n (mk d) (mk (x :: xs)) rest
      simp only [add, List.cons_append] at this hP ⊢
      rw [H_lim, H_lim, hP, this]

/-! ### (g) the fast-growing hierarchy -/

/-- the fast-growing hierarchy in Freund's version (Section 6 of Paper III). -/
def F : CE → ℕ → ℕ
  | mk [], x => x + 1
  | mk (mk [] :: rest), x => (F (mk rest))^[x + 1] x
  | mk (mk (y :: ys) :: rest), x => F (P x (mk (mk (y :: ys) :: rest))) x
termination_by α => val α
decreasing_by
  · rw [val_cons, val_nil, opow_zero]; exact lt_add_one _
  · exact val_P_lt x _ _

theorem H_replicate (x : CE) : ∀ (k n : ℕ),
    H (mk (List.replicate k x)) n = (H (opow x))^[k] n
  | 0, n => by simp [H_zero]
  | k + 1, n => by
    rw [replicate_add, H_add, H_replicate x k, Function.iterate_succ_apply]

/-- Lemma B.1(g): `F_α = H_{ω^α}`. -/
theorem F_eq_H : ∀ (α : CE) (x : ℕ), F α x = H (opow α) x := by
  intro α
  induction h : val α using WellFoundedLT.induction generalizing α with
  | ind o ih =>
    intro x
    rcases α with ⟨_ | ⟨e, rest⟩⟩
    · rw [F, opow, H_succ, H_zero]
    rcases e with ⟨_ | ⟨y, ys⟩⟩
    · have hlt : val (mk rest) < o := by
        rw [← h, val_cons]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      have hF : F (mk rest) = H (opow (mk rest)) := funext (ih _ hlt (mk rest) rfl)
      rw [F, hF, show opow (mk (mk [] :: rest)) = mk [mk (mk [] :: rest)] from rfl, H_lim]
      simp only [P, List.append_nil]
      rw [H_replicate]
    · have hlt := h ▸ val_P_lt x (mk (y :: ys)) rest
      rw [F, ih _ hlt _ rfl x, opow, opow, H_lim (mk (y :: ys)) rest [] x]
      congr 1

/-! ### (h) -/

/-- Lemma B.1(h): if `n ≥ 2` and `β ⊲_n α` then `ω^β·2 ⪯_n ω^α` and `ω^β ⊲_n ω^α`. -/
theorem lemma_h {n : ℕ} (hn : 2 ≤ n) {β α : CE} (h : Lt n β α) :
    Reach n (mk [β, β]) (opow α) ∧ Lt n (opow β) (opow α) := by
  have h1 : Reach n (opow (succ β)) (opow α) := reach_opow h
  have h2 : P n (opow (succ β)) = mk (List.replicate (n + 1) β) := by
    rcases β with ⟨b⟩; simp [opow, succ, P, zero]
  have h3 : Reach n (mk (List.replicate (n + 1) β)) (opow α) := by
    rw [← h2]; exact (Reach.step n _).trans h1
  -- `ω^β·3 ⪯ ω^β·(n+1)`
  have h4 : ∀ k, Reach n (mk (List.replicate 3 β)) (mk (List.replicate (k + 3) β)) := by
    intro k
    induction k with
    | zero => exact Reach.refl _ _
    | succ k ih =>
      refine ih.trans ?_
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, replicate_add β (k + 3)]
      exact reach_add_self _ _ _
  have h5 : Reach n (mk (List.replicate 3 β)) (opow α) := by
    obtain ⟨k, hk⟩ : ∃ k, n + 1 = k + 3 := ⟨n - 2, by omega⟩
    exact (h4 k).trans (hk ▸ h3)
  -- `ω^β·2 + 1 ⪯ ω^β·3`
  have hβ : opow β ≠ zero := by simp [opow, zero]
  have h6 : Reach n (succ (mk [β, β])) (mk (List.replicate 3 β)) := by
    have := reach_add (mk [β, β]) (one_reach n (opow β) hβ)
    simpa [add, one, opow, succ, List.replicate_succ] using this
  have h7 : Lt n (mk [β, β]) (opow α) := h6.trans h5
  refine ⟨h7.reach, ?_⟩
  -- `ω^β + 1 ⪯ ω^β·2`
  have h8 : Reach n (succ (opow β)) (mk [β, β]) := by
    have := reach_add (opow β) (one_reach n (opow β) hβ)
    simpa [add, one, opow, succ] using this
  exact h8.trans h7.reach

end MetaGrowth.Hardy
