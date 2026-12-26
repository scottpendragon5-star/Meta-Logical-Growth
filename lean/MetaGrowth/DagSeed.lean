import MetaGrowth.DagStore
import MetaGrowth.UpperSelectors

/-!
# A common table for all iterates and numerals up to a given level

The previous predicate inside a compact step lies under ten binders.
Its only possible free slots are 0 and 2, so even a substituted step
shares that exact previous vertex. Store one copy of each raw iterate.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Node Fm Build Compact Upper

def Cached : Domain Pred2 := fun p s => formula p.val ∈ s

theorem tail_fixed (p : Pred2) (σ : ℕ → Tm) :
    p.val.subst (underTen σ) = p.val := by
  refine (subst_congr _ (σ := underTen σ) (σ' := Tm.var) ?_).trans (identity_sub _)
  intro i hi
  rcases p.property _ hi with rfl|rfl <;> rfl

theorem cached_step (l : Language) (σ : ℕ → Tm) :
    BF Cached (fun p => (next l p).val.subst σ) := by
  apply step_local (a := Subtype.val) (syntaxData l)
  refine ⟨0,fun p s hp => ?_⟩
  dsimp only
  rw [tail_fixed,formula_hit hp]

/-- A permissible parameter is either the fixed base or a jump with a
stored tail. No bound on the unfolded size of that tail is needed. -/
def AtLevel (l : Language) : Domain Pred2 := fun p s =>
  p = origin l ∨ ∃ q, p = next l q ∧ Cached q s

def AtPair (l : Language) : Domain Pairs := fun x s =>
  AtLevel l x.1 s ∧ term (num x.2) ∈ s

theorem level_good (l : Language) : Sharing.good (AtLevel l) := by
  intro σ
  obtain ⟨c,hc⟩ := cached_step l σ
  refine ⟨wt ((origin l).val.subst σ) + c,?_⟩
  rintro p s (rfl|⟨q,rfl,hq⟩)
  · exact (tree_formula s _).trans (Nat.le_add_right _ _)
  · exact (hc q s hq).trans (Nat.le_add_left _ _)

theorem pair_good (l : Language) : Sharing.good (AtPair l) := by
  constructor
  · intro σ
    obtain ⟨c,hc⟩ := pred_local _ (level_good l) σ
    exact ⟨c,fun p s ⟨_,h⟩ => hc p s h.1⟩
  · exact ⟨0,fun _ _ r => (term_hit r.2).le⟩

def Bank (l : Language) (n : ℕ) (s : List Node) : Prop :=
  Valid s ∧ ∀ i ≤ n, Cached (predAt l i) s ∧ term (num i) ∈ s

theorem Bank.level {l n s} (h : Bank l n s) (k : ℕ) (hk : k ≤ n) :
    AtLevel l (predAt l k) s := by
  cases k with
  | zero => exact .inl rfl
  | succ k => exact .inr ⟨predAt l k,rfl,(h.2 k (by omega)).1⟩

theorem seed (l : Language) :
    ∃ C : ℕ, ∀ n, ∃ s, Bank l n s ∧ volume s ≤ C*(n+1) := by
  obtain ⟨d,hd⟩ := cached_step l Tm.var
  let a := (origin l).val
  refine ⟨2*(wt a+d+3),?_⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨s,_,vs,hs,es⟩ := store_formula [] a [] (fun _ e => e) trivial
    obtain ⟨t,ht,vt,hm,et⟩ := store_term s (num 0) s (fun _ e => e) vs
    refine ⟨t,⟨vt,?_⟩,?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨ht hs,hm⟩
    · have h1 := tree_formula [] a
      have h2 := tree_term s (num 0)
      rw [num_weight] at h2
      rw [show volume [] = 0 from rfl] at es
      omega
  | succ n ih =>
    obtain ⟨s,⟨v,h⟩,e⟩ := ih
    obtain ⟨hc,hm⟩ := h n le_rfl
    have hstep : fcst s (predAt l (n+1)).val ≤ d := by
      have hh := hd (predAt l n) s hc
      dsimp only at hh
      rw [identity_sub] at hh
      exact hh
    have hnum : tcst s (num (n+1)) ≤ 2 := by
      rw [num,tcst]
      split
      · omega
      · rw [term_hit hm]
        have ht := tree_term s .one
        rw [tw] at ht
        omega
    obtain ⟨t,ht,vt,ha,et⟩ := store_formula s (predAt l (n+1)).val s (fun _ i => i) v
    obtain ⟨u,hu,vu,hb,eu⟩ := store_term s (num (n+1)) t ht vt
    refine ⟨u,⟨vu,?_⟩,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|hi
      · exact ⟨hu ha,hb⟩
      · obtain ⟨hf,hw⟩ := h i (by omega)
        exact ⟨hu (ht hf),hu (ht hw)⟩
    · rw [Nat.mul_succ]; omega

end MetaGrowth.Hardy.PA.Dag
