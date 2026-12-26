import MetaGrowth.Quadratic
/-! Weighted sumsets of depths. Only large entries require a product
bound. The small sums are all inside a single short interval. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Finset Quadratic

private def big (l : List ℕ) (t : ℕ) := (l.filter fun i => decide (t < i)).toFinset

private theorem big_bound (l : List ℕ) (t : ℕ) : (big l t).card*t ≤ l.sum := by
  refine (Nat.mul_le_mul_right t (List.toFinset_card_le _)).trans ?_
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.filter_cons,decide_eq_true_eq,List.sum_cons]
    split <;> (try simp only [List.length_cons,Nat.succ_mul]) <;> omega

theorem sum_cover (l : List ℕ) {m : ℕ} (hm : 1 ≤ m) (cost : l.sum ≤ 38*m^4) :
    ∃ S : Finset ℕ, S.card ≤ 73*m^3 ∧ (∀ i ≤ 6, i ∈ S) ∧
      ∀ i ∈ l, ∀ j ∈ l, i+j ∈ S := by
  have b : (big l (6*m^2)).card ≤ 7*m^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 6*m^2 by positivity)
    calc
      _ ≤ 38*m^4 := (big_bound _ _).trans cost
      _ ≤ 7*m^2*(6*m^2) := by ring_nf; omega
  have c : l.toFinset.card ≤ 14*m^2 := by
    have sub : l.toFinset ⊆ range (6*m^2+1) ∪ big l (6*m^2) := by
      intro i hi
      have h := List.mem_toFinset.mp hi
      simp [big,h]; omega
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at this
    have := Nat.one_le_pow 2 m hm
    omega
  let t := 19*m^3
  have a : (big l t).card ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t by unfold t; positivity)
    exact (big_bound _ _).trans (cost.trans (by unfold t; apply le_of_eq; ring))
  let P := (big l t) ×ˢ l.toFinset
  let f := fun p : ℕ × ℕ => p.1 + p.2
  refine ⟨range (2*t+7) ∪ P.image f,?_,fun i hi => mem_union_left _ (mem_range.mpr (by omega)),?_⟩
  · refine (card_union_le _ _).trans ?_
    have u : (P.image f).card ≤ 28*m^3 := by
      refine card_image_le.trans ?_
      unfold P
      rw [card_product]
      exact (Nat.mul_le_mul a c).trans (by apply le_of_eq; ring)
    rw [card_range]
    have := Nat.one_le_pow 3 m hm
    unfold t
    omega
  · intro i hi j hj
    have large (x y : ℕ) (hx : x ∈ l) (hy : y ∈ l) (h : t < x) :
        x+y ∈ P.image f := mem_image.mpr ⟨(x,y),by simp [P,big,hx,hy,h],rfl⟩
    by_cases h : t < i
    · exact mem_union_right _ (large _ _ hi hj h)
    by_cases g : t < j
    · rw [Nat.add_comm i j]
      exact mem_union_right _ (large _ _ hj hi g)
    exact mem_union_left _ (mem_range.mpr (by omega))

theorem count_bound (S : Finset ℕ) (n : ℕ) : cnt S.toList n ≤ S.card := by
  suffices cnt S.toList n ≤ (S.filter (· ≤ n)).card from
    this.trans (card_le_card (filter_subset _ _))
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have sub : S.filter (· ≤ n) ⊆ S.filter (· ≤ n+1) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,Nat.le_succ_of_le (mem_filter.mp hi).2⟩
    rw [cnt]
    split
    · rename_i h
      have s : S.filter (· ≤ n) ⊂ S.filter (· ≤ n+1) := by
        refine ⟨sub,fun bad => ?_⟩
        have := bad (mem_filter.mpr ⟨mem_toList.mp h,le_rfl⟩)
        exact Nat.not_succ_le_self _ (mem_filter.mp this).2
      exact Nat.lt_of_le_of_lt ih (card_lt_card s)
    · exact ih.trans (card_le_card sub)

end MetaGrowth.Hardy.PA.PredicateRule
