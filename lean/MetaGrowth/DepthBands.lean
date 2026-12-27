import MetaGrowth.PredicateLimits

/-! A bound for sums of at most k entries of a weighted list, with
repetitions and a freely chosen remainder in [0,t]. The estimate uses
only natural numbers, even when k depends on the proof. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Finset

def Band (D : List ℕ) (k t y : ℕ) : Prop :=
  ∃ l : List ℕ, l ⊆ D ∧ l.length ≤ k ∧ ∃ r ≤ t, y = l.sum + r

namespace Band
variable {D : List ℕ} {k k' t t' x y : ℕ}

theorem zero (D : List ℕ) (k t : ℕ) : Band D k t 0 :=
  ⟨[],by simp,by simp,0,Nat.zero_le _,rfl⟩

theorem single (hx : x ∈ D) (hk : 1 ≤ k) : Band D k t x :=
  ⟨[x],by simpa using hx,hk,0,Nat.zero_le _,by simp⟩

theorem mono (h : Band D k t y) (a : k ≤ k') (b : t ≤ t') : Band D k' t' y := by
  obtain ⟨l,u,v,r,w,e⟩ := h
  exact ⟨l,u,v.trans a,r,w.trans b,e⟩

theorem push (h : Band D k t y) (hx : x ∈ D) : Band D (k+1) t (x+y) := by
  obtain ⟨l,u,v,r,w,rfl⟩ := h
  exact ⟨x::l,List.cons_subset.mpr ⟨hx,u⟩,Nat.succ_le_succ v,r,w,by simp [Nat.add_assoc]⟩

theorem shift (h : Band D k t y) (x : ℕ) : Band D k (t+x) (x+y) := by
  obtain ⟨l,u,v,r,w,rfl⟩ := h
  exact ⟨l,u,v,r+x,by omega,by omega⟩

end Band

private theorem large_count (D : List ℕ) (q : ℕ) :
    (q+1)*(D.filter (fun i => decide (q < i))).toFinset.card ≤ D.sum := by
  refine (Nat.mul_le_mul_left _ (List.toFinset_card_le _)).trans ?_
  induction D with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons,decide_eq_true_eq,List.sum_cons]
    split <;> (try simp only [List.length_cons,Nat.mul_succ]) <;> omega

/-- A large sum has a summand above q. Remove one occurrence and
use the preceding cover for the remainder. -/
private theorem band_step {D : List ℕ} {k t C : ℕ} (hD : D.sum ≤ C) (ht : t+1 ≤ C)
    (A : Finset ℕ) (ha : t+1 ≤ A.card) (cover : ∀ i, Band D k t i → i ∈ A) :
    ∃ B : Finset ℕ, t+1 ≤ B.card ∧ (∀ i, Band D (k+1) t i → i ∈ B) ∧
      B.card^2 ≤ (k+3)^2*(C*A.card) := by
  let q := Nat.sqrt (C*A.card)
  let L := (D.filter (fun i => decide (q < i))).toFinset
  let f := fun z : ℕ × ℕ => z.1 + z.2
  let U := (L ×ˢ A).image f
  let I := range ((k+1)*q+t+1)
  have qlo : t+1 ≤ q := Nat.le_sqrt.mpr (Nat.mul_le_mul ht ha)
  have qi : I.card = (k+1)*q+t+1 := card_range _
  have small : U.card ≤ q := by
    have u : U.card ≤ L.card * A.card := by
      unfold U
      exact card_image_le.trans (card_product _ _).le
    have paid : (q+1)*L.card ≤ C := (large_count D q).trans hD
    by_contra! bad
    have a := Nat.mul_le_mul_left (q+1) (show q+1 ≤ L.card*A.card by omega)
    rw [← Nat.mul_assoc] at a
    exact (Nat.lt_succ_sqrt _).not_ge (a.trans (Nat.mul_le_mul_right _ paid))
  refine ⟨I ∪ U,le_trans (by omega : t+1 ≤ I.card) (card_le_card subset_union_left),?_,?_⟩
  · rintro i ⟨l,u,v,r,w,rfl⟩
    by_cases h : ∀ x ∈ l, x ≤ q
    · have a : l.sum ≤ l.length*q := by simpa using List.sum_le_length_nsmul l q h
      have := Nat.mul_le_mul_right q v
      exact mem_union_left _ (mem_range.mpr (by omega))
    push Not at h
    obtain ⟨x,hx,g⟩ := h
    have xl : x ∈ L := by simp [L,u hx,g]
    obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp hx
    have sub : b ++ c ⊆ D := by
      intro i hi
      apply u
      simp only [List.mem_append,List.mem_cons] at *
      tauto
    simp only [List.length_append,List.length_cons] at v
    have rem := cover _ ⟨b ++ c,sub,by simp only [List.length_append]; omega,r,w,rfl⟩
    refine mem_union_right _ (mem_image.mpr ⟨(x,_),mem_product.mpr ⟨xl,rem⟩,?_⟩)
    simp only [f,List.sum_append,List.sum_cons]; omega
  · have a := card_union_le I U
    have b : (I ∪ U).card ≤ (k+3)*q := by
      rw [show k+3 = (k+1)+2 by omega,Nat.add_mul]
      omega
    refine (Nat.pow_le_pow_left b 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)

def factor (k : ℕ) := (k+2)^2

theorem band_cover (D : List ℕ) {t C : ℕ} (hD : D.sum ≤ C) (ht : t+1 ≤ C) (k : ℕ) :
    ∃ A : Finset ℕ, t+1 ≤ A.card ∧ (∀ i, Band D k t i → i ∈ A) ∧
      A.card^(2^k)*C ≤ (factor k*C)^(2^k)*(t+1) := by
  induction k with
  | zero =>
    refine ⟨range (t+1),by simp,?_,?_⟩
    · rintro i ⟨l,_,v,r,w,e⟩
      have : l = [] := by simpa using v
      subst l
      simp only [List.sum_nil] at e
      exact mem_range.mpr (by omega)
    · simp only [card_range,pow_zero,pow_one]
      rw [Nat.mul_comm (t+1)]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  | succ k ih =>
    obtain ⟨A,a,u,b⟩ := ih
    obtain ⟨B,v,w,z⟩ := band_step hD ht A a u
    refine ⟨B,v,w,?_⟩
    let F := factor (k+1)
    let e := 2^k
    have h : A.card^e*C ≤ (F*C)^e*(t+1) := by
      have m : factor k ≤ F := Nat.pow_le_pow_left (by omega) _
      exact b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ m) _))
    have g : B.card^2 ≤ F*C*A.card := by rw [Nat.mul_assoc]; exact z
    rw [pow_succ' 2 k,pow_mul,pow_mul (factor (k+1)*C)]
    calc
      _ ≤ (F*C*A.card)^e*C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left g e)
      _ = (F*C)^e*(A.card^e*C) := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ (F*C)^e*((F*C)^e*(t+1)) := Nat.mul_le_mul_left _ h
      _ = ((F*C)^2)^e*(t+1) := by rw [← Nat.mul_assoc, ← pow_two, ← pow_mul, Nat.mul_comm e 2, pow_mul]

end MetaGrowth.Hardy.PA.PredicateRule
