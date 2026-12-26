import MetaGrowth.PredicateUniform

/-! Limits of two proof techniques. Neither example is a speedup theorem. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic Compact
open Upper.Schematic.Formula (realize)

/-- Weight alone permits a sumset containing m³ consecutive integers. -/
theorem dense_sums (m : ℕ) (hm : 1 ≤ m) :
    ∃ l : List ℕ, l.sum ≤ 2*m^4 ∧ ∀ i < m^3, ∃ x ∈ l, ∃ y ∈ l, i = x+y := by
  let a := List.range (m^2)
  let b := (List.range m).map (fun j => m^2*j)
  refine ⟨a ++ b,?_,?_⟩
  · have small (l : List ℕ) (k : ℕ) (h : ∀ i ∈ l, i ≤ k) : l.sum ≤ l.length*k := by
      induction l with
      | nil => simp
      | cons x xs ih =>
        have := h _ List.mem_cons_self
        have := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
        rw [List.sum_cons,List.length_cons,Nat.succ_mul]
        omega
    have u := small a (m^2) (fun i hi => (List.mem_range.mp hi).le)
    have v := small b (m^3) (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      rw [show m^3 = m^2*m by ring]
      exact Nat.mul_le_mul_left _ (List.mem_range.mp hj).le)
    rw [List.sum_append]
    refine (Nat.add_le_add u v).trans ?_
    simp only [a,b,List.length_map,List.length_range]
    apply le_of_eq
    ring
  · intro i hi
    have u : i / m^2 < m := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      rwa [show m*m^2 = m^3 by ring])
    exact ⟨i % m^2, List.mem_append.mpr (.inl (List.mem_range.mpr (Nat.mod_lt _ (by positivity)))),
      _,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,List.mem_range.mpr u,rfl⟩)),
      (Nat.mod_add_div i _).symm⟩

namespace Negation
private def P : Formula := .atom (.var 0)
private def I (a : Formula) := Formula.imp a a
private def row : ℕ → Formula
  | 0 => .imp P (.imp (I P) P)
  | 1 => .imp P (I P)
  | 2 => .imp (.imp P (.imp (I P) P)) (.imp (.imp P (I P)) (I P))
  | 3 => .imp (.imp P (I P)) (I P)
  | 4 => I P
  | 5 => I (.neg P)
  | _ => I (.neg (.eq .zero .zero))

def proof : Lines where
  L := 7
  line := row
  valid := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (.logical (.a1 P (I P)))
    · exact .inl (.logical (.a1 P P))
    · exact .inl (.logical (.a2 P (I P) P))
    · exact .inr (.inl ⟨0,by decide,2,by decide,rfl⟩)
    · exact .inr (.inl ⟨1,by decide,3,by decide,rfl⟩)
    · exact .inr (.inr (.inr ⟨4,by decide,.neg P,rfl⟩))
    · exact .inr (.inr (.inr ⟨5,by decide,.eq .zero .zero,rfl⟩))

theorem arithmetic_end : proof.L = 7 ∧
    proof.line (proof.L-1) = Formula.embed
      (.imp (.neg (.eq .zero .zero)) (.neg (.eq .zero .zero))) := ⟨rfl,rfl⟩

private theorem not_start : ¬ Start (row 5) := by
  intro h
  generalize e : row 5 = a at h
  cases h with
  | arithmetic h =>
    have w := congrArg offset e
    have aux (b : Fm) : offset (Formula.embed b) = 0 := by
      induction b <;> simp only [Formula.embed,offset, *] <;> rfl
    rw [aux] at w
    exact absurd w (by decide)
  | inductionPA a => simp [row,I,Formula.inductionAx] at e
  | logical h => cases h <;> cases e

private theorem grows (r q : Pred2) (u : ℕ) (hu : u < 5)
    (e : realize r (row 5) = realize q (row u)) : ht r.val < ht q.val := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp [row,I,P,realize] at e
  have := congrArg ht e
  simp only [ht,posAt,plug,ht_sub] at this
  omega

/-- A single schematic substitution can obstruct a common finite
interpretation family, even with an arithmetic final line. -/
theorem no_closed : ¬ ∃ rs, Closed proof rs := by
  rintro ⟨rs,h,g⟩
  have v : Lookup proof 5 rs := g 5 (by decide)
  rcases v with w|⟨u,_,j,hj,e⟩|⟨u,_,e⟩|⟨u,hu,f⟩
  · exact not_start w
  · change row j = Formula.imp (row u) (row 5) at e
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      simp [row,I,P] at e
  · change row 5 = Formula.all (row u) at e
    cases e
  · have unbounded (n : ℕ) : ∃ r ∈ rs, n ≤ ht r.val := by
      induction n with
      | zero => exact ⟨_,h,Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨r,hr,t⟩ := ih
        obtain ⟨q,hq,e⟩ := f r hr
        exact ⟨_,hq,Nat.lt_of_le_of_lt t (grows r q u hu e)⟩
    have bound (l : List Pred2) (r : Pred2) (hr : r ∈ l) : ht r.val ≤ weight l := by
      induction l with
      | nil => simp at hr
      | cons a l ih =>
        simp only [weight,List.map_cons,List.sum_cons] at *
        rcases List.mem_cons.mp hr with e|e
        · rw [e]; exact (ht_size _).trans (Nat.le_add_right _ _)
        · exact (ih e).trans (Nat.le_add_left _ _)
    obtain ⟨r,hr,v⟩ := unbounded (weight rs+1)
    exact Nat.not_succ_le_self _ (v.trans (bound _ _ hr))

end Negation
end MetaGrowth.Hardy.PA.PredicateRule
