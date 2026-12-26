import MetaGrowth.PAModel

/-! # Extracting discrete ordered semiring laws from PAbasic -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section

class Peano (M : Type) [CommSemiring M] [LinearOrder M] : Prop where
  count : Countable M
  model : Model M
  nn : ∀ x : M, 0 ≤ x
  gap : ∀ x y : M, x < y → ∃ z, x + z = y
  first : ∀ x : M, 0 < x → 1 ≤ x

section
variable {M : Type} [Zero M] [One M] [Add M] [Mul M] [LT M]

private theorem basic (h : Model M) (i : ℕ) (hi : i < PAbasic.length) :
    Holds (fun _ : ℕ => (0 : M)) PAbasic[i] :=
  h _ (.inl (List.getElem_mem hi)) _

@[instance_reducible] private def algebra (h : Model M) : CommSemiring M := by
  have ac : ∀ x y : M, x+y = y+x := fun x y => basic h 1 (by decide) y x
  have mc : ∀ x y : M, x*y = y*x := fun x y => basic h 3 (by decide) y x
  have ld : ∀ x y z : M, x*(y+z) = x*y+x*z := fun x y z => basic h 4 (by decide) z y x
  have az : ∀ x : M, x+0=x := basic h 5 (by decide)
  have mz : ∀ x : M, x*0=0 := basic h 6 (by decide)
  have mo : ∀ x : M, x*1=x := basic h 7 (by decide)
  exact {
    add_assoc := fun x y z => basic h 0 (by decide) z y x
    add_comm := ac
    add_zero := az
    zero_add := fun x => (ac _ _).trans (az x)
    nsmul := nsmulRec
    mul_assoc := fun x y z => basic h 2 (by decide) z y x
    mul_comm := mc
    mul_zero := mz
    zero_mul := fun x => (mc _ _).trans (mz x)
    mul_one := mo
    one_mul := fun x => (mc _ _).trans (mo x)
    left_distrib := ld
    right_distrib := fun x y z => by rw [mc,ld,mc z x,mc z y] }

@[instance_reducible] private def order (h : Model M) : LinearOrder M := by
  classical
  let : IsStrictTotalOrder M (· < ·) := {
    irrefl := basic h 8 (by decide)
    trans := fun x y z => basic h 9 (by decide) z y x
    trichotomous := fun x y => by
      have k : ¬x < y → x ≠ y → y < x := basic h 10 (by decide) y x
      tauto }
  exact linearOrderOfSTO (· < ·)
end

theorem proof {a : Fm}
    (h : ∀ (M : Type) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
      [Peano M], ∀ ρ : ℕ → M, Holds ρ a) : Upper.PAProves a := by
  apply Henkin.complete_countable
  intro M z o plus times lt count m ρ
  let := algebra m
  let := order m
  have add : ∀ x y c : M, x < y → x+c < y+c :=
    fun x y c => basic m 11 (by decide) c y x
  have mul : ∀ x y c : M, 0 < c → x < y → x*c < y*c :=
    fun x y c => basic m 12 (by decide) c y x
  have pos : (0 : M) < 1 := basic m 14 (by decide)
  let : IsStrictOrderedRing M := {
    zero_le_one := pos.le
    exists_pair_ne := ⟨0,1,pos.ne⟩
    add_le_add_left := fun x y h c => by
      rcases h.eq_or_lt with rfl|k
      · exact le_rfl
      · exact (add x y c k).le
    le_of_add_le_add_left := fun x y z h => le_of_not_gt (fun k =>
      (add z y x k).not_ge (by rwa [add_comm z,add_comm y]))
    mul_lt_mul_of_pos_right := fun {c} hc {x y} h => mul x y c hc h
    mul_lt_mul_of_pos_left := fun {c} hc {x y} h => by
      rw [mul_comm c,mul_comm c]; exact mul x y c hc h }
  let : Peano M := {
    count := count
    model := m
    nn := fun x => by
      by_cases e : x = 0
      · exact e.ge
      have p : 0 < x := basic m 16 (by decide) x e
      exact p.le
    gap := fun x y e => by
      have f : Holds (push x (push y (fun _ => (0 : M))))
          (exs (imp (Fm.lt (.var 1) (.var 2)) (eq (.add (.var 1) (.var 0)) (.var 2)))) :=
        basic m 13 (by decide) y x
      obtain ⟨c,k⟩ := (hex _ _).mp f
      exact ⟨c,k e⟩
    first := fun x hx => by
      by_cases e : 1 < x
      · exact e.le
      have f : x = 1 := basic m 15 (by decide) x hx e
      exact f.ge }
  exact h M ρ

end
end MetaGrowth.Hardy.PA.Henkin
