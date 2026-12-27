import MetaGrowth.PredicateLibrary

/-! The top four layers of all arithmetic interpretations of a schematic
line need only two numbers per schematic node, plus the top layers of
the interpreting predicates. This accounts for *heights*, not copies. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic Compact
open Upper.Schematic.Formula (realize)

private def step (i : ℕ) := if i = 0 then 0 else i+1

/-- One plus the greatest depth of a predicate occurrence, or zero. -/
def offset : Formula → ℕ
  | .eq .. | .lt .. => 0
  | .atom _ => 1
  | .neg a | .all a | .ball _ a => step (offset a)
  | .imp a b => step (max (offset a) (offset b))

def fixed (a : Formula) := ht (realize seed a)

theorem height_formula (r : Pred2) (a : Formula) :
    ht (realize r a) = if offset a = 0 then fixed a
      else max (fixed a) (offset a - 1 + ht r.val) := by
  induction a with
  | eq | lt => rfl
  | atom t => simp [offset,fixed,realize,posAt,plug,ht_sub,seed,ht]
  | _ =>
    simp only [fixed,realize,ht,offset,step] at *
    split_ifs at * <;> omega

theorem offset_bound (a : Formula) : offset a ≤ mass a + 1 := by
  induction a <;> simp only [offset,step,mass] <;> (try split) <;> omega

private theorem fee (a : Formula) : fixed a + (offset a - 1) ≤ 2 * mass a := by
  have f : fixed a ≤ mass a := by simpa [seed,ht,fixed] using realize_ht seed a
  have o := offset_bound a
  omega

def tags : ℕ → Formula → List ℕ
  | 0, _ => []
  | k+1, a => fixed a :: (offset a - 1) :: (match a with
    | .neg b | .all b | .ball _ b => tags k b
    | .imp b c => tags k b ++ tags k c
    | _ => [])

theorem tags_cost (k : ℕ) (a : Formula) : (tags k a).sum ≤ 2*k*mass a := by
  induction k generalizing a with
  | zero => simp [tags]
  | succ k ih =>
    have h := fee a
    rw [Nat.mul_succ,Nat.add_mul]
    cases a with
    | eq | lt | atom =>
      simp only [tags,List.sum_cons,List.sum_nil]; omega
    | neg b | all b | ball _ b =>
      have := ih b
      simp only [tags,List.sum_cons,mass,Nat.mul_add,Nat.mul_one] at *; omega
    | imp b c =>
      have := ih b
      have := ih c
      simp only [tags,List.sum_cons,List.sum_append,mass,Nat.mul_add,Nat.mul_one] at *; omega

theorem marks_sub (k : ℕ) (a : Fm) (σ : ℕ → Tm) :
    marks k (a.subst σ) = marks k a := by
  induction k generalizing a σ with
  | zero => rfl
  | succ k ih =>
    cases a <;> simp only [Fm.subst,marks,ht,ht_sub,ih]

private theorem wider {k l : ℕ} (u : k ≤ l) (a : Fm) : marks k a ⊆ marks l a := by
  induction k generalizing l a with
  | zero => simp [marks]
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      have e := ih (show k ≤ l by omega)
      cases a <;> simp only [marks] <;> first
        | exact List.Subset.refl _
        | exact List.cons_subset_cons _ (e _)
        | apply List.cons_subset_cons
          intro i hi
          exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun h => e _ h) (fun h => e _ h))

theorem tags_visible {S : List ℕ} {r : Pred2}
    (body : marks 4 r.val ⊆ S) {k : ℕ} (hk : k ≤ 4) (a : Formula)
    (cover : ∀ i ∈ tags k a, i ∈ S ∧ i + ht r.val ∈ S) :
    visible S k (realize r a) := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    have root : ht (realize r a) ∈ S := by
      have f := (cover _ List.mem_cons_self).1
      have g := (cover _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
      rw [height_formula]
      split
      · exact f
      · rcases le_total (fixed a) (offset a - 1 + ht r.val) with h|h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
    have go := ih (show k ≤ 4 by omega)
    cases a with
    | atom t =>
      apply marks_ok
      simp only [realize,posAt,plug,marks_sub]
      exact fun _ h => body (wider hk _ h)
    | eq | lt => trivial
    | neg b | all b | ball _ b =>
      exact ⟨root,go b (fun i h => cover i (by simp [tags,h]))⟩
    | imp b c =>
      exact ⟨root,go b (fun i h => cover i (by simp [tags,h])),
        go c (fun i h => cover i (by simp [tags,h]))⟩

end MetaGrowth.Hardy.PA.PredicateRule
