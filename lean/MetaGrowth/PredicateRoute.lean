import MetaGrowth.DepthBands

/-! Two backward budgets for unrestricted predicate substitution.
A positive depth increment can consume either one slot or its value
in the second budget. A replacement without P resets both budgets. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic
open Upper.Schematic.Formula (realize)

def Pass (d t : ℕ → ℕ) (j a : ℕ) := d j ≤ d a ∧ t j ≤ t a

def Charge (d t : ℕ → ℕ) (j a : ℕ) (b : Formula) :=
  offset b = 0 ∨ (d j + 1 ≤ d a ∧ t j ≤ t a) ∨
    (d j ≤ d a ∧ t j + (offset b - 1) ≤ t a)

/-- Ordinary edges propagate both budgets. A vacuous replacement
can be handled as a copy without paying for an unwritten body. -/
def Routed (p : Lines) (d t : ℕ → ℕ) (j : ℕ) (b : Formula) :=
  mass b ≤ mass (p.line j) ∧
  (Start (p.line j) ∨
    (∃ a < j, ∃ u < j, p.line u = Formula.imp (p.line a) (p.line j) ∧
      Pass d t j a ∧ Pass d t j u) ∨
    (∃ a < j, p.line j = Formula.all (p.line a) ∧ Pass d t j a) ∨
    (∃ a < j, p.line j = p.line a ∧ Pass d t j a) ∨
    (∃ a < j, p.line j = replace b (p.line a) ∧ Charge d t j a b))

structure Route (p : Lines) (k s : ℕ) where
  d : ℕ → ℕ
  t : ℕ → ℕ
  body : ℕ → Formula
  bounds : ∀ j < p.L, d j ≤ k ∧ t j ≤ s
  ok : ∀ j < p.L, Routed p d t j (body j)

/-- Every proof admits a route. A line-count bound is a fallback,
independent of any choices of justifications in the proof. -/
theorem route_exists (p : Lines) : Nonempty (Route p p.L 0) := by
  let d := fun j => p.L - (j+1)
  let t := fun _ : ℕ => 0
  have h (j : ℕ) : ∃ b, j < p.L → Routed p d t j b := by
    by_cases hj : j < p.L
    · have pass (i : ℕ) (hi : i < j) : Pass d t j i := ⟨by unfold d; omega,le_rfl⟩
      rcases p.valid j hj with u|⟨a,ha,v,hv,e⟩|⟨a,ha,e⟩|⟨a,ha,b,e⟩
      · exact ⟨p.line j,fun _ => ⟨le_rfl,.inl u⟩⟩
      · exact ⟨p.line j,fun _ => ⟨le_rfl,.inr (.inl ⟨a,ha,v,hv,e,pass a ha,pass v hv⟩)⟩⟩
      · exact ⟨p.line j,fun _ => ⟨le_rfl,.inr (.inr (.inl ⟨a,ha,e,pass a ha⟩))⟩⟩
      rcases body_paid b (p.line a) with v|v
      · exact ⟨p.line j,fun _ => ⟨le_rfl,.inr (.inr (.inr (.inl ⟨a,ha,e.trans v,pass a ha⟩)))⟩⟩
      · rw [← e] at v
        exact ⟨b,fun _ => ⟨v,.inr (.inr (.inr (.inr
          ⟨a,ha,e,.inr (.inl ⟨by unfold d; omega,le_rfl⟩)⟩)))⟩⟩
    · exact ⟨p.line j,fun v => absurd v hj⟩
  choose b v using h
  exact ⟨d,t,b,fun _ _ => ⟨Nat.sub_le _ _,le_rfl⟩,v⟩

namespace Route
variable {p : Lines} {k s : ℕ} (w : Route p k s)

def labels (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => tags 4 (p.line i) ++ tags 4 (w.body i)

theorem labels_cost (n : ℕ) (hn : n ≤ p.L) : (w.labels n).sum ≤ 16*total p n := by
  induction n with
  | zero => simp [labels]
  | succ n ih =>
    have f := ih (by omega)
    have a := tags_cost 4 (p.line n)
    have b := tags_cost 4 (w.body n)
    have u := (w.ok n hn).1
    simp only [labels,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.sum_append,total_succ] at *
    omega

theorem included {j : ℕ} (hj : j < p.L) :
    tags 4 (p.line j) ⊆ w.labels p.L ∧ tags 4 (w.body j) ⊆ w.labels p.L :=
  ⟨fun {_} h => List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_append.mpr (.inl h)⟩,
   fun {_} h => List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,List.mem_append.mpr (.inr h)⟩⟩

/-- The carrier at line j may depend on j and need not be enumerated.
Total already spent on a backward path also bounds the size exponent. -/
def Allowed (S : List ℕ) (j : ℕ) (r : Pred2) :=
  Band (w.labels p.L) (w.d j + 1) (w.t j) (ht r.val) ∧
  marks 4 r.val ⊆ S ∧
  ∃ e, Fits r e ∧ total p (j+1) + e ≤ total p p.L + 2

theorem start (S : List ℕ) (j : ℕ) (hj : j < p.L) : w.Allowed S j seed :=
  ⟨Band.zero _ _ _,by simp [seed,marks],2,by constructor <;> decide,
    Nat.add_le_add_right (total_mono p (show j+1 ≤ p.L from hj)) _⟩

theorem prior {S : List ℕ} {j a : ℕ} {r : Pred2} (ha : a < j)
    (v : w.Allowed S j r) (u : Pass w.d w.t j a) : w.Allowed S a r := by
  obtain ⟨e,f,g⟩ := v.2.2
  exact ⟨v.1.mono (Nat.succ_le_succ u.1) u.2,v.2.1,e,f,
    (Nat.add_le_add_right (total_mono p (show a+1 ≤ j+1 by omega)) _).trans g⟩

theorem size {S : List ℕ} {j : ℕ} {r : Pred2} (v : w.Allowed S j r) :
    (realize r (p.line j)).size ≤ 2^(total p p.L+2) := by
  obtain ⟨e,f,g⟩ := v.2.2
  rw [total_succ] at g
  exact (expand f _).1.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem move_height {S : List ℕ} {j a : ℕ} {r : Pred2} (hj : j < p.L)
    (v : w.Allowed S j r) (u : Charge w.d w.t j a (w.body j)) :
    Band (w.labels p.L) (w.d a+1) (w.t a) (ht (realize r (w.body j))) := by
  have b := (w.included hj).2
  have f : fixed (w.body j) ∈ w.labels p.L := b List.mem_cons_self
  have g : offset (w.body j) - 1 ∈ w.labels p.L :=
    b (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [height_formula]
  split
  · exact Band.single f (by omega)
  · rename_i h
    rcases le_total (offset (w.body j) - 1 + ht r.val) (fixed (w.body j)) with le|le
    · rw [max_eq_left le]
      exact Band.single f (by omega)
    rw [max_eq_right le]
    rcases u with z|⟨x,y⟩|⟨x,y⟩
    · contradiction
    · exact (v.1.push g).mono (by omega) y
    · exact (v.1.shift _).mono (by omega) y

end Route
end MetaGrowth.Hardy.PA.PredicateRule
