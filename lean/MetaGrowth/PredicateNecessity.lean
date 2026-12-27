import MetaGrowth.PredicateSegments

/-! Necessary conditions for a linear-cost family of proofs in the
unrestricted calculus. All conclusions concern actual dependency segments,
with no hypothesis about a common interpretation family. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Fm

namespace Plan
variable {p : Lines} (w : Plan p)

def count (_ z : ℕ) := min z 1
def residual (E : Finset ℕ) (j z : ℕ) := if j ∈ E then 0 else z

theorem maximum (hl : 0 < p.L) {f : ℕ → ℕ → ℕ} (hf : ∀ i z, f i z ≤ z) :
    ∃ i x, w.Segment f i x ∧ ∀ j y, w.Segment f j y → y ≤ x := by
  classical
  let P := fun x => ∃ i, w.Segment f i x
  let x := Nat.findGreatest P (total p p.L)
  have e : P x := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from ⟨0,.start 0 hl⟩)
  obtain ⟨i,hi⟩ := e
  refine ⟨i,x,hi,fun j y hy => ?_⟩
  have := w.segment_cost hf hy
  exact Nat.le_findGreatest (by omega : y ≤ total p p.L) (show P y from ⟨j,hy⟩)

theorem bounded_route {k : ℕ} (cap : ∀ i x, w.Segment count i x → x ≤ k) :
    Nonempty (Route p k 0) := by
  obtain ⟨d,bd,u⟩ := w.potential cap
  apply w.route_of_edges bd (t := fun _ => 0) (fun _ => le_rfl)
  intro j hj a z e
  have := u j hj a z e
  unfold count at this
  omega

/-- The slots can exempt arbitrary rows fixed in advance. A decreasing
dependency segment crosses each such row at most once. -/
theorem residual_route (E : Finset ℕ) {s : ℕ}
    (cap : ∀ i x, w.Segment (residual E) i x → x ≤ s) :
    Nonempty (Route p E.card s) := by
  obtain ⟨t,bt,u⟩ := w.potential cap
  let d := fun j => (E.filter (j < ·)).card
  have bd : ∀ i, d i ≤ E.card := fun _ => Finset.card_le_card (Finset.filter_subset _ _)
  apply w.route_of_edges bd bt
  intro j hj a z e
  have ha := (Reason.edge_bound e).1
  have sub : E.filter (j < ·) ⊆ E.filter (a < ·) := by
    intro i hi
    obtain ⟨l,r⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨l,ha.trans r⟩
  have v := u j hj a z e
  by_cases b : j ∈ E
  · have strict : E.filter (j < ·) ⊂ E.filter (a < ·) := by
      refine ⟨sub,fun h => ?_⟩
      exact (Nat.lt_irrefl j) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨b,ha⟩))).2
    exact .inl ⟨Finset.card_lt_card strict,by simpa [residual,b] using v⟩
  · exact .inr ⟨Finset.card_le_card sub,by simpa [residual,b] using v⟩

variable {δ : Fm} {n A : ℕ} (hn : 32 ≤ n) (hb : δ.isB) (hl : 0 < p.L)
  (he : p.line (p.L-1) = Formula.embed (exs δ))
  (hw : ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z)

include w hn hb hl he hw in
theorem bounded_lower {k : ℕ} (cap : ∀ i x, w.Segment count i x → x ≤ k) :
    n^exponent k < (scale k)^exponent k * (total p p.L)^(exponent k-1) := by
  obtain ⟨r⟩ := w.bounded_route cap
  simpa only [Nat.zero_add,mul_one] using r.path_lower hn hb hl he hw

include w hn hb hl he hw in
theorem nesting_required (budget : total p p.L ≤ A*n) (k : ℕ)
    (large : (scale k)^exponent k * A^(exponent k-1) ≤ n) :
    ∃ j x, w.Segment count j x ∧ k < x := by
  by_contra! bad
  obtain ⟨r⟩ := w.bounded_route (k := k) (by
    intro i x h
    by_contra! b
    exact (bad i x h).not_gt b)
  have := r.linear_obstruction hn hb hl he hw budget
  omega

include w hn hb hl he hw in
theorem residual_required (budget : total p p.L ≤ A*n) (E : Finset ℕ) :
    ∃ i s, w.Segment (residual E) i s ∧
      n < (scale E.card)^exponent E.card * A^(exponent E.card-1) * (s+1) := by
  obtain ⟨i,s,h,cap⟩ := w.maximum hl (f := residual E) (by
    intro j z; unfold residual; split <;> omega)
  obtain ⟨r⟩ := w.residual_route E cap
  exact ⟨i,s,h,r.linear_obstruction hn hb hl he hw budget⟩

end Plan

/-- The seven-line example defeating a common family needs only one
unit of accumulated depth and no individually counted slots. -/
theorem Negation.local_route : Nonempty (Route Negation.proof 0 1) := by
  let p := Negation.proof
  let P := Formula.atom (.var 0)
  let b := fun j => if j = 5 then Formula.neg P else
    if j = 6 then Formula.eq .zero .zero else p.line j
  let t := fun j : ℕ => if j < 5 then 1 else 0
  refine ⟨fun _ => 0,t,b,fun j _ => ⟨le_rfl,by unfold t; split <;> omega⟩,?_⟩
  intro i hi
  change i < 7 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨le_rfl,.inl (.logical (.a1 P (.imp P P)))⟩
  · exact ⟨le_rfl,.inl (.logical (.a1 P P))⟩
  · exact ⟨le_rfl,.inl (.logical (.a2 P (.imp P P) P))⟩
  · exact ⟨le_rfl,.inr (.inl ⟨0,by decide,2,by decide,rfl,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩)⟩
  · exact ⟨le_rfl,.inr (.inl ⟨1,by decide,3,by decide,rfl,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩)⟩
  · exact ⟨by unfold b p P; decide,.inr (.inr (.inr (.inr
      ⟨4,by decide,rfl,.inr (.inr ⟨le_rfl,le_rfl⟩)⟩)))⟩
  · exact ⟨by unfold b p P; decide,.inr (.inr (.inr (.inr ⟨5,by decide,rfl,.inl rfl⟩)))⟩

end MetaGrowth.Hardy.PA.PredicateRule
