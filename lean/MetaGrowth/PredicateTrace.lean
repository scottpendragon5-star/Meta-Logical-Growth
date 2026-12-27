import MetaGrowth.PredicateReach

/-! Preserve the list of positive increments on a *single* segment,
omitting any prescribed rows. Each omitted row contributes at most once. -/
namespace MetaGrowth.Hardy.PA.PredicateRule.Plan
open Finset

variable {p : Lines} (w : Plan p) (E : Finset ℕ)

inductive Trace (w : Plan p) (E : Finset ℕ) : ℕ → List ℕ → Prop
  | start (j : ℕ) (hj : j < p.L) : Trace w E j []
  | step {j a z : ℕ} {l : List ℕ} (hj : j < p.L) (e : (w j hj).Edge a z)
      (h : Trace w E j l) : Trace w E a (if z = 0 ∨ j ∈ E then l else z::l)

theorem split_segment {i y : ℕ} (h : w.Segment depth i y) :
    ∃ l, w.Trace E i l ∧ l ⊆ w.labels p.L ∧
      ∃ F : Finset ℕ, F ⊆ E ∧ (∀ a ∈ F, i < a) ∧ y = l.sum + ∑ a ∈ F, w.shift a := by
  induction h with
  | start j hj => exact ⟨[],.start _ hj,by simp,∅,by simp,by simp,by simp⟩
  | @step j a x z hj e _ ih =>
    obtain ⟨l,u,sub,F,v,b,eq⟩ := ih
    have ha := (Reason.edge_bound e).1
    have up (i : ℕ) (hi : i ∈ F) := ha.trans (b i hi)
    have next := Trace.step hj e u
    unfold depth
    by_cases hz : z = 0
    · rw [ite_eq_left (.inl hz)] at next
      exact ⟨_,next,sub,F,v,up,by omega⟩
    have shiftEq := Reason.increment e hz
    by_cases g : j ∈ E
    · rw [ite_eq_left (.inr g)] at next
      have fresh : j ∉ F := fun h => (Nat.lt_irrefl j) (b j h)
      refine ⟨_,next,sub,insert j F,insert_subset g v,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact ha
        · exact up i hi
      · have h : z = w.shift j := by rw [shift,entry,dite_eq_left hj]; exact shiftEq
        rw [sum_insert fresh]; omega
    · rw [ite_eq_right (not_or.mpr ⟨hz,g⟩)] at next
      have mem : z ∈ w.labels p.L := by
        rw [shiftEq]
        exact (w.included hj).2 (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨_,next,List.cons_subset.mpr ⟨mem,sub⟩,F,v,up,by rw [List.sum_cons]; omega⟩

/-- A cover for a disjunction: short in number OR small in cumulative
depth. This permits proving both lower bounds on the same segment. -/
theorem trace_cover {k s : ℕ} (bad : ∀ i l, w.Trace E i l → l.length ≤ k ∨ l.sum ≤ s)
    {B C : Finset ℕ}
    (b : ∀ y, Band (w.labels p.L) (k+2) 0 y → y ∈ B)
    (c : ∀ y, Band (w.labels p.L) 2 s y → y ∈ C) :
    ∃ U : Finset ℕ, U.card ≤ 2^E.card*(B.card+C.card) ∧ w.ExactCover U.toList := by
  let f := fun z : Finset ℕ × ℕ => z.2 + ∑ i ∈ z.1, w.shift i
  refine ⟨(E.powerset ×ˢ (B ∪ C)).image f,?_,?_⟩
  · refine card_image_le.trans ?_
    rw [card_product,card_powerset]
    exact Nat.mul_le_mul_left _ (card_union_le _ _)
  · intro i y u x hx z hz
    obtain ⟨l,h,sub,F,v,_,e⟩ := w.split_segment E u
    have m : x+z+l.sum ∈ B ∪ C := by
      rcases bad i l h with a|a
      · refine mem_union_left _ (b _ ⟨x::z::l,?_,?_,0,le_rfl,?_⟩)
        · exact List.cons_subset.mpr ⟨hx,List.cons_subset.mpr ⟨hz,sub⟩⟩
        · simp only [List.length_cons]; omega
        · simp only [List.sum_cons]; omega
      · exact mem_union_right _ (c _ ⟨[x,z],by simp [hx,hz],le_rfl,l.sum,a,by simp⟩)
    refine mem_toList.mpr (mem_image.mpr ⟨(F,_),mem_product.mpr ⟨mem_powerset.mpr v,m⟩,?_⟩)
    simp only [f]; omega

end MetaGrowth.Hardy.PA.PredicateRule.Plan
