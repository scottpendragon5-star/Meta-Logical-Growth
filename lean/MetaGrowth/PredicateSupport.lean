import MetaGrowth.DepthSums
import MetaGrowth.PredicateMarks

/-! A common trimming for a family of interpretations. For arithmetic
substitutions only the bodies actually needed by a proof are charged. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic
open Upper.Schematic.Formula (realize realize_embed)

/-- Backwards lookup either preserves the current interpretation or
switches to a stored interpretation. -/
def Lookup (p : Lines) (j : ℕ) (rs : List Pred2) : Prop :=
  Start (p.line j) ∨
    (∃ u < j, ∃ v < j, p.line v = Formula.imp (p.line u) (p.line j)) ∨
    (∃ u < j, p.line j = Formula.all (p.line u)) ∨
    (∃ u < j, ∀ r ∈ rs, ∃ q ∈ rs, realize r (p.line j) = realize q (p.line u))

def Closed (p : Lines) (rs : List Pred2) : Prop :=
  seed ∈ rs ∧ ∀ j < p.L, Lookup p j rs

theorem library_support {bs : List Fm} {p : Lines} (h : Library bs p) :
    ∃ rs, Closed p rs ∧ weight rs ≤ total p p.L + 3 := by
  suffices ∀ k ≤ p.L, ∃ rs : List Pred2, weight rs ≤ total p k + 3 ∧ seed ∈ rs ∧
      ∀ ts : List Pred2, rs ⊆ ts → ∀ j < k, Lookup p j ts by
    obtain ⟨rs,w,e,g⟩ := this _ le_rfl
    exact ⟨rs,⟨e,g rs (List.Subset.refl _)⟩,w⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨[seed],by simp [total,weight,seed,Fm.size,Tm.size],
      List.mem_cons_self,by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨rs,w,e,g⟩ := ih (by omega)
    have extend : ∃ us : List Pred2, rs ⊆ us ∧ weight us ≤ weight rs + mass (p.line k) ∧
        ∀ ts : List Pred2, us ⊆ ts → Lookup p k ts := by
      rcases h k hk with a|a|a|⟨i,hi,b,_,eq⟩
      · exact ⟨rs,List.Subset.refl _,Nat.le_add_right _ _,fun _ _ => .inl a⟩
      · exact ⟨rs,List.Subset.refl _,Nat.le_add_right _ _,fun _ _ => .inr (.inl a)⟩
      · exact ⟨rs,List.Subset.refl _,Nat.le_add_right _ _,fun _ _ => .inr (.inr (.inl a))⟩
      rcases body_paid (Formula.embed b) (p.line i) with v|v
      · exact ⟨rs,List.Subset.refl _,Nat.le_add_right _ _,fun _ _ =>
          .inr (.inr (.inr ⟨i,hi,fun r hr => ⟨r,hr,by rw [eq,v]⟩⟩))⟩
      · refine ⟨unary b :: rs,List.subset_cons_of_subset _ (List.Subset.refl _),?_,?_⟩
        · rw [← eq,mass_embed] at v
          have u : ∀ i, (args (.var 0) i).size = 1 := by
            intro i; match i with
            | 0 | 1 | 2 | _+3 => rfl
          simp only [weight,List.map_cons,List.sum_cons,unary,ren_size _ _ u]
          omega
        · intro ts sub
          exact .inr (.inr (.inr ⟨i,hi,fun r _ =>
            ⟨_,sub List.mem_cons_self,by rw [eq,replace_ok,realize_embed]⟩⟩))
    obtain ⟨us,s,u,d⟩ := extend
    refine ⟨us,by rw [total_succ]; omega,s e,?_⟩
    intro ts sub j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with v|rfl
    · exact g ts (fun {_} h => sub (s h)) j v
    · exact d ts sub

private def labels (p : Lines) (k : ℕ) :=
  (List.range k).flatMap fun i => tags 4 (p.line i)

private def values (rs : List Pred2) :=
  rs.flatMap fun r => ht r.val :: marks 4 r.val

private theorem labels_cost (p : Lines) (k : ℕ) : (labels p k).sum ≤ 8*total p k := by
  induction k with
  | zero => simp [labels]
  | succ k ih =>
    have h := tags_cost 4 (p.line k)
    simp only [labels,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.sum_append,total_succ] at *
    omega

private theorem values_cost (rs : List Pred2) : (values rs).sum ≤ 5*weight rs := by
  induction rs with
  | nil => simp [values,weight]
  | cons r rs ih =>
    have := ht_size r.val
    have := marks_weight r.val 4
    simp only [values,weight,List.flatMap_cons,List.sum_append,List.sum_cons,List.map_cons] at *
    omega

theorem common_cover {p : Lines} {rs : List Pred2} {m : ℕ} (hm : 1 ≤ m)
    (hc : total p p.L ≤ m^4) (hw : weight rs ≤ 6*m^4) :
    ∃ S : Finset ℕ, S.card ≤ 73*m^3 ∧ (∀ i ≤ 6, i ∈ S.toList) ∧
      ∀ j < p.L, ∀ r ∈ rs, visible S.toList 4 (realize r (p.line j)) := by
  let l := 0 :: (labels p p.L ++ values rs)
  have h : l.sum ≤ 38*m^4 := by
    have := labels_cost p p.L
    have := values_cost rs
    simp only [l,List.sum_cons,List.sum_append]; omega
  obtain ⟨S,s,b,c⟩ := sum_cover _ hm h
  refine ⟨S,s,fun i hi => Finset.mem_toList.mpr (b i hi),?_⟩
  intro j hj r hr
  have incl (i : ℕ) (hi : i ∈ ht r.val :: marks 4 r.val) : i ∈ l :=
    List.mem_cons_of_mem _ (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,hr,hi⟩)))
  have single (i : ℕ) (hi : i ∈ l) : i ∈ S.toList :=
    Finset.mem_toList.mpr (by simpa using c i hi 0 List.mem_cons_self)
  apply tags_visible (r := r) _ le_rfl
  · intro i hi
    have w : i ∈ l := List.mem_cons_of_mem _ (List.mem_append.mpr
      (.inl (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hi⟩)))
    exact ⟨single i w,Finset.mem_toList.mpr (c i w _ (incl _ List.mem_cons_self))⟩
  · intro i hi
    exact single _ (incl i (List.mem_cons_of_mem _ hi))

end MetaGrowth.Hardy.PA.PredicateRule
