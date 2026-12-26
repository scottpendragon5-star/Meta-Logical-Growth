import MetaGrowth.PAEntries

/-! # A bounded table for appending a common suffix to notation codes -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

def At (s a y : M) := entry s a y 0
def Graph (r n s : M) :=
  At s 1 r ∧
  (∀ a y, At s a y → a = 1 ∨ a < n) ∧
  (∀ a y z, At s a y → At s a z → y=z) ∧
  (∀ a, a < n → ∃ y, At s a y) ∧
  ∀ a y e t z, At s a y → node a e t → At s t z → node y e z

variable {n r s a b c e t x y z : M}

omit [IsStrictOrderedRing M] in
theorem graph_def (r : M) : Unary (fun n => ∃ s, Graph r n s) := by
  unfold Graph At node
  tabledef

theorem graph_one (r : M) : ∃ s, Graph r 0 s := by
  obtain ⟨s,hs⟩ := put 0 1 r 0
  have f (a y) : At s a y ↔ a = 1 ∧ y=r := by
    simp only [At,hs,and_true]
    exact or_iff_left (fun g => (nn a).not_gt (entry_bound g).1)
  refine ⟨s,(f _ _).mpr ⟨rfl,rfl⟩,fun a y h => .inl ((f a y).mp h).1,
    fun a y z k l => ((f a y).mp k).2.trans ((f a z).mp l).2.symm,
    fun a h => ((nn a).not_gt h).elim,?_⟩
  intro a y e t z h k _
  exact (not_nil k ((f a y).mp h).1).elim

theorem graph_next (g : Graph r n s) : ∃ u, Graph r (n+1) u := by
  obtain ⟨root,old,uniq,full,rule⟩ := g
  by_cases hn : n = 1
  · refine ⟨s,root,?_,uniq,?_,rule⟩
    · exact fun a y h => (old _ _ h).imp_right (fun l => l.trans (lt_add_one _))
    · intro a l
      rcases (lt_step.mp l).eq_or_lt with k|k
      · rw [k,hn]; exact ⟨r,root⟩
      · exact full a k
  have fresh (x) : ¬At s n x := fun k => (old _ _ k).elim hn (lt_irrefl _)
  have pick : ∃ y, ∀ e t z, node n e t → At s t z → node y e z := by
    by_cases h : ∃ e t, node n e t
    · obtain ⟨e,t,h⟩ := h
      have u : ∃ z, At s t z := by
        rcases (node_small h).2 with rfl|k
        · exact ⟨r,root⟩
        · exact full _ k
      obtain ⟨z,hz⟩ := u
      refine ⟨cons e z,fun f v w k hw => ?_⟩
      obtain ⟨rfl,rfl⟩ := unique h k
      rw [uniq _ _ _ hw hz]; exact cons_node _ _
    · exact ⟨0,fun e t _ k _ => (h ⟨e,t,k⟩).elim⟩
  obtain ⟨y,hy⟩ := pick
  obtain ⟨u,hu⟩ := put s n y 0
  have add (a z) : At u a z ↔ (a=n ∧ z=y) ∨ At s a z := by
    simp only [At,hu,and_true]
  refine ⟨u,(add _ _).mpr (.inr root),?_,?_,?_,?_⟩
  · intro a z k
    rcases (add a z).mp k with ⟨rfl,_⟩|h
    · exact .inr (lt_add_one _)
    · exact (old _ _ h).imp_right (fun l => l.trans (lt_add_one _))
  · intro a z w p q
    rcases (add _ _).mp p with ⟨k,rfl⟩|h <;>
      rcases (add _ _).mp q with ⟨l,rfl⟩|j
    · rfl
    · subst a; exact (fresh _ j).elim
    · subst a; exact (fresh _ h).elim
    · exact uniq _ _ _ h j
  · intro a k
    rcases (lt_step.mp k).eq_or_lt with l|l
    · exact ⟨y,(add _ _).mpr (.inl ⟨l,rfl⟩)⟩
    · obtain ⟨z,h⟩ := full _ l
      exact ⟨z,(add _ _).mpr (.inr h)⟩
  · intro a z e t w k p q
    have less : t ≠ n := by
      intro f; subst t
      have v := (node_small p).2.resolve_left hn
      rcases (add _ _).mp k with ⟨rfl,_⟩|h
      · exact lt_irrefl _ v
      · exact v.asymm ((old _ _ h).resolve_left (not_nil p))
    have prev := ((add _ _).mp q).resolve_left (fun f => less f.1)
    rcases (add _ _).mp k with ⟨rfl,rfl⟩|k
    · exact hy _ _ _ p prev
    · exact rule _ _ _ _ _ k p prev

theorem graph (r n : M) : ∃ s, Graph r n s :=
  induction (graph_def r) (graph_one r) (by rintro i ⟨s,g⟩; exact graph_next g) n

end
end MetaGrowth.Hardy.PA.Henkin
