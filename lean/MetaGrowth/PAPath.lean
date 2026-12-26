import MetaGrowth.PAGuards

/-! # Growing finite predecessor certificates in PA models -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

open Upper.Routes Upper.Routes.Base Upper.Segments Upper.Peak Build
variable {a n y t z e u v b c j s : M}

omit [IsStrictOrderedRing M] [Peano M] in
theorem valid_mono (inc : ∀ x i, entry u x i 0 → entry v x i 0) (h : Accept u y n) :
    Accept v y n := by
  have lo {x i} (m : Low u x i) : Low v x i :=
    ⟨m.1,m.2.1,fun k => inc _ _ (m.2.2 k)⟩
  intro a b k
  rcases h _ _ k with p|⟨s,g,f,r,w⟩
  · exact .inl p
  refine .inr ⟨s,g,?_,?_,w⟩
  · intro i z h
    obtain ⟨x,c,m,l⟩ := f i z h
    exact ⟨x,c,lo m,l⟩
  · intro i z h
    obtain ⟨x,c,m,l⟩ := r i z h
    exact ⟨x,c,lo m,l⟩

theorem add_edge (ok : Valid u) (h : Accept u y n)
    (ne : n ≠ 1) (hz : n=0 → 1=y) : Below y n := by
  obtain ⟨v,k⟩ := put u y n 0
  have inc : ∀ x i, entry u x i 0 → entry v x i 0 := fun x i m => (k _ _ _).mpr (.inr m)
  apply (below_iff _ _).mpr
  refine ⟨ne,hz,fun _ => ⟨v,(check_iff v).mpr ?_,(k _ _ _).mpr (.inl ⟨rfl,rfl,rfl⟩)⟩⟩
  intro x i m
  apply valid_mono inc
  rcases (k _ _ _).mp m with ⟨rfl,rfl,_⟩|l
  · exact h
  · exact (check_iff u).mp ok x i l

theorem valid_empty : Valid (0:M) :=
  (check_iff _).mpr (fun x _ h => ((nn x).not_gt (entry_bound h).1).elim)

theorem tail_below (h : node n 1 b) (d : Dom b) : Below b n := by
  apply add_edge valid_empty _ (not_nil h) (fun k => (node_zero (k ▸ h)).2.symm)
  intro a c g
  obtain ⟨rfl,rfl⟩ := unique h g
  exact .inl ⟨d,rfl⟩

def Chain (e b y j : M) := ∃ s,
  entry s y j 0 ∧ (∀ z, entry s z 0 0 → z = b) ∧
  (∀ i z, entry s z (i+1) 0 → ∃ c, entry s c i 0 ∧ node z e c) ∧
  (∀ z i, ¬entry s z i 1)

theorem first_chain (e b : M) : Chain e b b 0 := by
  obtain ⟨s,k⟩ := put 0 b 0 0
  have h (a i j) : entry s a i j ↔ a=b ∧ i=0 ∧ j=0 :=
    (k _ _ _).trans (or_iff_left (fun g => (nn a).not_gt (entry_bound g).1))
  refine ⟨s,(h _ _ _).mpr ⟨rfl,rfl,rfl⟩,fun z g => ((h _ _ _).mp g).1,?_,?_⟩
  · intro i z g
    exact (((nn i).trans_lt (lt_add_one _)).ne' ((h _ _ _).mp g).2.1).elim
  · exact fun z i g => one_ne_zero ((h _ _ _).mp g).2.2

theorem chain_more (p : Chain e b y j) (k : node z e y) : Chain e b z (j+1) := by
  obtain ⟨s,endpt,ini,next,clean⟩ := p
  obtain ⟨u,h⟩ := put s z (j+1) 0
  refine ⟨u,(h _ _ _).mpr (.inl ⟨rfl,rfl,rfl⟩),?_,?_,?_⟩
  · intro a g
    exact ini _ (((h _ _ _).mp g).resolve_left
      (fun f => ((nn j).trans_lt (lt_add_one _)).ne f.2.1))
  · intro i a g
    rcases (h _ _ _).mp g with ⟨rfl,q,_⟩|l
    · obtain rfl := add_right_cancel q
      exact ⟨y,(h _ _ _).mpr (.inr endpt),k⟩
    obtain ⟨c,r,m⟩ := next _ _ l
    exact ⟨c,(h _ _ _).mpr (.inr r),m⟩
  · exact fun a i g => clean a i (((h _ _ _).mp g).resolve_left (fun f => one_ne_zero f.2.2))

theorem follow (lo : Low u e a) (ch : Chain e b y j) (d : Dom y) :
    ∃ s, Path u s y b a := by
  obtain ⟨s,endpt,ini,next,clean⟩ := ch
  obtain ⟨v,h⟩ := put s y (j+1) 1
  have cut (z i) : entry v z i 0 ↔ entry s z i 0 :=
    (h _ _ _).trans (or_iff_right (fun f => zero_ne_one f.2.2))
  have pt (z i) : entry v z i 1 ↔ z=y ∧ i=j+1 := by
    rw [h,or_iff_left (clean _ _),eq_self,and_true]
  refine ⟨v,⟨fun c k => ini _ ((cut _ _).mp k),?_⟩,?_,?_,j+1,(pt _ _).mpr ⟨rfl,rfl⟩⟩
  · exact fun z k => ((nn j).trans_lt (lt_add_one _)).ne ((pt _ _).mp k).2
  · intro i z k
    obtain ⟨c,r,m⟩ := next _ _ ((cut _ _).mp k)
    exact ⟨e,c,lo,(cut _ _).mpr r,m⟩
  · intro i z k
    obtain ⟨rfl,q⟩ := (pt _ _).mp k
    obtain rfl := add_right_cancel q
    exact ⟨e,z,lo,(cut _ _).mpr endpt,d,rfl⟩

theorem chain_below (h : node n a b) (l : Below e a)
    (ch : Chain e b y j) (d : Dom y) : Below y n := by
  obtain ⟨ne,h0,r⟩ := (below_iff _ _).mp l
  have f : ∃ u, Valid u ∧ Low u e a := by
    by_cases k : a=0
    · exact ⟨0,valid_empty,ne,h0,fun p => (p k).elim⟩
    obtain ⟨u,v,g⟩ := r k
    exact ⟨u,v,ne,h0,fun _ => g⟩
  obtain ⟨u,v,k⟩ := f
  apply add_edge v _ (not_nil h) (fun q => (ne (node_zero (q ▸ h)).1).elim)
  intro x z i
  obtain ⟨rfl,rfl⟩ := unique h i
  exact .inr (follow k ch d)

end
end MetaGrowth.Hardy.PA.Henkin
