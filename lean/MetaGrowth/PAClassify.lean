import MetaGrowth.PAPath

/-! # Classification via two definable inductions -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

open Upper.Routes Upper.Routes.Base Upper.Segments Upper.Peak Build

omit [IsStrictOrderedRing M] [Peano M] in
theorem box_iff (b d w : M) :
    Box b d w ↔ read (box (v 0) (v 1) (v 2)) b d w := by
  simp only [read,box,Box,hand,copies_sem,steps_sem,runs_sem,v,value,push]

theorem can_iff (f : Fact M) :
    Can f ↔ ∃ b d w, Box b d w ∧ Contains b d w f := by
  constructor
  · intro h
    obtain ⟨b,d,w,_,_,_,k,g⟩ := h.pack 0
    exact ⟨b,d,w,k,g⟩
  · rintro ⟨b,d,w,k,g,h⟩; exact k.can _ g h

def Repeated (e b j : M) := ∃ y, Dom y ∧ Chain e b y j ∧ Can (.copy e j b y)
def Descent (x n : M) := Dom n → n ≠ 1 → ∃ y, Dom y ∧ Below y n ∧ Can (.pred n x y)

scoped macro "guarddef_step" : tactic => `(tactic|
  (first | apply Def.read | tabledef_step))

scoped macro "guarddef" : tactic => `(tactic| (repeat' guarddef_step))

set_option maxHeartbeats 1200000 in
theorem repeated_def (e b : M) : Unary (Repeated e b) := by
  unfold Repeated
  simp only [Dom,Chain,node,can_iff,box_iff,Contains,Fact.small,Fact.idx]
  guarddef

set_option maxHeartbeats 1200000 in
theorem descent_def (x : M) : Unary (Descent x) := by
  unfold Descent
  simp only [Dom,Below,can_iff,box_iff,Contains,Fact.small,Fact.idx]
  guarddef

variable {a n y t z e u b c j x : M}

theorem repeated (de : Dom e) (db : Dom b) (j : M) : Repeated e b j := by
  apply induction (repeated_def e b) _ _ j
  · exact ⟨b,db,first_chain e b,copy_zero _ _⟩
  · rintro i ⟨y,d,h,k⟩
    have f := cons_node e y
    exact ⟨_,dom_node f de d,chain_more h f,copy_more k f⟩

theorem step_tail (f : node n 1 b) (x : M) : Can (.pred n x b) := by
  apply (Cert.empty M).insert _ (max 1 b)
  intro B h _ _ _
  exact ⟨1,(max_lt_iff.mp h).1,b,(max_lt_iff.mp h).2,f,.inl ⟨rfl,rfl⟩⟩

theorem step_copies (f : node n a b) (k : node a 1 t)
    (h : Can (.copy t (x+1) b c)) : Can (.pred n x c) := by
  obtain ⟨s,g⟩ := h
  apply s.insert _ (max a (max b (max t (x+1))))
  intro B l d w ok
  simp only [max_lt_iff] at l
  exact ⟨a,l.1,b,l.2.1,f,.inr (.inl ⟨t,l.2.2.1,k,l.2.2.2,ok _ g⟩)⟩

theorem step_nested (f : node n a b) (k : node a e t) (ne : e ≠ 1)
    (h : Can (.pred a x c)) : Can (.pred n x (cons c b)) := by
  obtain ⟨s,g⟩ := h
  apply s.insert _ (max a (max b (max e (max t c))))
  intro B l d w ok
  simp only [max_lt_iff] at l
  exact ⟨a,l.1,b,l.2.1,f,.inr (.inr ⟨e,l.2.2.1,t,l.2.2.2.1,c,l.2.2.2.2,
    k,ne,ok _ g,cons_node _ _⟩)⟩

/-- No induction on the ordinal order. Recursive step requests have
a strictly smaller numerical head code, except for the empty head
which is treated directly. -/
theorem descent (x n : M) : Descent x n := by
  apply strong (descent_def x) _ n
  intro m ih dm ne
  obtain ⟨a,b,f,da,db⟩ := split_dom dm ne
  by_cases ha : a=1
  · subst a
    exact ⟨b,db,tail_below f db,step_tail f x⟩
  obtain ⟨e,t,k,_,dt⟩ := split_dom da ha
  by_cases he : e=1
  · subst e
    obtain ⟨y,dy,ch,g⟩ := repeated dt db (x+1)
    exact ⟨y,dy,chain_below f (tail_below k dt) ch dy,step_copies f k g⟩
  obtain ⟨c,dc,l,p⟩ := ih a ((node_small f).1.resolve_left ha) da ha
  have r := cons_node c b
  have dy := dom_node r dc db
  exact ⟨_,dy,chain_below f l (chain_more (first_chain c b) r) dy,step_nested f k he p⟩

theorem classify (a : M) (ha : Dom a) :
    a = 1 ∨ (∃ t, node a 1 t ∧ Below t a) ∨
      ∀ x, ∃ y, Below y a ∧ Stepped a x y := by
  by_cases h : a=1
  · exact .inl h
  obtain ⟨e,t,k,_,dt⟩ := split_dom ha h
  by_cases he : e=1
  · subst e; exact .inr (.inl ⟨t,k,tail_below k dt⟩)
  right; right
  intro x
  obtain ⟨y,_,l,p⟩ := descent x a ha h
  exact ⟨y,l,e,t,k,he,p⟩

theorem classify_pa : arithmetic (splitCases Lg) := by
  apply proof
  intro A _ _ _ _ ρ
  simp only [splitCases,successor,limit,stepAt,succAt,sat_both,sat_either,sat_some,
    Form.arr,Form.univ,D,E,L,fixed,hplug,node_read,Holds,value,v,push,step_iff]
  exact classify (ρ 0)

end
end MetaGrowth.Hardy.PA.Henkin
