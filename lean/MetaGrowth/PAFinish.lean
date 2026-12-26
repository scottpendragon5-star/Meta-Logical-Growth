import MetaGrowth.PAUnpack

/-! # Lifting successor and limit computations in PA -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

open Upper.Routes Upper.Routes.Base Upper.Segments Upper.Peak Build
variable {a t x e c y r i : M}

def cons (e t : M) := 2*key e t+3
omit [IsStrictOrderedRing M] [Peano M] in
theorem cons_node (e t : M) : node (cons e t) e t := .inr (.inr rfl)

theorem no_cell (h : node (1:M) e t) : False := by
  have two : (1:M) < 2 := one_lt_two
  have three : (1:M) < 3 := by norm_num
  rcases h with ⟨k,_⟩|⟨_,k,_⟩|k
  · exact one_ne_zero k
  · exact (two.trans_le (le_plus' e 2)).ne k
  · exact (three.trans_le (le_plus' _ 3)).ne k

theorem not_nil (h : node a e t) : a ≠ 1 := fun k => no_cell (k ▸ h)

theorem eval_of_run (h : Run a x) :
    ∃ c y, node c a 1 ∧ Can (.eval c x y) := by
  obtain ⟨y,w,b,_,d,_,c,hc,hx,hy,k,g,u⟩ := h
  exact ⟨c,y,k,Box.can u (.eval c x y) ⟨hc,hx,hy⟩ g⟩

theorem pred_succ (k : node a 1 t) (h : Can (.copy t (x+1) 1 c)) :
    Can (.pred (cons a 1) x c) := by
  obtain ⟨s,g⟩ := h
  apply s.insert _ (max a (max 1 (max t (x+1))))
  intro b hb d w u
  simp only [max_lt_iff] at hb
  exact ⟨a,hb.1,1,hb.2.1,cons_node _ _,.inr (.inl
    ⟨t,hb.2.2.1,k,hb.2.2.2,u _ g⟩)⟩

theorem pred_limit (k : node a e t) (ne : e ≠ 1)
    (h : Can (.pred a x c)) (n : node r c 1) : Can (.pred (cons a 1) x r) := by
  obtain ⟨s,g⟩ := h
  apply s.insert _ (max a (max 1 (max e (max t c))))
  intro b hb d w u
  simp only [max_lt_iff] at hb
  exact ⟨a,hb.1,1,hb.2.1,cons_node _ _,.inr (.inr
    ⟨e,hb.2.2.1,t,hb.2.2.2.1,c,hb.2.2.2.2,k,ne,u _ g,n⟩)⟩

def Copied (t x i : M) := ∃ c y, Can (.copy t i 1 c) ∧ Can (.eval c x y)
def Stepped (a x c : M) := ∃ e t, node a e t ∧ e ≠ 1 ∧ Can (.pred a x c)

theorem copies_iff (t x i : M) : read copiesRun t x i ↔ Copied t x i := by
  simp only [read,copiesRun,inside,List.foldr,box,hex,hand,row_sem,copies_sem,steps_sem,
    runs_sem,Holds,value,push,v,one_add_one_eq_two]
  constructor
  · rintro ⟨b,d,w,c,y,ht,hx,hi,hy,hc,ho,j,k,g⟩
    exact ⟨c,y,Box.can g (.copy t i 1 c) ⟨ht,hi,ho,hc⟩ j,
      Box.can g (.eval c x y) ⟨hc,hx,hy⟩ k⟩
  · rintro ⟨c,y,⟨s,j⟩,⟨u,k⟩⟩
    let z := s.merge u
    obtain ⟨d,w,_,_,g,ok⟩ := z.pack _ (lt_add_one z.cap)
    obtain ⟨⟨ht,hi,ho,hc⟩,j'⟩ := ok (.copy t i 1 c) (.inl j)
    obtain ⟨⟨_,hx,hy⟩,k'⟩ := ok (.eval c x y) (.inr k)
    exact ⟨_,d,w,c,y,ht,hx,hi,hy,hc,ho,j',k',g⟩

theorem step_iff (a x c : M) : read limitStep a x c ↔ Stepped a x c := by
  simp only [read,limitStep,inside,List.foldr,box,hex,hand,node_sem,row_sem,copies_sem,
    steps_sem,runs_sem,Holds,value,push,v]
  constructor
  · rintro ⟨b,d,w,e,t,ha,hx,hc,_,_,k,n,j,g⟩
    exact ⟨e,t,k,n,Box.can g (.pred a x c) ⟨ha,hx,hc⟩ j⟩
  · rintro ⟨e,t,k,n,j⟩
    obtain ⟨b,d,w,hb,_,_,g,⟨ha,hx,hc⟩,u⟩ := j.pack (max e t)
    exact ⟨b,d,w,e,t,ha,hx,hc,(max_lt_iff.mp hb).2,(max_lt_iff.mp hb).1,k,n,u,g⟩

theorem finish (hn : node a 1 t) (h : Copied t x (x+1)) : Run a x := by
  obtain ⟨c,y,g,k⟩ := h
  exact run_of_eval (cons_node a 1)
    (eval_limit (cons_node a 1) (not_nil hn) (pred_succ hn g) k)

theorem lift_run (p : Stepped a x c) (h : Run c x) : Run a x := by
  obtain ⟨e,t,k,n,j⟩ := p
  obtain ⟨r,y,u,g⟩ := eval_of_run h
  exact run_of_eval (cons_node a 1)
    (eval_limit (cons_node a 1) (not_nil k) (pred_limit k n j u) g)

theorem rep_sem (ρ : ℕ → M) (t x : ℕ) (i : Tm) :
    Holds ρ ((rep t x i).val p₀) ↔ value ρ i = 0 ∨ Copied (ρ t) (ρ x) (value ρ i) := by
  change Holds _ (disj _ _) ↔ _
  simp only [hor,E,fixed,Holds,hplug,value,copies_iff,v]

omit [IsStrictOrderedRing M] [Peano M] in
theorem node_read (n a b : M) : read records.node n a b ↔ node n a b := by
  change Holds _ (History.nodeFm _ _ _) ↔ _
  rw [node_sem]; rfl

theorem finish_pa : arithmetic (finishCopies Lg) := by
  apply proof
  intro A _ _ _ _ ρ
  simp only [finishCopies,Form.arr,Holds,succAt,fixed,hplug,value,node_read,v,rep_sem,run_sem]
  rintro k (h|h)
  · exact (((nn _).trans_lt (lt_add_one _)).ne' h).elim
  · exact finish k h

theorem lift_pa : arithmetic (liftStep Lg) := by
  apply proof
  intro A _ _ _ _ ρ
  simp only [liftStep,Form.arr,Holds,stepAt,fixed,hplug,value,step_iff,v,run_sem]
  exact lift_run

end
end MetaGrowth.Hardy.PA.Henkin
