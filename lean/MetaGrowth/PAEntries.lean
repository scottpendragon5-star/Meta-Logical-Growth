import MetaGrowth.PAFinish

/-! # Disjoint node codes and bounded record tables -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

variable {a b c d e f i j s t u x y z : M}

theorem key_left (x y : M) : x ≤ key x y := le_plus' _ _
theorem key_right (x y : M) : y ≤ key x y := by
  have l := le_plus' x y
  by_cases k : x+y = 0
  · exact (l.trans k.le).trans (nn _)
  have p := Peano.first _ ((nn _).lt_of_ne (Ne.symm k))
  have g := mul_le_mul_of_nonneg_left p (nn (x+y))
  rw [mul_one] at g
  exact l.trans (g.trans (le_plus _ _))

theorem cons_large (e t : M) : e < cons e t ∧ t < cons e t := by
  have v : key e t < cons e t := by
    have r := mul_le_mul_of_nonneg_right (show (1:M) ≤ 2 by norm_num) (nn (key e t))
    rw [one_mul] at r
    exact r.trans_lt (lt_add_of_pos_right _ (by norm_num))
  exact ⟨(key_left _ _).trans_lt v,(key_right _ _).trans_lt v⟩

theorem node_small (h : node a e t) : (e = 1 ∨ e < a) ∧ (t = 1 ∨ t < a) := by
  rcases h with ⟨_,k,g⟩|⟨_,rfl,g⟩|rfl
  · exact ⟨.inl k,.inl g⟩
  · exact ⟨.inr (lt_add_of_pos_right _ (by norm_num)),.inl g⟩
  · exact ⟨.inr (cons_large _ _).1,.inr (cons_large _ _).2⟩

theorem even_ne (i r : M) : i+i ≠ 2*r+3 := by
  rcases le_or_gt i (r+1) with h|h
  · have k : (r+1)+(r+1) < 2*r+3 := by
      rw [show (2:M)*r+3 = (r+1)+(r+1)+1 by ring]; exact lt_add_one _
    exact ((add_le_add h h).trans_lt k).ne
  · have k : 2*r+3 < (r+1+1)+(r+1+1) := by
      rw [show (r+1+1)+(r+1+1) = 2*r+3+1 by ring]; exact lt_add_one _
    exact (k.trans_le (add_le_add (step_le h) (step_le h))).ne'

theorem node_zero (h : node 0 e t) : e = 1 ∧ t = 1 := by
  rcases h with ⟨_,k⟩|⟨_,k,_⟩|k
  · exact k
  · exact (((nn e).trans_lt (lt_add_of_pos_right _ (by norm_num))).ne k).elim
  · exact (((nn _).trans_lt (cons_large e t).1).ne k).elim

theorem unique (h : node c e t) (k : node c f u) : e=f ∧ t=u := by
  by_cases z : c = 0
  · subst c
    obtain ⟨rfl,rfl⟩ := node_zero h
    obtain ⟨rfl,rfl⟩ := node_zero k
    exact ⟨rfl,rfl⟩
  rcases h with ⟨p,_⟩|⟨⟨i,_,p⟩,v,rfl⟩|p <;>
    rcases k with ⟨q,_⟩|⟨⟨j,_,q⟩,w,rfl⟩|q <;> try contradiction
  · exact ⟨add_right_cancel (v.symm.trans w),rfl⟩
  · exact (even_ne i _ (p.symm.trans q)).elim
  · exact (even_ne j _ (q.symm.trans p)).elim
  · have r := add_right_cancel (p.symm.trans q)
    exact key_eq.mp (le_antisymm ((mul_le_mul_iff_right₀ (by norm_num : (0:M) < 2)).mp r.le)
      ((mul_le_mul_iff_right₀ (by norm_num : (0:M) < 2)).mp r.ge))

def entry (s x i j : M) : Prop :=
  ∃ N d w, s = key N (key d w) ∧ index 1 x i j 0 < N ∧ row d w 1 x i j 0

theorem entry_bound (h : entry s x i j) : x < s ∧ i < s ∧ j < s := by
  obtain ⟨n,d,w,rfl,p,_⟩ := h
  have g := ((lt_add_one _).trans p).trans_le (key_left n (key d w))
  have k := (key_right _ _).trans_lt g
  have l := (key_right _ _).trans_lt k
  have r := (key_right _ _).trans_lt l
  exact ⟨(key_left _ _).trans_lt k,(key_left _ _).trans_lt l,(key_left _ _).trans_lt r⟩

omit [IsStrictOrderedRing M] [Peano M] in
theorem Def.entry {I : Type} {r : Env I M} {s x i j : I → M} (a : Term r s)
    (b : Term r x) (c : Term r i) (d : Term r j) :
    Def r (fun v => Henkin.entry (s v) (x v) (i v) (j v)) := by
  unfold Henkin.entry row
  apply Def.ex; apply Def.ex; apply Def.ex
  have ix := Term.index (Term.const r.more.more.more 1) b.up.up.up c.up.up.up
    d.up.up.up (Term.const _ 0)
  exact (Def.eq a.up.up.up ((Term.slot _ 2).key ((Term.slot _ 1).key (Term.slot _ 0)))).and
    ((Def.lt ix (Term.slot _ 2)).and (Def.hit (Term.slot _ 1) (Term.slot _ 0) ix))

theorem encode_entry {p : M → M → M → Prop}
    (hp : Unary fun k => ∃ x i j, k = index 1 x i j 0 ∧ p x i j)
    (b : M) (hb : ∀ x i j, p x i j → x ≤ b ∧ i ≤ b ∧ j ≤ b) :
    ∃ s, ∀ x i j, entry s x i j ↔ p x i j := by
  let N := index 2 b b b b
  obtain ⟨d,w,_,_,h⟩ := encode hp N 0
  refine ⟨key (N+1) (key d w),fun x i j => ?_⟩
  constructor
  · rintro ⟨n,d',w',g,k,r⟩
    obtain ⟨rfl,g'⟩ := key_eq.mp g
    obtain ⟨rfl,rfl⟩ := key_eq.mp g'
    obtain ⟨u,v,z,g,t⟩ := (h _ (index_pos _ _ _ _ _) (lt_step.mp k)).mp r
    obtain ⟨_,rfl,rfl,rfl,_⟩ := index_eq.mp g
    exact t
  · intro t
    obtain ⟨p,q,r⟩ := hb x i j t
    have l := index_mono (by norm_num : (1:M) ≤ 2) p q r (nn _)
    exact ⟨N+1,d,w,rfl,lt_step.mpr l,(h _ (index_pos _ _ _ _ _) l).mpr ⟨x,i,j,rfl,t⟩⟩

scoped macro "tabledef_step" : tactic => `(tactic|
  (first | apply Def.entry | arithdef_step))

scoped macro "tabledef" : tactic => `(tactic| (repeat' tabledef_step))

theorem blank : ∃ s : M, ∀ x i j, ¬entry s x i j := by
  exact ⟨0,fun x _ _ h => (nn x).not_gt (entry_bound h).1⟩

theorem put (s x i j : M) :
    ∃ u, ∀ a b c, entry u a b c ↔ (a=x ∧ b=i ∧ c=j) ∨ entry s a b c := by
  apply encode_entry (p := fun a b c => (a=x ∧ b=i ∧ c=j) ∨ entry s a b c)
    _ (max s (max x (max i j)))
  · rintro a b c (⟨rfl,rfl,rfl⟩|h)
    · exact ⟨le_max_of_le_right (le_max_left _ _),
        le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
        le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩
    · obtain ⟨p,q,r⟩ := entry_bound h
      exact ⟨le_max_of_le_left p.le,le_max_of_le_left q.le,le_max_of_le_left r.le⟩
  · tabledef

theorem combine (s t : M) :
    ∃ u, ∀ a b c, entry u a b c ↔ entry s a b c ∨ entry t a b c := by
  apply encode_entry (p := fun a b c => entry s a b c ∨ entry t a b c) _ (max s t)
  · rintro a b c (h|h)
    · obtain ⟨p,q,r⟩ := entry_bound h
      exact ⟨le_max_of_le_left p.le,le_max_of_le_left q.le,le_max_of_le_left r.le⟩
    · obtain ⟨p,q,r⟩ := entry_bound h
      exact ⟨le_max_of_le_right p.le,le_max_of_le_right q.le,le_max_of_le_right r.le⟩
  · tabledef

end
end MetaGrowth.Hardy.PA.Henkin
