import MetaGrowth.PAAppend

/-! # Transporting all the rows needed for a further iteration -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

/-- The old table ends in y. The appended evaluation, at suffix r,
starts at y and ends in z. The field t is the repeated exponent. -/
structure Data (M : Type) where
  b : M
  d : M
  w : M
  s : M
  t : M
  y : M
  z : M

namespace Data
variable (p : Data M)

inductive Image : Fact M → Prop
  | copy {e j a c A C : M} : Contains p.b p.d p.w (.copy e j a c) →
      At p.s a A → At p.s c C → Image (.copy e j A C)
  | pred {a x c A C : M} : Contains p.b p.d p.w (.pred a x c) →
      At p.s a A → At p.s c C → Image (.pred A x C)
  | eval {a x A : M} : Contains p.b p.d p.w (.eval a x p.y) →
      At p.s a A → Image (.eval A x p.z)
  | count {j c C : M} : Contains p.b p.d p.w (.copy p.t j 1 c) →
      At p.s c C → Image (.copy p.t (j+1) 1 C)

def rows (i : M) := ∃ f, i = Fact.idx f ∧ p.Image f

theorem image_iff (f : Fact M) : p.rows f.idx ↔ p.Image f := by
  constructor
  · rintro ⟨g,h,k⟩; obtain rfl := Fact.inj h; exact k
  · exact fun k => ⟨_,rfl,k⟩

omit [IsStrictOrderedRing M] [Peano M] in
theorem rows_iff (i : M) : p.rows i ↔
    (∃ e j a c A C, i = index 2 e j A C ∧ Contains p.b p.d p.w (.copy e j a c) ∧
      At p.s a A ∧ At p.s c C) ∨
    (∃ a x c A C, i = index 1 A x C 0 ∧ Contains p.b p.d p.w (.pred a x c) ∧
      At p.s a A ∧ At p.s c C) ∨
    (∃ a x A, i = index 0 A x p.z 0 ∧ Contains p.b p.d p.w (.eval a x p.y) ∧
      At p.s a A) ∨
    (∃ j c C, i = index 2 p.t (j+1) 1 C ∧ Contains p.b p.d p.w (.copy p.t j 1 c) ∧
      At p.s c C) := by
  constructor
  · rintro ⟨f,rfl,h⟩
    cases h with
    | copy h k l => exact .inl ⟨_,_,_,_,_,_,rfl,h,k,l⟩
    | pred h k l => exact .inr (.inl ⟨_,_,_,_,_,rfl,h,k,l⟩)
    | eval h k => exact .inr (.inr (.inl ⟨_,_,_,rfl,h,k⟩))
    | count h k => exact .inr (.inr (.inr ⟨_,_,_,rfl,h,k⟩))
  · rintro (⟨e,j,a,c,A,C,rfl,h,k,l⟩|⟨a,x,c,A,C,rfl,h,k,l⟩|
      ⟨a,x,A,rfl,h,k⟩|⟨j,c,C,rfl,h,k⟩)
    · exact ⟨_,rfl,.copy h k l⟩
    · exact ⟨_,rfl,.pred h k l⟩
    · exact ⟨_,rfl,.eval h k⟩
    · exact ⟨_,rfl,.count h k⟩

omit [IsStrictOrderedRing M] in
theorem rows_def : Unary p.rows := by
  rw [show p.rows = _ from funext (fun i => propext (p.rows_iff i))]
  simp only [Contains,Fact.small,Fact.idx,At]
  tabledef

def cap := max p.b (max p.s p.z)

theorem small {B : M} (h : p.cap < B) (f : Fact M) (k : p.Image f) : f.small B := by
  simp only [cap,max_lt_iff] at h
  have hi {a A : M} (v : At p.s a A) := (entry_bound v).2.1.trans h.2.1
  cases k with
  | copy x a c => exact ⟨x.1.1.trans h.1,x.1.2.1.trans h.1,hi a,hi c⟩
  | pred x a c => exact ⟨hi a,x.1.2.1.trans h.1,hi c⟩
  | eval x a => exact ⟨hi a,x.1.2.1.trans h.1,h.2.2⟩
  | count x c => exact ⟨x.1.1.trans h.1,(step_le x.1.2.1).trans_lt h.1,x.1.2.2.1.trans h.1,hi c⟩

theorem justify {B D W r : M} (src : Box p.b p.d p.w) (g : Graph r p.b p.s)
    (hn : node r p.t 1) (hb : p.cap < B)
    (old : ∀ f, Contains p.b p.d p.w f → Hit D W f.idx)
    (last : Just B D W (.eval r p.y p.z))
    (ok : ∀ f, p.Image f → Hit D W f.idx)
    (f : Fact M) (h : p.Image f) : Just B D W f := by
  simp only [cap,max_lt_iff] at hb
  obtain ⟨root,_,uniq,full,rule⟩ := g
  have bound {a A : M} (v : At p.s a A) := (entry_bound v).2.1.trans hb.2.1
  cases h with
  | @copy e j a c A C k u v =>
    rcases src.just k with ⟨h0,rfl⟩|⟨i,hi,t,ht,l,n,q⟩
    · exact .inl ⟨h0,uniq _ _ _ u v⟩
    obtain ⟨T,w⟩ := full _ ht
    obtain ⟨he,_,ha,_⟩ := k.1
    exact .inr ⟨i,hi.trans hb.1,T,bound w,l,rule _ _ _ _ _ v n w,
      ok _ (.copy ⟨⟨he,hi,ha,ht⟩,q⟩ u w)⟩
  | @count j c C k v =>
    obtain ⟨he,_,ho,_⟩ := k.1
    rcases src.just k with ⟨rfl,l⟩|⟨i,hi,t,ht,l,n,q⟩
    · subst c
      have eqn := uniq _ _ _ v root
      rw [eqn]
      exact .inr ⟨0,(nn 1).trans_lt (ho.trans hb.1),1,ho.trans hb.1,rfl,hn,old _ k⟩
    · obtain ⟨T,w⟩ := full _ ht
      exact .inr ⟨i+1,(step_le hi).trans_lt hb.1,T,bound w,congrArg (· + 1) l,
        rule _ _ _ _ _ v n w,ok _ (.count ⟨⟨he,hi,ho,ht⟩,q⟩ w)⟩
  | @pred a x c A C k u v =>
    obtain ⟨_,hx,hc⟩ := k.1
    obtain ⟨e,he,t,ht,n,l⟩ := src.just k
    obtain ⟨T,w⟩ := full _ ht
    refine ⟨e,he.trans hb.1,T,bound w,rule _ _ _ _ _ u n w,?_⟩
    rcases l with ⟨h0,rfl⟩|⟨j,hj,m,hu,q⟩|⟨j,hj,b,hl,o,hv,m,ne,q,i⟩
    · exact .inl ⟨h0,uniq _ _ _ v w⟩
    · exact .inr (.inl ⟨j,hj.trans hb.1,m,hu.trans hb.1,
        ok _ (.copy ⟨⟨hj,hu,ht,hc⟩,q⟩ w v)⟩)
    · exact .inr (.inr ⟨j,hj.trans hb.1,b,hl.trans hb.1,o,hv.trans hb.1,m,ne,
        old (.pred e x o) ⟨⟨he,hx,hv⟩,q⟩,rule _ _ _ _ _ v i w⟩)
  | @eval a x A k u =>
    obtain ⟨ha,hx,hy⟩ := k.1
    rcases src.just k with ⟨rfl,rfl⟩|⟨e,he,t,ht,n,l⟩
    · rw [uniq _ _ _ u root]; exact last
    obtain ⟨T,w⟩ := full _ ht
    refine .inr ⟨e,he.trans hb.1,T,bound w,rule _ _ _ _ _ u n w,?_⟩
    rcases l with ⟨h0,hu,q⟩|⟨c,hc,ne,q,j⟩
    · exact .inl ⟨h0,hu.trans hb.1,ok _ (.eval ⟨⟨ht,hu,hy⟩,q⟩ w)⟩
    · obtain ⟨C,v⟩ := full _ hc
      exact .inr ⟨C,bound v,ne,ok _ (.pred ⟨⟨ha,hx,hc⟩,q⟩ u v),
        ok _ (.eval ⟨⟨hc,hx,hy⟩,j⟩ v)⟩

theorem realize {r : M} (src : Box p.b p.d p.w) (g : Graph r p.b p.s)
    (hn : node r p.t 1) (tail : Can (.eval r p.y p.z))
    (f : Fact M) (h : p.Image f) : Can f := by
  obtain ⟨s,k⟩ := tail
  let t := src.unpack.merge s
  let u : Cert M := {
    set := fun i => p.rows i ∨ t.set i
    definable := p.rows_def.or t.definable
    cap := max p.cap t.cap
    bounded := by
      intro a ha
      rcases ha with l|l
      · exact p.small ((le_max_left _ _).trans_lt (lt_add_one _)) a ((p.image_iff a).mp l)
      · exact Fact.mono (t.bounded a l) (add_le_add_left (le_max_right _ _) _)
    closed := by
      intro B l D W yes a ha
      obtain ⟨hp,ht⟩ := max_lt_iff.mp l
      have old := t.closed B ht D W (fun x hx => yes x (.inr hx))
      rcases ha with j|j
      · have m := (p.image_iff a).mp j
        exact ⟨p.small hp _ m,p.justify src g hn hp
          (fun x hx => yes x (.inr (.inl ((clip_at x).mpr hx))))
          (old (.eval r p.y p.z) (.inr k)).2
          (fun x hx => yes x (.inl ((p.image_iff x).mpr hx))) a m⟩
      · exact old _ j }
  exact ⟨u,.inl ((p.image_iff _).mpr h)⟩

end Data
end
end MetaGrowth.Hardy.PA.Henkin
