import MetaGrowth.PAZero

/-! # Recovering reusable certificates from a checked table -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

variable {b d w : M}

def clipped (b d w i : M) := ∃ f : Fact M, i = f.idx ∧ Contains b d w f

omit [IsStrictOrderedRing M] [Peano M] in
theorem clip_iff (i : M) :
    clipped b d w i ↔ Hit d w i ∧
      ((∃ a x y z, i = index 2 a x y z ∧ a < b ∧ x < b ∧ y < b ∧ z < b) ∨
       (∃ a x y, i = index 1 a x y 0 ∧ a < b ∧ x < b ∧ y < b) ∨
        ∃ a x y, i = index 0 a x y 0 ∧ a < b ∧ x < b ∧ y < b) := by
  constructor
  · rintro ⟨f,rfl,h,k⟩
    refine ⟨k,?_⟩
    cases f with
    | copy a x y z => exact .inl ⟨a,x,y,z,rfl,h⟩
    | pred a x y => exact .inr (.inl ⟨a,x,y,rfl,h⟩)
    | eval a x y => exact .inr (.inr ⟨a,x,y,rfl,h⟩)
  · rintro ⟨k,⟨a,x,y,z,rfl,h⟩|⟨a,x,y,rfl,h⟩|⟨a,x,y,rfl,h⟩⟩
    · exact ⟨.copy a x y z,rfl,h,k⟩
    · exact ⟨.pred a x y,rfl,h,k⟩
    · exact ⟨.eval a x y,rfl,h,k⟩

theorem clip_at (f : Fact M) : clipped b d w f.idx ↔ Contains b d w f := by
  refine ⟨?_,fun k => ⟨_,rfl,k⟩⟩
  rintro ⟨g,k,h⟩
  obtain rfl := Fact.inj k
  exact h

section
omit [IsStrictOrderedRing M] [Peano M]
variable {I : Type} {r : Env I M}

omit [LinearOrder M] in
theorem Term.key {x y : I → M} (a : Term r x) (b : Term r y) :
    Term r (fun i => Henkin.key (x i) (y i)) :=
  ((a.add b).mul (a.add b)).add a

omit [LinearOrder M] in
theorem Term.index {k a x y z : I → M} (hk : Term r k) (ha : Term r a)
    (hx : Term r x) (hy : Term r y) (hz : Term r z) :
    Term r (fun i => Henkin.index (k i) (a i) (x i) (y i) (z i)) :=
  (hk.key (ha.key (hx.key (hy.key hz)))).add (Term.const _ _)

theorem Def.hit {d w i : I → M} (hd : Term r d) (hw : Term r w) (hi : Term r i) :
    Def r (fun j => Hit (d j) (w j) (i j)) := by
  unfold Hit md
  apply Def.ex
  have t := Term.slot r.more 0
  exact (Def.lt t (hw.up.add (Term.const _ _))).and
    (Def.eq hw.up (((hd.up.mul hi.up).add (Term.const _ _)).mul t))
end

scoped macro "arithdef_step" : tactic => `(tactic|
  (first | apply Term.index | apply Term.key | apply Def.hit | defin_step))

scoped macro "arithdef" : tactic => `(tactic| (repeat' arithdef_step))

omit [IsStrictOrderedRing M] in
theorem clip_def (b d w : M) : Unary (clipped b d w) := by
  rw [show clipped b d w = _ from funext (fun i => propext (clip_iff (b:=b) (d:=d) (w:=w) i))]
  arithdef

omit [IsStrictOrderedRing M] [Peano M] in
theorem transport {B D W : M} (src : Box b d w) (l : b ≤ B)
    (ok : ∀ f, Contains b d w f → Hit D W f.idx)
    (f : Fact M) (p : Contains b d w f) : Just B D W f := by
  have j := src.just p
  have sm := p.1
  cases f with
  | copy e a t c =>
    obtain ⟨he,_,ht,_⟩ := sm
    rcases j with k|⟨i,hi,u,hu,r,g,k⟩
    · exact .inl k
    exact .inr ⟨i,hi.trans_le l,u,hu.trans_le l,r,g,
      ok (.copy e i t u) ⟨⟨he,hi,ht,hu⟩,k⟩⟩
  | pred a x c =>
    obtain ⟨_,hx,hc⟩ := sm
    obtain ⟨e,he,t,ht,hn,k⟩ := j
    refine ⟨e,he.trans_le l,t,ht.trans_le l,hn,?_⟩
    rcases k with k|⟨r,hr,g,hx',k⟩|⟨f,hf,r,hr,v,hv,g,n,k,u⟩
    · exact .inl k
    · exact .inr (.inl ⟨r,hr.trans_le l,g,hx'.trans_le l,
        ok (.copy r (x+1) t c) ⟨⟨hr,hx',ht,hc⟩,k⟩⟩)
    · exact .inr (.inr ⟨f,hf.trans_le l,r,hr.trans_le l,v,hv.trans_le l,g,n,
        ok (.pred e x v) ⟨⟨he,hx,hv⟩,k⟩,u⟩)
  | eval a x y =>
    obtain ⟨ha,hx,hy⟩ := sm
    rcases j with k|⟨e,he,t,ht,hn,k⟩
    · exact .inl k
    refine .inr ⟨e,he.trans_le l,t,ht.trans_le l,hn,?_⟩
    rcases k with ⟨p,q,r⟩|⟨c,hc,n,k,u⟩
    · exact .inl ⟨p,q.trans_le l,ok (.eval t (x+1) y) ⟨⟨ht,q,hy⟩,r⟩⟩
    · exact .inr ⟨c,hc.trans_le l,n,ok (.pred a x c) ⟨⟨ha,hx,hc⟩,k⟩,
        ok (.eval c x y) ⟨⟨hc,hx,hy⟩,u⟩⟩

def Box.unpack (src : Box b d w) : Cert M where
  set := clipped b d w
  definable := clip_def _ _ _
  cap := b
  bounded f h := Fact.mono ((clip_at _).mp h).1 (lt_add_one _).le
  closed B g D W k f hf := by
    have p := (clip_at _).mp hf
    exact ⟨Fact.mono p.1 g.le,transport src g.le (fun f h => k f ((clip_at _).mpr h)) f p⟩

theorem Box.can (src : Box b d w) (f : Fact M) (sm : f.small b) (h : Hit d w f.idx) :
    Can f := ⟨src.unpack,(clip_at f).mpr ⟨sm,h⟩⟩

end
end MetaGrowth.Hardy.PA.Henkin
