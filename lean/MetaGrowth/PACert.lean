import MetaGrowth.PAHistory

/-! # Finite certificates closed under local history rules -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

theorem key_mono {x y a b : M} (h : x ≤ a) (k : y ≤ b) :
    key x y ≤ key a b := by
  have f := add_le_add h k
  exact add_le_add (mul_le_mul f f (nn _) (nn _)) h

theorem key_lt {x y a b : M} (h : x+y < a+b) : key x y < key a b := by
  have f := step_le h
  have k := mul_le_mul f f (nn _) (nn _)
  have j := le_plus x y
  have g : (x+y)*(x+y)+x ≤ (x+y)*(x+y+1) := by
    rw [mul_add (x+y) (x+y) 1,mul_one]
    exact add_le_add_right j _
  have v := (nn (x+y)).trans_lt (lt_add_one _)
  exact g.trans_lt ((mul_lt_mul_of_pos_right (lt_add_one _) v).trans_le
    (k.trans (le_plus _ _)))

theorem key_eq {x y a b : M} : key x y = key a b ↔ x = a ∧ y = b := by
  constructor
  · intro k
    have e : x+y = a+b := by
      rcases lt_trichotomy (x+y) (a+b) with l|l|l
      · exact ((key_lt l).ne k).elim
      · exact l
      · exact ((key_lt l).ne k.symm).elim
    unfold key at k
    rw [e] at k
    obtain rfl := add_left_cancel k
    exact ⟨rfl,add_left_cancel e⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem index_eq {k a x y z l b u v t : M} :
    index k a x y z = index l b u v t ↔ k=l ∧ a=b ∧ x=u ∧ y=v ∧ z=t := by
  simp only [index,add_left_inj,key_eq]

theorem index_pos (k a x y z : M) : 0 < index k a x y z :=
  (nn _).trans_lt (lt_add_one _)

theorem index_mono {k a x y z b : M} (h : k ≤ 2) (ha : a ≤ b)
    (hx : x ≤ b) (hy : y ≤ b) (hz : z ≤ b) : index k a x y z ≤ index 2 b b b b :=
  add_le_add_left (key_mono h (key_mono ha (key_mono hx (key_mono hy hz)))) _

inductive Fact (M : Type)
  | copy (e j t c : M)
  | pred (a x c : M)
  | eval (a x y : M)

namespace Fact
def idx : Fact M → M
  | .copy e j t c => index 2 e j t c
  | .pred a x c => index 1 a x c 0
  | .eval a x y => index 0 a x y 0

def small (b : M) : Fact M → Prop
  | .copy e j t c => e < b ∧ j < b ∧ t < b ∧ c < b
  | .pred a x c | .eval a x c => a < b ∧ x < b ∧ c < b

theorem inj {f g : Fact M} (h : f.idx = g.idx) : f = g := by
  cases f <;> cases g <;> simp only [idx,index_eq] at h <;>
    rcases h with ⟨h,rfl,rfl,rfl,k⟩ <;> try norm_num at h
  all_goals simp_all

theorem pos (f : Fact M) : 0 < f.idx := by cases f <;> exact index_pos _ _ _ _ _

theorem bound {f : Fact M} {b : M} (h : f.small b) : f.idx ≤ index 2 b b b b := by
  cases f with
  | copy e j t c =>
    obtain ⟨a,k,r,s⟩ := h; exact index_mono le_rfl a.le k.le r.le s.le
  | pred a x c | eval a x c =>
    obtain ⟨a,k,r⟩ := h; exact index_mono (by norm_num) a.le k.le r.le (nn _)

omit [CommSemiring M] [IsStrictOrderedRing M] [Peano M] in
theorem large (f : Fact M) : ∃ n, ∀ b, n < b → f.small b := by
  cases f with
  | copy e j t c =>
    refine ⟨max (max e j) (max t c),fun b h => ?_⟩
    simpa only [max_lt_iff,and_assoc,small] using h
  | pred a x c | eval a x c =>
    refine ⟨max a (max x c),fun b h => ?_⟩
    simpa only [max_lt_iff,small] using h
end Fact

def Just (b d w : M) : Fact M → Prop
  | .copy e a t c =>
      (a = 0 ∧ t = c) ∨ ∃ j < b, ∃ u < b, a = j+1 ∧ node c e u ∧ row d w 2 e j t u
  | .pred a x c =>
      ∃ e < b, ∃ t < b, node a e t ∧
        ((e = 1 ∧ c = t) ∨
         (∃ r < b, node e 1 r ∧ x+1 < b ∧ row d w 2 r (x+1) t c) ∨
         (∃ f < b, ∃ r < b, ∃ v < b, node e f r ∧ f ≠ 1 ∧ row d w 1 e x v 0 ∧ node c v t))
  | .eval a x y =>
      (a = 1 ∧ x = y) ∨ ∃ e < b, ∃ t < b, node a e t ∧
        ((e = 1 ∧ x+1 < b ∧ row d w 0 t (x+1) y 0) ∨
         (∃ c < b, e ≠ 1 ∧ row d w 1 a x c 0 ∧ row d w 0 c x y 0))

def Box (b d w : M) := copies b d w ∧ steps b d w ∧ runs b d w

def Contains (b d w : M) (f : Fact M) := f.small b ∧ Hit d w f.idx

omit [IsStrictOrderedRing M] [Peano M] in
theorem Box.just {b d w : M} (h : Box b d w) {f : Fact M} (g : Contains b d w f) :
    Just b d w f := by
  rcases g with ⟨sm,k⟩
  cases f with
  | copy e j t c =>
    obtain ⟨a,l,r,s⟩ := sm; exact h.1 e a j l t r c s k
  | pred a x c =>
    obtain ⟨p,l,r⟩ := sm; exact h.2.1 a p x l c r k
  | eval a x c =>
    obtain ⟨p,l,r⟩ := sm; exact h.2.2 a p x l c r k

structure Cert (M : Type) [CommSemiring M] [LinearOrder M] [Peano M] where
  set : M → Prop
  definable : Unary set
  cap : M
  closed : ∀ b, cap < b → ∀ d w, (∀ f : Fact M, set f.idx → Hit d w f.idx) →
    ∀ f : Fact M, set f.idx → f.small b ∧ Just b d w f
  bounded : ∀ f : Fact M, set f.idx → f.small (cap+1)

def Can (f : Fact M) := ∃ s : Cert M, s.set f.idx

omit [CommSemiring M] [IsStrictOrderedRing M] [Peano M] in
theorem Fact.mono {f : Fact M} {b t : M} (h : f.small b) (k : b ≤ t) : f.small t := by
  cases f with
  | copy e j u c =>
    obtain ⟨a,l,r,s⟩ := h
    exact ⟨a.trans_le k,l.trans_le k,r.trans_le k,s.trans_le k⟩
  | pred a x c | eval a x c =>
    obtain ⟨p,l,r⟩ := h
    exact ⟨p.trans_le k,l.trans_le k,r.trans_le k⟩

theorem Cert.pack (s : Cert M) (b : M) (h : s.cap < b) :
    ∃ d w : M, b < w ∧ d < w ∧ Box b d w ∧
    ∀ f : Fact M, s.set f.idx → Contains b d w f := by
  obtain ⟨d,w,hb,hd,hw⟩ := encode s.definable (index 2 b b b b) b
  have yes (f : Fact M) (hf : s.set f.idx) : Contains b d w f := by
    have sm := Fact.mono (s.bounded f hf) (step_le h)
    exact ⟨sm,(hw _ f.pos (Fact.bound sm)).mpr hf⟩
  have rule (f : Fact M) (sm : f.small b) (r : Hit d w f.idx) : Just b d w f :=
    (s.closed b h d w (fun f k => (yes f k).2) f ((hw _ f.pos (Fact.bound sm)).mp r)).2
  refine ⟨d,w,hb,hd,⟨?_,?_,?_⟩,yes⟩
  · exact fun e he j hj t ht c hc => rule (.copy e j t c) ⟨he,hj,ht,hc⟩
  · exact fun a ha x hx c hc => rule (.pred a x c) ⟨ha,hx,hc⟩
  · exact fun a ha x hx y hy => rule (.eval a x y) ⟨ha,hx,hy⟩

def Cert.empty (M : Type) [CommSemiring M] [LinearOrder M] [Peano M] : Cert M where
  set _ := False
  definable := ⟨neg (eq .zero .zero),fun i => by simp [Holds,value]⟩
  cap := 0
  closed _ _ _ _ _ _ h := h.elim
  bounded _ h := h.elim

def Cert.merge (s t : Cert M) : Cert M where
  set i := s.set i ∨ t.set i
  definable := s.definable.or t.definable
  cap := max s.cap t.cap
  closed b h d w ok f hf := hf.elim
    (s.closed b (max_lt_iff.mp h).1 d w (fun g u => ok g (.inl u)) f)
    (t.closed b (max_lt_iff.mp h).2 d w (fun g u => ok g (.inr u)) f)
  bounded f h := h.elim
    (fun k => Fact.mono (s.bounded f k) (add_le_add_left (le_max_left _ _) _))
    (fun k => Fact.mono (t.bounded f k) (add_le_add_left (le_max_right _ _) _))

theorem Cert.insert (s : Cert M) (f : Fact M) (n : M)
    (step : ∀ b, n < b → ∀ d w, (∀ g : Fact M, s.set g.idx → Hit d w g.idx) →
      Just b d w f) : Can f := by
  obtain ⟨m,hm⟩ := f.large
  let k := max s.cap (max m n)
  let t : Cert M := {
    set := fun i => i = f.idx ∨ s.set i
    cap := k
    definable := Def.or (Def.eq (Term.slot _ 0) (Term.const _ f.idx)) s.definable
    closed := by
      intro b h d w ok g hg
      have old := fun u l => ok u (.inr l)
      obtain ⟨e,h'⟩ := max_lt_iff.mp h
      obtain ⟨r,v⟩ := max_lt_iff.mp h'
      rcases hg with hg|hg
      · obtain rfl := Fact.inj hg
        exact ⟨hm b r,step b v d w old⟩
      · exact s.closed b e d w old g hg
    bounded := by
      intro g hg
      rcases hg with hg|hg
      · obtain rfl := Fact.inj hg
        exact hm _ (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _))
      · exact Fact.mono (s.bounded g hg) (add_le_add_left (le_max_left _ _) _) }
  exact ⟨t,.inl rfl⟩

theorem Can.pack {f : Fact M} (h : Can f) (m : M) :
    ∃ b d w, m < b ∧ b < w ∧ d < w ∧ Box b d w ∧ Contains b d w f := by
  obtain ⟨s,r⟩ := h
  let b := max m s.cap + 1
  obtain ⟨d,w,hb,hd,g,k⟩ := s.pack b ((le_max_right _ _).trans_lt (lt_add_one _))
  exact ⟨b,d,w,(le_max_left _ _).trans_lt (lt_add_one _),hb,hd,g,k f r⟩

end
end MetaGrowth.Hardy.PA.Henkin
