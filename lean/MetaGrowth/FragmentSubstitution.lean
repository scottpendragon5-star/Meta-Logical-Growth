import MetaGrowth.FragmentFixed
import MetaGrowth.PredicateLibrary

/-! Substitution and restricted induction must be combined with care.
Bounded replacements preserve the precise induction level, including
through successive substitutions. -/
namespace MetaGrowth.Hardy.PA.Fragment
open Fm Upper Upper.Schematic PredicateRule
open Upper.Schematic.Formula (realize realize_embed)

theorem preserves_blocks {p : Pred2} (hp : p.val.isB) (a : Formula) (s : Bool) :
    blocks (realize p a) s = blocks (realize seed a) s := by
  induction a generalizing s with
  | atom t =>
    simp only [realize,posAt,Compact.plug,blocks_sub,(level_zero _ _).mpr hp]
    rfl
  | _ => simp only [realize,blocks, *]

inductive Initial (k : ℕ) : Formula → Prop
  | arithmetic {a : Fm} : ax k a ∨ LogAx a → Initial k (Formula.embed a)
  | inductionPA (a : Formula) : Sigma k (realize seed a) → Initial k a.inductionAx
  | logical {a : Formula} : Logical a → Initial k a

theorem initial_ok {k : ℕ} {a : Formula} (u : Initial k a) {p : Pred2} (hp : p.val.isB) :
    ax k (realize p a) ∨ LogAx (realize p a) := by
  cases u with
  | arithmetic h => rwa [realize_embed]
  | logical h => exact Or.inr (logical_sub h _)
  | inductionPA a h =>
    refine Or.inl (Or.inr ⟨_,?_,Formula.realize_ind p a⟩)
    rw [Sigma,preserves_blocks hp]
    exact h

/-- The test for a bounded replacement treats the letter as an atom. -/
def Guarded (k : ℕ) (p : Lines) : Prop :=
  ∀ j < p.L, Initial k (p.line j) ∨
    (∃ u < j, ∃ v < j, p.line v = Formula.imp (p.line u) (p.line j)) ∨
    (∃ u < j, p.line j = Formula.all (p.line u)) ∨
    (∃ u < j, ∃ b, (realize seed b).isB ∧ p.line j = replace b (p.line u))

private def Has {k : ℕ} (p : Proof (ax k)) (a : Fm) := ∃ i < p.L, p.line i = a
private def Ext {k : ℕ} (p q : Proof (ax k)) := ∀ ⦃a⦄, Has p a → Has q a

private theorem emit {k : ℕ} (q : Proof (ax k)) (a : Fm)
    (h : ax k a ∨ LogAx a ∨ (∃ b, Has q b ∧ Has q (imp b a)) ∨
      (∃ b, Has q b ∧ a = all b)) :
    ∃ z : Proof (ax k), Ext q z ∧ Has z a := by
  let f := fun i => if i < q.L then q.line i else a
  have v : ∀ j < q.L+1, ax k (f j) ∨ LogAx (f j) ∨
      (∃ u < j, ∃ w < j, f w = imp (f u) (f j)) ∨ (∃ u < j, f j = all (f u)) := by
    intro j hj
    by_cases u : j < q.L
    · simp only [f,ite_eq_left u]
      rcases q.valid j u with b|b|⟨x,hx,y,hy,e⟩|⟨x,hx,e⟩
      · exact .inl b
      · exact .inr (.inl b)
      · exact .inr (.inr (.inl ⟨x,hx,y,hy,by rw [ite_eq_left (hy.trans u),ite_eq_left (hx.trans u),e]⟩))
      · exact .inr (.inr (.inr ⟨x,hx,by rw [ite_eq_left (hx.trans u),e]⟩))
    · simp only [f,ite_eq_right u]
      rcases h with b|b|⟨b,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩|⟨b,⟨x,hx,ex⟩,e⟩
      · exact .inl b
      · exact .inr (.inl b)
      · exact .inr (.inr (.inl ⟨x,by omega,y,by omega,by rw [ite_eq_left hy,ite_eq_left hx,ex,ey]⟩))
      · exact .inr (.inr (.inr ⟨x,by omega,by rw [ite_eq_left hx,ex,e]⟩))
  refine ⟨⟨_,f,v⟩,?_,q.L,Nat.lt_succ_self _,ite_eq_right (Nat.lt_irrefl _)⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,Nat.lt_succ_of_lt hi,ite_eq_left hi⟩

private theorem simulate_guarded {p : Lines} {k : ℕ} (h : Guarded k p) (j : ℕ)
    (hj : j < p.L) (r : Pred2) (hr : r.val.isB) (q : Proof (ax k)) :
    ∃ z : Proof (ax k), Ext q z ∧ Has z (realize r (p.line j)) := by
  induction j using Nat.strong_induction_on generalizing r q with
  | h j ih =>
    rcases h j hj with a|⟨u,hu,v,hv,e⟩|⟨u,hu,e⟩|⟨u,hu,b,hb,e⟩
    · apply emit
      exact (initial_ok a hr).elim Or.inl (fun l => .inr (.inl l))
    · obtain ⟨z,hz,w⟩ := ih u hu (hu.trans hj) r hr q
      obtain ⟨y,hy,t⟩ := ih v hv (hv.trans hj) r hr z
      rw [e,realize] at t
      obtain ⟨x,hx,g⟩ := emit y (realize r (p.line j)) (.inr (.inr (.inl ⟨_,hy w,t⟩)))
      exact ⟨x,fun _ l => hx (hy (hz l)),g⟩
    · obtain ⟨z,hz,w⟩ := ih u hu (hu.trans hj) r hr q
      rw [e,realize]
      obtain ⟨x,hx,g⟩ := emit z (all (realize r (p.line u))) (.inr (.inr (.inr ⟨_,w,rfl⟩)))
      exact ⟨x,fun _ l => hx (hz l),g⟩
    · rw [e,replace_ok]
      apply ih u hu (hu.trans hj) _ _ q
      change ((realize r b).subst _).isB = true
      rw [isB_subst,← level_zero _ true,preserves_blocks hr,level_zero]
      exact hb

theorem plain_guarded {k : ℕ} (q : Proof (ax k)) : Guarded k (plain (forget q)) := by
  intro j hj
  rcases q.valid j hj with e|e|⟨u,hu,v,hv,e⟩|⟨u,hu,e⟩
  · exact .inl (.arithmetic (.inl e))
  · exact .inl (.arithmetic (.inr e))
  · exact .inr (.inl ⟨u,hu,v,hv,congrArg Formula.embed e⟩)
  · exact .inr (.inr (.inl ⟨u,hu,congrArg Formula.embed e⟩))

theorem guarded_conservative (k : ℕ) (a : Fm) :
    (∃ p : Lines, Guarded k p ∧ 0 < p.L ∧ p.line (p.L-1) = Formula.embed a) ↔
      ∃ q : Proof (ax k), 0 < q.L ∧ q.line (q.L-1) = a := by
  constructor
  · rintro ⟨p,h,l,e⟩
    let q : Proof (ax k) := ⟨0,fun _ => eq .zero .zero,by simp⟩
    obtain ⟨z,_,v⟩ := simulate_guarded h (p.L-1) (by omega) seed rfl q
    rw [e,realize_embed] at v
    obtain ⟨i,hi,w⟩ := v
    exact ⟨⟨i+1,z.line,fun j hj => z.valid j (by omega)⟩,Nat.succ_pos _,w⟩
  · rintro ⟨q,l,e⟩
    exact ⟨_,plain_guarded q,l,congrArg Formula.embed e⟩

end MetaGrowth.Hardy.PA.Fragment
