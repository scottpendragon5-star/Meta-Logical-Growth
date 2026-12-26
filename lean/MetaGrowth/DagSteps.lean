import MetaGrowth.UpperPack

/-! Uniform cost of one compact jump and of closed addresses.
Only the predicate tail and the numeral may depend on the stage. -/
namespace MetaGrowth.Hardy.PA.Upper
open Build Compact Fm Dag

variable {X : Type} {R : Dag.Domain X} {a : X → Fm}

def twiceLift (σ : ℕ → Tm) := lift (lift σ)

theorem pick_local (i : ℕ) (b : Bool) (σ : ℕ → Tm)
    (h : BF R (fun x => (a x).subst (twiceLift σ))) :
    BF R (fun x => (pick i b (a x)).subst σ) :=
  (((((BF.const _).arr h.not).not.not).univ).not).univ

def underTen (σ : ℕ → Tm) :=
  twiceLift (twiceLift (twiceLift (twiceLift (twiceLift σ))))

theorem step_local (g : Data) (σ : ℕ → Tm)
    (h : BF R (fun x => (a x).subst (underTen σ))) :
    BF R (fun x => (step g (a x)).subst σ) := by
  unfold step bind5
  apply pick_local
  apply pick_local
  apply pick_local
  apply pick_local
  apply pick_local
  exact (BF.const _).arr ((BF.const _).arr h.not).not

theorem next_local (l : Language) :
    LocalCost (fun p : Pred2 => (next l p).val) := by
  intro S hs σ
  exact step_local (a := Subtype.val) (syntaxData l) σ (pred_local S hs _)

theorem at_local (x y z : Tm) :
    LocalCost (fun p : Pred2 => plug p.val x y z) :=
  pred_local.sub (tcons x (tcons y (tcons z (fun _ => .zero))))

theorem next_at_local (l : Language) (x y z : Tm) :
    LocalCost (fun p : Pred2 => plug (next l p).val x y z) :=
  (next_local l).sub (tcons x (tcons y (tcons z (fun _ => .zero))))

abbrev Pairs := Pred2 × ℕ

theorem addr_local {S : Dag.Domain Pairs} (h : Sharing.good S) :
    BT S (fun x => address x.2) :=
  BT.plus h.2 h.2

theorem addr_succ_local {S : Dag.Domain Pairs} (h : Sharing.good S) :
    BT S (fun x => address (x.2+1)) := by
  have a := BT.plus h.2 (.const .one)
  exact a.plus a

/-- Substituting a stored closed address into a fixed guard only
requires adding the constructor occurrences in the guard itself. -/
theorem fixed_sub_local {S : Dag.Domain Pairs} (h : Sharing.good S) (f : Fm)
    (σ : Pairs → ℕ → Tm) (hs : ∀ i, (∃ t, ∀ x, σ x i = t) ∨ (∀ x, σ x i = address x.2)) :
    BF S (fun x => f.subst (σ x)) := by
  apply subst_local
  intro i τ
  rcases hs i with ⟨t,he⟩|he
  · simp only [he]; exact BT.const _
  · simp only [he,address_sub]; exact addr_local h

theorem limit_local (r : Fm) (y b : Tm) :
    LocalCost (fun x : Pairs => plug r y b (address x.2)) := by
  intro S h σ
  simp only [plug_sub,address_sub]
  apply fixed_sub_local h r
  intro i
  match i with
  | 0 | 1 | _+3 => exact .inl ⟨_,fun _ => rfl⟩
  | 2 => exact .inr (fun _ => rfl)

end MetaGrowth.Hardy.PA.Upper
