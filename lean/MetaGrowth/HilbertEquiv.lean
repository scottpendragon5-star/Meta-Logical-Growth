import MetaGrowth.UpperInitial

/-! Uniform equivalences inside the original Hilbert calculus.
A dummy variable can be inserted below a binder without a dependency
on the depth of the predicate substituted into the formula. -/
namespace MetaGrowth.Hardy.PA.Build
open Fm Quadratic
variable {X : Type} [Dag.Sharing X] {w : X → ℕ} {Γ : X → Fm → Prop} {Δ : List (Form w)}
  {a b c d : Form w}

def inc : ℕ → Tm := fun i => .var (i+1)
def Form.skip (a : Form w) : Form w :=
  ⟨fun x => (a.val x).subst (lift inc),by
    refine ⟨?_,a.cost.2.sub (lift inc)⟩
    obtain ⟨k,h⟩ := a.univ.up.cost.1
    refine ⟨k,fun x => ?_⟩
    exact (Nat.le_succ _).trans (h x)⟩

def Form.skip2 (a : Form w) : Form w :=
  ⟨fun x => (a.val x).subst (lift (lift inc)),by
    refine ⟨?_,a.cost.2.sub (lift (lift inc))⟩
    obtain ⟨k,h⟩ := a.univ.skip.cost.1
    exact ⟨k,fun x => (Nat.le_succ _).trans (h x)⟩⟩

theorem ND.reopen (h : ND Γ Δ a.univ.up) : ND Γ Δ a :=
  ND.spec (a := a.skip) h (fun _ => .var 0) (fun _ => inst_self _)

theorem ND.closeSome (h : ND Γ Δ a) : ND Γ Δ a.someF.up :=
  ND.witness (a := a.skip) h (fun _ => .var 0) (fun _ => inst_self _)

theorem ND.dne (h : ND Γ Δ a.not.not) : ND Γ Δ a :=
  byContra (a := a.not) here h.more

theorem ND.dni (h : ND Γ Δ a) : ND Γ Δ a.not.not :=
  notIntro h.more here

theorem ND.contra (f : ND Γ [] (a.arr b)) : ND Γ [] (b.not.arr a.not) :=
  introH (notIntro (f.closed.mp here) here.more)

theorem ND.mapAll (h : ND Γ [] (a.arr b)) : ND Γ [] (a.univ.arr b.univ) :=
  introH (gen (h.closed.mp (reopen here)))

theorem ND.mapSome (h : ND Γ [] (a.arr b)) : ND Γ [] (a.someF.arr b.someF) :=
  contra (mapAll (contra h))

def IffPA (Γ : X → Fm → Prop) (a b : Form w) :=
  ND Γ [] (a.arr b) ∧ ND Γ [] (b.arr a)

namespace IffPA
theorem refl (a : Form w) : IffPA Γ a a := ⟨ND.refl _,ND.refl _⟩

theorem symm (h : IffPA Γ a b) : IffPA Γ b a := ⟨h.2,h.1⟩

theorem trans (h : IffPA Γ a b) (g : IffPA Γ b c) : IffPA Γ a c :=
  ⟨ND.introH (g.1.closed.mp (h.1.closed.mp ND.here)),
   ND.introH (h.2.closed.mp (g.2.closed.mp ND.here))⟩

theorem not (h : IffPA Γ a b) : IffPA Γ a.not b.not := ⟨h.2.contra,h.1.contra⟩
theorem univ (h : IffPA Γ a b) : IffPA Γ a.univ b.univ := ⟨h.1.mapAll,h.2.mapAll⟩
theorem someF (h : IffPA Γ a b) : IffPA Γ a.someF b.someF := ⟨h.1.mapSome,h.2.mapSome⟩

theorem arr (h : IffPA Γ a b) (k : IffPA Γ c d) :
    IffPA Γ (a.arr c) (b.arr d) := by
  constructor
  · apply ND.introH; apply ND.introH
    exact k.1.closed.mp (ND.here.more.mp (h.2.closed.mp ND.here))
  · apply ND.introH; apply ND.introH
    exact k.2.closed.mp (ND.here.more.mp (h.1.closed.mp ND.here))

theorem both (h : IffPA Γ a b) (k : IffPA Γ c d) :
    IffPA Γ (a.both c) (b.both d) := (h.arr k.not).not

theorem flip (h : IffPA Γ a b.not) : IffPA Γ b a.not :=
  ⟨h.1.contra |> fun g => ND.introH (g.closed.mp ND.here.dni),
    ND.introH (h.2.contra.closed.mp ND.here).dne⟩

theorem doubleNeg (a : Form w) : IffPA Γ a.not.not a :=
  ⟨ND.introH ND.here.dne,ND.introH ND.here.dni⟩

theorem dualAll (h : IffPA Γ a b.not) : IffPA Γ a.univ b.someF.not :=
  h.univ.trans (doubleNeg _).symm

theorem dualSome (h : IffPA Γ a b.not) : IffPA Γ a.someF b.univ.not :=
  (h.not.trans (doubleNeg _)).univ.not

end IffPA

def equalPair (hw : ∀ x, 1 ≤ w x) := fixedF hw (eq (.var 0) (.var 1))
def Form.pick (a c : Form w) (hw : ∀ x, 1 ≤ w x) :=
  ((c.arr (equalPair hw)).both a).someF.univ

theorem pick_all (hw : ∀ x, 1 ≤ w x) (test : ND Γ [] c)
    (hc : ∀ x σ, (c.val x).subst σ = c.val x) (a : Form w) :
    IffPA Γ (a.skip.pick c hw) a.univ := by
  constructor
  · apply ND.introH
    apply ND.gen
    have te : ND Γ [] (c.skip2.replace _ (Upper.light_lift
        (show Upper.light (tcons (.var 0) Tm.var) by intro i; cases i <;> simp [tcons,tw,Tm.size]))) := by
      convert test using 1
      apply Form.ext; intro x
      simp only [Form.replace,Form.skip2,hc]
    have p : ND Γ [(a.skip.pick c hw).up] ((c.skip2.arr (equalPair hw)).both
        a.skip.skip2).someF.univ := ND.here
    apply ND.takePair p (.var 0) (by intro i; cases i <;> simp [tcons,tw,Tm.size]) te (fun _ => rfl)
    intro x
    change (((a.val x).subst _).subst _ |>.subst _).inst _ = _
    unfold inst
    rw [fc,fc,fc]
    refine (subst_congr _ (σ' := Tm.var) ?_).trans (identity_sub _)
    intro i _; cases i <;> rfl
  · apply ND.introH
    apply ND.gen
    have v : ND Γ [a.univ.up] a := ND.reopen ND.here
    apply ND.witness (ND.pair (ND.const (a := c) (ND.logic
      (a := fixedF hw (eq (.var 0) (.var 0))) (fun _ => .e1 _))) v) (fun _ => .var 0)
    intro x
    simp only [Form.both,Form.not,Form.arr,Form.skip,equalPair,fixedF,inst,subst,Tm.subst,
      tcons,hc]
    rw [show ((a.val x).subst (lift inc)).subst (tcons (.var 0) Tm.var) = a.val x from inst_self _]

theorem pick_some (hw : ∀ x, 1 ≤ w x) (test : ND Γ [] c.not)
    (a : Form w) :
    IffPA Γ (a.skip.pick c hw) a.someF := by
  constructor
  · apply ND.dropPair
    apply ND.introH
    exact ND.witness (a := a.skip.skip) (ND.here (a := a.skip)) (fun _ => .var 0) (fun _ => inst_self _)
  · apply ND.introH
    apply ND.gen
    apply ND.unpack (a := a.skip) (ND.here (a := a.someF.up))
    let q := (c.arr (equalPair hw)).both a.skip
    let d := a.skip :: [q.someF.not.up,a.someF.up.up]
    have p : ND Γ d (c.arr (fixedF hw (eq (.var 0) (.var 1)))) :=
      ND.introH (ND.absurd ND.here test.closed _)
    apply ND.witness (a := q.skip) (ND.pair p ND.here) (fun _ => .var 0)
    intro x
    exact inst_self _

end MetaGrowth.Hardy.PA.Build
