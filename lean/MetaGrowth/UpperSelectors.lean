import MetaGrowth.UpperPeak

/-! Eliminate a selector pair in PA. The first two positive-branch
pairs can be forced at a chosen argument. The remaining three pairs
can be discarded if the conclusion ignores both newly bound variables. -/
namespace MetaGrowth.Hardy.PA
open Fm Upper Build Quadratic

theorem identity_sub (a : Fm) : a.subst Tm.var = a := by
  have t (u : Tm) : u.subst Tm.var = u := by induction u <;> simp_all [Tm.subst]
  have hl : lift Tm.var = Tm.var := by funext i; cases i <;> rfl
  induction a <;> simp only [subst, *]

theorem shift_inst (a : Fm) (t : Tm) : a.shift.inst t = a := by
  unfold shift inst
  rw [fc]
  exact identity_sub a

theorem inst_self (a : Fm) : (a.subst (lift (fun v => Tm.var (v+1)))).inst (.var 0) = a := by
  unfold inst
  rw [fc]
  have e : (fun i => (lift (fun v => Tm.var (v+1)) i).subst (tcons (.var 0) Tm.var)) =
      Tm.var := by funext i; cases i <;> rfl
  rw [e,identity_sub]

theorem inst_shift_comm (a : Fm) (t : Tm) :
    (a.subst (lift (fun v => Tm.var (v+1)))).inst t.shift = (a.inst t).shift := by
  unfold inst shift
  rw [fc,fc]
  congr 1
  funext i; cases i <;> rfl

namespace Build
variable {X : Type} [Dag.Sharing X] {w : X → ℕ} {Γ : X → Fm → Prop} {Δ : List (Form w)}
  {a b c : Form w}

def Form.replace (a : Form w) (σ : ℕ → Tm) (h : light σ) : Form w :=
  ⟨fun x => (a.val x).subst σ,by
    refine ⟨?_,a.cost.2.sub σ⟩
    obtain ⟨k,hk⟩ := a.cost.1
    exact ⟨k,fun x => (Nat.succ_le_succ (light_weight _ h)).trans (hk x)⟩⟩

theorem zero_drop : light (tcons .zero Tm.var) := by
  intro i
  cases i <;> simp [tcons,tw,Tm.size]

theorem ND.closed (h : ND Γ [] a) : ND Γ Δ a := .prior h.exportScript

theorem ND.substitute (h : ND Γ Δ a) (e : ND Γ Δ c)
    (u : X → Fm) (s t : X → Tm)
    (he : ∀ x, c.val x = eq (s x) (t x))
    (hs : ∀ x, (u x).inst (s x) = a.val x)
    (ht : ∀ x, (u x).inst (t x) = b.val x) : ND Γ Δ b := by
  have ax : ND Γ Δ (c.arr (a.arr b)) := by
    apply ND.logic
    intro x
    change LogAx (imp (c.val x) (imp (a.val x) (b.val x)))
    rw [he,← hs,← ht]; exact .e2 _ _ _
  exact (ax.mp e).mp h

/-- Collapse the existential to the term forced by its equality. -/
theorem ND.forced {r : Form w} (h : ND Γ Δ ((c.arr r).both a).someF)
    (t : Tm) (test : ND Γ [] c)
    (he : ∀ x, r.val x = eq (.var 0) t.shift)
    (e : ∀ x, (a.val x).inst t = b.val x) : ND Γ Δ b := by
  apply h.unpack
  let A := (c.arr r).both a
  have f : ND Γ (A :: (b.not :: Δ).map Form.up) A := .here
  exact ND.substitute f.right (f.left.mp test.closed)
    (fun x => (a.val x).subst (lift (fun v => Tm.var (v+1))))
    (fun _ => .var 0) (fun _ => t.shift) he
    (fun x => inst_self _) (fun x => by rw [inst_shift_comm,e]; rfl)

/-- Ignore a pair when its body entails a result independent of both binders. -/
theorem ND.dropPair (h : ND Γ [] (a.arr b.up.up)) (c : Form w) :
    ND Γ [] ((c.both a).someF.univ.arr b) := by
  let R := (c.both a).someF
  have f : ND Γ [] (R.arr b.up) := by
    apply ND.introH
    apply ND.unpack (a := c.both a) ND.here
    exact h.closed.mp ND.here.right
  have g : ND Γ [] (R.arr b.up).univ := ND.gen (Δ := []) f
  let U := R.replace _ zero_drop
  have j : ND Γ [] (U.arr b) := g.spec (fun _ => .zero) (fun x => by
    change imp _ ((b.val x).shift.inst .zero) = _
    rw [shift_inst]; rfl)
  apply ND.introH
  exact j.more.mp (ND.spec (a := R) .here (fun _ => .zero) (fun _ => rfl))

theorem ND.takePair {r : Form w} (h : ND Γ Δ ((c.arr r).both a).someF.univ)
    (t : Tm) (ht : light (tcons t Tm.var))
    (hc : ND Γ [] (c.replace _ (light_lift ht)))
    (hr : ∀ x, r.val x = eq (.var 0) (.var 1))
    (e : ∀ x, ((a.val x).subst (lift (tcons t Tm.var))).inst t = b.val x) :
    ND Γ Δ b := by
  let f := lift (tcons t Tm.var)
  have hf := light_lift ht
  have g : ND Γ Δ (((c.replace f hf).arr (r.replace f hf)).both
      (a.replace f hf)).someF := h.spec (fun _ => t) (fun _ => rfl)
  apply g.forced t hc _ e
  intro x
  change (r.val x).subst f = _
  rw [hr]
  rfl

end Build
end MetaGrowth.Hardy.PA
