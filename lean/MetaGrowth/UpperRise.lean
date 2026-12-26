import MetaGrowth.UpperPolarity

/-!
# From an ordinary Gentzen step to the compact step

Only the progressiveness proof for the usual jump is taken as input.
All changes of quantifier prefix, polarity and representation below
are proved in the costed Hilbert calculus.
-/
namespace MetaGrowth.Hardy.PA.Upper.Rise
open Build Fm Compact Peak
variable {Γ : Ctx}

/-- Moving a witness for failure of an antecedent across an implication.
The quantified domain is inhabited by 0. -/
theorem counterexample (r p t v : F) :
    IffPA Γ (r.up.arr (p.up.either (t.both v.not))).someF
      (r.arr ((t.arr v).univ.arr p)) := by
  let A := r.up.arr (p.up.either (t.both v.not))
  let B := r.arr ((t.arr v).univ.arr p)
  constructor
  · apply ND.introH
    apply ND.unpack (a := A) ND.here
    let D := [A,B.not.up,A.someF.up]
    change ND Γ D (r.up.arr ((t.arr v).univ.up.arr p.up))
    apply ND.introH
    apply ND.introH
    have h : ND Γ [(t.arr v).univ.up,r.up,A,B.not.up,A.someF.up] A := ND.here.more.more
    have u := h.mp ND.here.more
    apply u.switch
    · exact ND.here
    · have f := ND.here (Γ := Γ) (a := t.both v.not)
        (Δ := (t.arr v).univ.up :: r.up :: D)
      exact ND.absurd ((ND.reopen ND.here).more.mp f.left) f.right _
  · have hr : ND Γ [] (A.not.arr r.up) :=
      ND.introH (ND.byContra (ND.introH (ND.absurd ND.here ND.here.more _)) ND.here.more)
    have hp : ND Γ [] (A.not.arr p.up.not) :=
      ND.introH (ND.notIntro (ND.const (ND.inl ND.here)) ND.here.more)
    have ht : ND Γ [] (A.not.arr (t.arr v)) :=
      ND.introH (ND.introH
        (ND.byContra (ND.const (ND.inr (ND.pair ND.here.more ND.here))) ND.here.more.more))
    apply ND.introH
    have h : ND Γ [A.someF.not,B] A.not.univ := ND.here.dne
    have r0 : ND Γ [A.someF.not,B] r :=
      (hr.mapAll.closed.mp h).spec (fun _ => .zero) (fun _ => shift_inst _ _)
    have p0 : ND Γ [A.someF.not,B] p.not :=
      (hp.mapAll.closed.mp h).spec (fun _ => .zero) (fun x => congrArg neg (shift_inst _ _))
    exact ND.byContra ((ND.here.more.mp r0).mp (ht.mapAll.closed.mp h)) p0

/-- The plain jump has two occurrences of the previous positive
predicate, with no selector bits. b = 1 in the descent uses the
additional tower case; the ascent needs the full ordinal comparison. -/
def jump (l : Language) : F :=
  let r := fixed (plug l.right (.var 0) (.var 1) (.var 2))
  (r.arr (((T l).arr V).univ.arr V)).univ.univ

theorem ordinary_jump (l : Language) : IffPA Γ (ordinary l) (jump l) := by
  let r := fixed (plug l.right (.var 0) (.var 1) (.var 2))
  have hr : R l = r.up := by
    apply Form.ext
    intro x
    simp only [R,r,fixed,Form.up,shift,plug_sub,Tm.subst]
  unfold ordinary outcome
  rw [hr]
  exact (counterexample _ _ _ _).univ.univ

def progression (l : Language) (a : F) : F :=
  let d := fixed (plug l.domain (.var 0) .zero .zero)
  let t := fixed (plug l.left (.var 0) (.var 1) .zero)
  (d.arr ((t.arr a).univ.arr a)).univ

theorem transport (l : Language) {a b : F} (h : IffPA Γ a b) :
    IffPA Γ (progression l a) (progression l b) :=
  ((IffPA.refl _).arr (((IffPA.refl _).arr h).univ.arr h)).univ

/-- A pure unary-predicate arithmetic obligation. Its reference is only
progressiveness of the previous positive predicate. -/
def GentzenProof (l : Language) :=
  Script price (fun p a => a = prog l p) (progression l (jump l)).val

theorem liftScript {X : Type} [Dag.Sharing X] {w : X → ℕ} {G H : X → Fm → Prop} {a : X → Fm}
    (s : Script w G a)
    (f : ∀ b : X → Fm, (∀ x, G x (b x)) → Script w H b) : Script w H a := by
  induction s with
  | ref h => exact f _ h
  | logic l h => exact .logic l h
  | pa l h => exact .pa l h
  | mp _ _ l ih ik => exact .mp ih ik l
  | gen _ l ih => exact .gen ih l

theorem compact_step (l : Language) (g : GentzenProof l) :
    Script price (fun p a => a = state l p) (fun p => state l (next l p)) := by
  let G := fun p a => a = state l p
  have s : ND G [] (pol.both (progression l V)) := .prior (.ref (fun _ => rfl))
  have gj : ND G [] (progression l (jump l)) := by
    apply ND.prior
    refine liftScript g ?_
    intro b hb
    rw [funext hb]
    exact s.right.exportScript
  have eqn := (positive_eq l s.left).trans (ordinary_jump l)
  have h := (transport l eqn).2.mp gj
  exact ((polarity_step l s.left).pair h).exportScript

end MetaGrowth.Hardy.PA.Upper.Rise
