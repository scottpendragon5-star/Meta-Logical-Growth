import MetaGrowth.UpperChoice

/-! The complete polarity induction and normalization of the positive
jump, as uniform PA derivations using only the previous polarity law. -/
namespace MetaGrowth.Hardy.PA.Upper.Rise
open Build Fm Compact Peak
variable {Γ : Ctx} {Δ : List F}

theorem polar_at (h : ND Γ [] pol) (t : Tm) (p n : F)
    (hp : ∀ x, posAt x t = p.val x) (hn : ∀ x, negAt x t = n.val x) :
    IffPA Γ n p.not := by
  have u : ND Γ [] ((p.not.arr n).both (n.arr p.not)) := by
    apply h.spec (fun _ => t)
    intro x
    unfold negAt at hn
    unfold posAt at hp
    simp only [V,N,pos,posAt,negAt,Form.both,Form.not,Form.arr,inst,subst,plug_sub,
      Tm.subst,tcons,hp,hn]
  exact ⟨u.right,u.left⟩

theorem atZ (h : ND Γ [] pol) : IffPA Γ N V.not :=
  polar_at h (.var 0) _ _ (fun _ => rfl) (fun _ => rfl)

theorem atY (h : ND Γ [] pol) : IffPA Γ N.up V.up.not :=
  polar_at h (.var 1) _ _ y_pos y_neg

theorem atZ2 (h : ND Γ [] pol) : IffPA Γ N.up.up V.up.up.not := by
  apply polar_at h (.var 2) <;> intro x <;>
    simp only [V,N,pos,posAt,negAt,Form.up,shift,plug_sub,Tm.subst]

theorem atY2 (h : ND Γ [] pol) : IffPA Γ N.up.up.up V.up.up.up.not := by
  apply polar_at h (.var 3) <;> intro x <;>
    simp only [V,N,pos,posAt,negAt,Form.up,shift,plug_sub,Tm.subst]

theorem positive_in (l : Language) (h : ND Γ [] pol) (g : ND Γ Δ (outcome l)) :
    ND Γ Δ (M l true).someF.someF := by
  have casesR : ND Γ Δ ((R l).either (R l).not) := ND.refl _
  apply casesR.switch
  · apply (g.more.mp ND.here).switch
    · exact makeY l ND.here.const
    · have u := ND.here (Γ := Γ) (a := (T l).both V.not) (Δ := R l :: Δ)
      exact makeZ l u.left ((atZ h).2.closed.mp u.right)
  · exact makeY l (ND.introH (ND.absurd ND.here ND.here.more _))

theorem positive_out (l : Language) (h : ND Γ [] pol)
    (g : ND Γ Δ (M l true).someF.someF) : ND Γ Δ (outcome l) := by
  apply g.unpack
  apply ND.unpack (a := M l true) ND.here
  rw [normal]
  let m := gate true (R l).up.up (S0 l) (S1 l) bit
  let D := (outcome l).up.not.up :: m.someF.up ::
    (outcome l).not.up.up :: (Δ.map Form.up).map Form.up
  change ND Γ (m :: D) ((R l).up.up.arr (V.up.up.up.either ((T l).up.up.both V.up.up.not)))
  apply ND.introH
  have pick : ND Γ ((R l).up.up :: m :: D) ((S0 l).both bit) :=
    posElim (b := S1 l) ND.here.more ND.here
  apply pick.left.switch
  · exact ND.inl ((useY .zero V rfl (fun _ => rfl) ND.here).1 pick.right.more)
  · have s := ND.here (Γ := Γ) (a := selZ l .one) (Δ := (R l).up.up :: m :: D)
    have n := (useZ l .one N rfl (fun _ => rfl) s).1 pick.right.more
    exact ND.inr (ND.pair s.right.right ((atZ2 h).1.closed.mp n))

theorem negative_out (l : Language) (h : ND Γ [] pol)
    (g : ND Γ Δ (M l false).univ.univ) : ND Γ Δ (outcome l).not := by
  have y := getY l g
  have no := (atY h).1.closed.mp y.right
  apply ND.notIntro (b := V.up)
  · apply (ND.here (a := outcome l) |>.mp y.left.more).switch
    · exact ND.here
    · have k := ND.here (Γ := Γ) (a := (T l).both V.not) (Δ := outcome l :: Δ)
      exact ND.absurd (getZ l g.more.more k.left) k.right _
  · exact no.more

theorem negative_in (l : Language) (h : ND Γ [] pol)
    (g : ND Γ Δ (outcome l).not) : ND Γ Δ (M l false).univ.univ := by
  have f : ND Γ [(outcome l).not] (M l false).univ.univ := by
    apply ND.gen
    apply ND.gen
    rw [normal]
    let y := V.up.up.up
    let z := V.up.up
    let t := (T l).up.up
    let r := (R l).up.up
    let e := (r.arr (y.either (t.both z.not))).not
    have no : ND Γ [e] e := .here
    have hr : ND Γ [e] r :=
      ND.byContra (ND.introH (ND.absurd ND.here ND.here.more _)) no.more
    have ny : ND Γ [e] y.not := ND.notIntro (ND.const (ND.inl ND.here)) no.more
    have tz : ND Γ [e] (t.arr z) :=
      ND.introH (ND.byContra (ND.const (ND.inr (ND.pair ND.here.more ND.here))) no.more.more)
    apply negIntro hr
    apply ND.introH
    apply (ND.here (Γ := Γ) (a := S1 l) (Δ := [e])).switch
    · exact (useY .one N rfl (fun _ => rfl) ND.here).2
        ((atY2 h).2.closed.mp ny.more.more)
    · have s : ND Γ [selZ l .zero,S1 l,e] (selZ l .zero) := .here
      exact (useZ l .zero V rfl (fun _ => rfl) s).2 (tz.more.more.mp s.right.right)
  exact (ND.introH f).closed.mp g

def ordinary (l : Language) := (outcome l).someF.univ.univ

theorem positive_eq (l : Language) (h : ND Γ [] pol) :
    IffPA Γ (atSign l true) (ordinary l) := by
  have e : IffPA Γ (M l true).someF.someF (outcome l) :=
    ⟨ND.introH (positive_out l h ND.here),ND.introH (positive_in l h ND.here)⟩
  exact (prefix_eq l true).trans e.someF.univ.univ

theorem negative_eq (l : Language) (h : ND Γ [] pol) :
    IffPA Γ (atSign l false) (ordinary l).not := by
  have e : IffPA Γ (M l false).univ.univ (outcome l).not :=
    ⟨ND.introH (negative_out l h ND.here),ND.introH (negative_in l h ND.here)⟩
  exact (prefix_eq l false).trans e.dualAll.dualSome.dualSome

theorem polarity_step (l : Language) (h : ND Γ [] pol) :
    ND Γ [] ((((atSign l true).not.arr (atSign l false)).both
      ((atSign l false).arr (atSign l true).not)).univ) := by
  have e := (negative_eq l h).trans (positive_eq l h).not.symm
  exact ND.gen (Δ := []) (ND.pair e.2 e.1)

theorem polarity_script (l : Language) :
    Script price (fun p a => a = hyp p) (fun p => hyp (next l p)) :=
  (polarity_step (Γ := fun p a => a = hyp p) l (.prior (.ref (fun _ => rfl)))).exportScript

end MetaGrowth.Hardy.PA.Upper.Rise
