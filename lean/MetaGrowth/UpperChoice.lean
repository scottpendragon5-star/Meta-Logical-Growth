import MetaGrowth.UpperMatrix

/-! Solve the positive and negative matrices after the dummy variables
have been removed. The two witness choices are (0,y) and (1,z) in the
positive case. In the negative case the sign bits are exchanged. -/
namespace MetaGrowth.Hardy.PA.Upper.Rise
open Build Peak Fm Compact
variable {Γ : Ctx} {Δ : List F} {r a b p : F}

def gate (s : Bool) (r a b p : F) :=
  let ok := ((flag s).both r.not).either ((flag s).not.both (r.both b.not))
  let useP := ((flag s).both a).either ((flag s).not.both r)
  ok.either (useP.both p)

def S0 (l : Language) := (selY .zero).either (selZ l .one)
def S1 (l : Language) := (selY .one).either (selZ l .zero)

theorem normal (l : Language) (s : Bool) :
    M l s = gate s (R l).up.up (S0 l) (S1 l) bit := by
  apply Form.ext
  intro x
  simp only [M,core,selector,S0,S1,selY,selZ,gate,R,T,Form.arr,Form.not,Form.both,
    Form.either,E,fixed,Form.up,shift,plug_sub,Tm.subst]

theorem posIntro (h : ND Γ Δ (r.arr (a.both p))) :
    ND Γ Δ (gate true r a b p) := by
  apply ND.introH
  have hr' : ND Γ ((((flag true).both r.not).either
      ((flag true).not.both (r.both b.not))).not :: Δ) r :=
    ND.byContra (ND.inl (ND.pair truth.closed ND.here)) ND.here.more
  exact ND.pair (ND.inl (ND.pair truth.closed (h.more.mp hr').left)) (h.more.mp hr').right

theorem posElim (h : ND Γ Δ (gate true r a b p)) (hr : ND Γ Δ r) :
    ND Γ Δ (a.both p) := by
  let i := (flag true).both r.not
  let j := (flag true).not.both (r.both b.not)
  have u : ND Γ Δ (i.either j).not := by
    apply ND.notIntro (b := j)
    · exact ND.here.mp (ND.notIntro hr.more.more (ND.here (a := i)).right)
    · exact ND.notIntro truth.closed (ND.here (a := j)).left
  have v := h.mp u
  apply ND.pair _ v.right
  apply v.left.switch
  · exact (ND.here (a := (flag true).both a)).right
  · exact ND.absurd truth.closed (ND.here (a := (flag true).not.both r)).left _

theorem negIntro (hr : ND Γ Δ r) (g : ND Γ Δ (b.arr p)) :
    ND Γ Δ (gate false r a b p) := by
  let i := (flag false).both r.not
  let j := (flag false).not.both (r.both b.not)
  apply ND.introH
  have hb : ND Γ ((i.either j).not::Δ) b :=
    ND.byContra (ND.inr (ND.pair falsity.closed (ND.pair hr.more.more ND.here))) ND.here.more
  exact ND.pair (ND.inr (ND.pair falsity.closed hr.more)) (g.more.mp hb)

theorem negElim (h : ND Γ Δ (gate false r a b p)) (g : ND Γ Δ b) :
    ND Γ Δ (r.both p) := by
  let i := (flag false).both r.not
  let j := (flag false).not.both (r.both b.not)
  have v : ND Γ Δ (i.either j).not := by
    apply ND.notIntro (b := j)
    · exact ND.here.mp (ND.notIntro (ND.here (a := i)).left falsity.closed)
    · exact ND.notIntro g.more.more (ND.here (a := j)).right.right
  have u := h.mp v
  apply ND.pair _ u.right
  apply u.left.switch
  · exact ND.absurd (ND.here (a := (flag false).both a)).left falsity.closed _
  · exact (ND.here (a := (flag false).not.both r)).right

def chooseD (l : Language) (j d i k : Tm) :=
  ((E j i).both (E d (.var 1))).either ((E j k).both ((E d (.var 0)).both (T l)))

theorem eqRefl (t : Tm) : ND Γ Δ (E t t) := .logic (fun _ => .e1 _)

theorem makeY (l : Language) (h : ND Γ Δ ((R l).arr V.up)) :
    ND Γ Δ (M l true).someF.someF := by
  apply make_pos l .zero (.var 1) V.up zero_drop y_pos
  apply posIntro (r := R l) (a := chooseD l .zero (.var 1) .zero .one)
    (b := chooseD l .zero (.var 1) .one .zero) (p := V.up)
  exact ND.introH (ND.pair (ND.inl (ND.pair (eqRefl _) (eqRefl _))) (h.more.mp .here))

theorem one_drop : light (tcons .one Tm.var) := by
  intro i; cases i <;> simp [tcons,tw,Tm.size]

theorem makeZ (l : Language) (t : ND Γ Δ (T l)) (h : ND Γ Δ N) :
    ND Γ Δ (M l true).someF.someF := by
  apply make_pos l .one (.var 0) N one_drop (fun _ => rfl)
  exact posIntro (r := R l) (a := chooseD l .one (.var 0) .zero .one)
    (b := chooseD l .one (.var 0) .one .zero) (p := N)
    (ND.const (ND.pair (ND.inr (ND.pair (eqRefl _) (ND.pair (eqRefl _) t))) h))

theorem getY (l : Language) (h : ND Γ Δ (M l false).univ.univ) :
    ND Γ Δ ((R l).both N.up) :=
  negElim (r := R l) (a := chooseD l .one (.var 1) .zero .one)
    (b := chooseD l .one (.var 1) .one .zero) (p := N.up)
    (get_neg l .one (.var 1) N.up one_drop y_neg h)
    (ND.inl (ND.pair (eqRefl _) (eqRefl _)))

theorem getZ (l : Language) (h : ND Γ Δ (M l false).univ.univ) (t : ND Γ Δ (T l)) :
    ND Γ Δ V :=
  (negElim (r := R l) (a := chooseD l .zero (.var 0) .zero .one)
    (b := chooseD l .zero (.var 0) .one .zero) (p := V)
    (get_neg l .zero (.var 0) V zero_drop (fun _ => rfl) h)
    (ND.inr (ND.pair (eqRefl _) (ND.pair (eqRefl _) t)))).right

end MetaGrowth.Hardy.PA.Upper.Rise
