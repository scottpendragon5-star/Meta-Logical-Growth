import MetaGrowth.UpperPrefix

/-! Elimination and introduction at both witness locations of the matrix.
All formulas below are families over the previous two-slot predicate. -/
namespace MetaGrowth.Hardy.PA.Upper.Rise
open Build Peak Fm Compact
variable {Γ : Ctx} {Δ : List F} {a b c : F}

def R (l : Language) := fixed (plug l.right (.var 1) (.var 2) (.var 3))
def T (l : Language) := fixed (plug l.left (.var 0) (.var 2) .zero)
def outcome (l : Language) := (R l).arr (V.up.either ((T l).both V.not))
def selY (k : Tm) := (E (.var 1) k).both (E (.var 0) (.var 3))
def selZ (l : Language) (k : Tm) :=
  (E (.var 1) k).both ((E (.var 0) (.var 2)).both (T l).up.up)

def mask (l : Language) (s : Bool) (j d : Tm) (p : F) :=
  let choose := fun i k => ((E j i).both (E d (.var 1))).either
    ((E j k).both ((E d (.var 0)).both (T l)))
  let accept := ((flag s).both (R l).not).either
    ((flag s).not.both ((R l).both (choose .one .zero).not))
  let useP := ((flag s).both (choose .zero .one)).either ((flag s).not.both (R l))
  accept.either (useP.both p)

def M (l : Language) (s : Bool) := core l s 2 3 4 5

theorem shift_term (t u : Tm) : t.shift.subst (tcons u Tm.var) = t := by
  unfold Tm.shift
  rw [Quadratic.tc]
  have ti (a : Tm) : a.subst Tm.var = a := by induction a <;> simp_all [Tm.subst]
  exact ti t

theorem mask_inst (l : Language) (s : Bool) (j d : Tm) (p : F)
    (hp : ∀ x : Pred2, plug x.val d .zero j = p.val x) (x : Pred2) :
    (((M l s).val x).subst (lift (tcons j Tm.var))).inst d = (mask l s j d p).val x := by
  cases s <;>
    simp only [M,core,selector,E,fixed,Form.both,Form.either,Form.not,Form.arr,flag,bit,
      mask,T,R,Bool.false_eq_true,↓reduceIte,inst,subst,Tm.subst,plug_sub,lift,tcons,shift_term,hp]

theorem make_pos (l : Language) (j d : Tm) (p : F)
    (hj : light (tcons j Tm.var))
    (hp : ∀ x : Pred2, plug x.val d .zero j = p.val x)
    (h : ND Γ Δ (mask l true j d p)) : ND Γ Δ (M l true).someF.someF := by
  let u := (M l true).replace _ (light_lift hj)
  have w : ND Γ Δ u.someF := ND.witness h (fun _ => d) (mask_inst l true j d p hp)
  exact ND.witness w (fun _ => j) (fun _ => rfl)

theorem get_neg (l : Language) (j d : Tm) (p : F)
    (hj : light (tcons j Tm.var))
    (hp : ∀ x : Pred2, plug x.val d .zero j = p.val x)
    (h : ND Γ Δ (M l false).univ.univ) : ND Γ Δ (mask l false j d p) := by
  let u := (M l false).replace _ (light_lift hj)
  have g : ND Γ Δ u.univ := h.spec (fun _ => j) (fun _ => rfl)
  exact g.spec (fun _ => d) (mask_inst l false j d p hp)

theorem y_pos (x : Pred2) : plug x.val (.var 1) .zero .zero = V.up.val x := by
  simp only [V,pos,posAt,Form.up,shift,plug_sub,Tm.subst]

theorem y_neg (x : Pred2) : plug x.val (.var 1) .zero .one = N.up.val x := by
  simp only [N,negAt,Form.up,shift,plug_sub,Tm.subst]

theorem eqSymm {s t : Tm} (h : ND Γ Δ (E s t)) : ND Γ Δ (E t s) := by
  have ax : ND Γ Δ ((E s t).arr ((E s s).arr (E t s))) :=
    .logic (fun _ => by
      have q := LogAx.e2 (eq (.var 0) s.shift) s t
      simp only [inst,subst,Tm.subst,tcons,shift_term] at q
      exact q)
  exact (ax.mp h).mp (.logic (fun _ => .e1 _))

theorem replaceBoth (j d : Tm) (p q : F)
    (mt : ∀ x : Pred2, plug x.val (.var 0) .zero j = p.val x)
    (toD : ∀ x : Pred2, plug x.val d .zero j = q.val x)
    (h : ND Γ Δ (E (.var 1) j)) (e : ND Γ Δ (E (.var 0) d)) :
    (ND Γ Δ bit → ND Γ Δ q) ∧ (ND Γ Δ q → ND Γ Δ bit) := by
  let u := fun x : Pred2 => plug x.val (.var 1) .zero (.var 0)
  let v := fun x : Pred2 => plug x.val (.var 0) .zero j.shift
  have e1 (x : Pred2) : (u x).inst (.var 1) = bit.val x := by
    simp only [u,inst,plug_sub,Tm.subst,tcons,bit]
  have e2 (x : Pred2) : (u x).inst j = p.val x := by
    simp only [u,inst,plug_sub,Tm.subst,tcons,mt]
  have e3 (x : Pred2) : (v x).inst (.var 0) = p.val x := by
    simp only [v,inst,plug_sub,Tm.subst,tcons]
    rw [shift_term,mt]
  have e4 (x : Pred2) : (v x).inst d = q.val x := by
    simp only [v,inst,plug_sub,Tm.subst,tcons]
    rw [shift_term,toD]
  constructor
  · intro r
    have t : ND Γ Δ p := r.substitute h u _ _ (fun _ => rfl) e1 e2
    exact t.substitute e v _ _ (fun _ => rfl) e3 e4
  · intro r
    have t : ND Γ Δ p := r.substitute (eqSymm e) v _ _ (fun _ => rfl) e4 e3
    exact t.substitute (eqSymm h) u _ _ (fun _ => rfl) e2 e1

theorem useY (j : Tm) (p : F) (hj : j.shift = j) (mt : ∀ x : Pred2, plug x.val (.var 0) .zero j = p.val x)
    (h : ND Γ Δ (selY j)) :
    (ND Γ Δ bit → ND Γ Δ p.up.up.up) ∧ (ND Γ Δ p.up.up.up → ND Γ Δ bit) := by
  apply replaceBoth j (.var 3) p _ mt _ h.left h.right
  intro x
  simp only [Form.up,shift,← mt,plug_sub,Tm.subst]
  change plug _ _ _ j = plug _ _ _ j.shift.shift.shift
  rw [hj,hj,hj]

theorem useZ (l : Language) (j : Tm) (p : F) (hj : j.shift = j)
    (mt : ∀ x : Pred2, plug x.val (.var 0) .zero j = p.val x)
    (h : ND Γ Δ (selZ l j)) :
    (ND Γ Δ bit → ND Γ Δ p.up.up) ∧ (ND Γ Δ p.up.up → ND Γ Δ bit) := by
  apply replaceBoth j (.var 2) p _ mt _ h.left h.right.left
  intro x
  simp only [Form.up,shift,← mt,plug_sub,Tm.subst]
  change plug _ _ _ j = plug _ _ _ j.shift.shift
  rw [hj,hj]

end MetaGrowth.Hardy.PA.Upper.Rise
