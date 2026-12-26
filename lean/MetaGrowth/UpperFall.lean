import MetaGrowth.UpperJumpOut

/-!
# A fixed Hilbert derivation of the descent step

At b = 0 (ordinal code 1) and a = ω_i (code i+i), the jump's upper
comparison includes all notations below ω_(i+1). This case of the
comparison is exposed by one extra disjunct. UpperRoutes supplies the
raw right predicate for the ascent.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Build Fm Compact

def twice (t : Tm) := Tm.add t t
def after (t : Tm) := twice (.add t .one)

/-- Free variables 0,1,2 are the notation y, the base b and exponent a.
Under the two existential quantifiers they shift to 2,3,4. -/
def towerCase (lower : Fm) : Fm :=
  conj (eq (.var 1) .one)
    (exs (conj (eq (.var 3) (twice (.var 0)))
      (exs (conj (eq (.var 0) (after (.var 1))) (plug lower (.var 2) (.var 0) .zero)))))

def withTower (l : Language) : Language :=
  {l with right := disj (towerCase (frame l).left) l.right}

def guarded (l : Language) := frame (withTower l)

namespace Fall

def ctx (l : Language) (x : X) (a : Fm) :=
  a = state l x.1 ∨ a = down l (next l x.1) x.2

def inputEq : F := ⟨fun x => eq (.var 0) (address x.2),by
  refine ⟨?_,by
    intro R h σ
    simp only [subst,address_sub]
    exact (Dag.BT.const _).equal (addr_local h)⟩
  refine ⟨6,fun x => ?_⟩
  simp only [wt,tw,address_weight,pairPrice,price]; omega⟩

def outEq : F := ⟨fun x => eq (.var 0) (address (x.2+1)),by
  refine ⟨?_,by
    intro R h σ
    simp only [subst,address_sub]
    exact (Dag.BT.const _).equal (addr_succ_local h)⟩
  refine ⟨10,fun x => ?_⟩
  simp only [wt,tw,address_weight,pairPrice,price]; omega⟩

def diagonal : F := ⟨fun x => eq (address x.2) (address x.2),by
  refine ⟨?_,by
    intro R h σ
    simp only [subst,address_sub]
    exact (addr_local h).equal (addr_local h)⟩
  refine ⟨8,fun x => ?_⟩
  simp only [wt,address_weight,pairPrice,price]; omega⟩

def nextV (l : Language) : F :=
  pred ⟨fun p => posAt (next l p) (.var 0),by
    refine ⟨?_,next_at_local l (.var 0) .zero .zero⟩
    let g := syntaxData l
    let d := wt (accept g) + wt (usePrev g) + 124
    refine ⟨d,fun p => (Nat.succ_le_succ (pos_cost (next l p))).trans ?_⟩
    change wt (step g p.val) + 1 ≤ d * (wt p.val + 1)
    rw [step_weight,Nat.mul_succ]
    have := Nat.mul_le_mul_right (wt p.val) (by unfold d; omega : 1 ≤ d)
    rw [Nat.one_mul] at this
    unfold d at *
    omega⟩

theorem next_jump (l : Language) : ND (ctx l) [] (body5 l) := by
  have h : ND (ctx l) [] (inputEq.arr (nextV l)).univ :=
    .prior (.ref (fun _ => .inr rfl))
  have hd : ND (ctx l) [] diagonal := .logic (fun _ => .e1 _)
  apply ND.mp (p := diagonal) _ hd
  apply h.spec (fun x => address x.2)
  intro x
  change (imp (eq (.var 0) (address x.2)) (posAt (next l x.1) (.var 0))).inst _ =
    imp _ ((body5 l).val x)
  rw [← expand]
  simp only [inst,subst,posAt,plug_sub,address_sub,Tm.subst,tcons,diagonal]

def belowAt (l : Language) := fixed (plug l.left (.var 0) (.var 1) .zero)
def domAt (l : Language) := fixed (plug l.domain (.var 0) .zero .zero)

theorem prog_here (l : Language) :
    ND (ctx l) [] ((domAt l).arr (((belowAt l).arr V).univ.arr V)) := by
  have s : ND (ctx l) [] ((pred Peak.pol).both (pred (Peak.progBody l)).univ) :=
    .prior (.ref (fun _ => .inl rfl))
  apply s.right.spec (fun _ => .var 0)
  intro x
  simp only [pred,Peak.progBody,Peak.dom,Peak.segment,Peak.ltAt,Peak.fixed,Peak.V,Peak.pos,
    posAt,Form.arr,Form.univ,inst,subst,plug_sub,Tm.subst,lift,tcons,Tm.shift]
  rfl

variable {Γ : Ctx} {Δ : List F}

theorem domain_out (l : Language) (h : ND Γ Δ outEq) :
    ND Γ Δ (domAt (guarded l)) := by
  let even := E (.var 1) (twice (.var 0))
  have he : ND Γ Δ even.someF :=
    ND.witness h (fun x => num (x.2+1)) (fun _ => rfl)
  let rest := fixed (plug l.domain (.var 0) .zero .zero)
  exact ((he.inl (b := rest)).inr (a := E (.var 0) .zero)).inr (a := E (.var 0) .one)

def matchIndex : F := ⟨fun x => eq (address x.2) (twice (.var 0)),by
  refine ⟨?_,by
    intro R h σ
    simp only [subst,address_sub]
    exact (addr_local h).equal (.const _)⟩
  refine ⟨8,fun x => ?_⟩
  simp only [wt,twice,tw,address_weight,pairPrice,price]; omega⟩

def matchNext : F := ⟨fun x => eq (.var 0) (address (x.2+1)),outEq.cost⟩

def cmp (l : Language) (i : ℕ) := fixed (plug l.left (.var i) (.var 0) .zero)

def towerWitness (l : Language) : F :=
  matchIndex.both (((E (.var 0) (after (.var 1))).both (cmp l 2)).someF)

theorem limit_out (l : Language) (e : ND Γ Δ outEq.up)
    (lo : ND Γ Δ (belowAt (guarded l))) :
    ND Γ Δ (limitAt (guarded l) (.var 0) .one) := by
  let L := guarded l
  have h2 : ND Γ Δ (matchNext.both (cmp L 1)).someF := by
    apply ND.witness (ND.pair e lo) (fun _ => .var 1)
    intro x
    simp only [matchNext,outEq,cmp,fixed,belowAt,Form.up,Form.both,Form.arr,Form.not,
      inst,shift,subst,plug_sub,Tm.subst,tcons,address_sub]
    rfl
  have h1 : ND Γ Δ (towerWitness L).someF := by
    have d : ND Γ Δ diagonal := .logic (fun _ => .e1 _)
    apply ND.witness (ND.pair d h2) (fun x => num x.2)
    intro x
    simp only [towerWitness,matchIndex,E,fixed,cmp,Form.both,Form.arr,Form.not,
      Form.someF,Form.univ,inst,subst,plug_sub,Tm.subst,lift,tcons,address_sub,twice,
      after,Tm.shift,num_sub,diagonal,matchNext]
    rfl
  have eq1 : ND Γ Δ (E .one .one) := .logic (fun _ => .e1 _)
  have h := (eq1.pair h1).inl (b := limitAt l (.var 0) .one)
  have eqn : limitAt L (.var 0) .one =
      ((E .one .one).both (towerWitness L).someF).either (limitAt l (.var 0) .one) := by
    apply Form.ext
    intro x
    change plug (disj (towerCase L.left) l.right) (.var 0) .one (address x.2) = _
    unfold plug
    simp only [towerCase,disj,conj,exs,subst,plug_sub,Tm.subst,lift,tcons,
      Tm.shift,twice,after,address_sub]
    rfl
  rw [show limitAt (guarded l) (.var 0) .one = _ from eqn]
  exact h

theorem descent (l : Language) : ND (ctx (guarded l)) [] (outEq.arr V).univ := by
  have prev := jump_out (withTower l) (next_jump (guarded l))
  apply ND.gen
  apply ND.introH
  apply ND.mp ((prog_here _).more.mp (domain_out l ND.here))
  apply ND.gen
  apply ND.introH
  exact prev.closed.mp (limit_out l (ND.more ND.here) ND.here)

end Fall

theorem fall_script (l : Language) : Script pairPrice
    (fun x a => a = state (guarded l) x.1 ∨ a = down (guarded l) (next (guarded l) x.1) x.2)
    (fun x => down (guarded l) x.1 (x.2+1)) :=
  (Fall.descent l).exportScript

end MetaGrowth.Hardy.PA.Upper
