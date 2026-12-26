import MetaGrowth.UpperSelectors

/-!
# Eliminating the positive compact jump at ordinal zero

The descent needs just one direction of the selector equivalence. At base
ordinal zero there is no predecessor, so the negative selector cannot
succeed. The proof below works even without the polarity invariant.
-/
namespace MetaGrowth.Hardy.PA.Upper.Fall
open Build Fm Compact

abbrev X := Pred2 × ℕ
abbrev F := Form pairPrice
abbrev Ctx := X → Fm → Prop

def fixed (a : Fm) : F :=
  ⟨fun _ => a,Linear.const (fun x => by unfold pairPrice price; omega) a⟩

def pred (p : Form price) : F := ⟨fun x => p.val x.1,by
  refine ⟨?_,pair_local p.cost.2⟩
  obtain ⟨c,h⟩ := p.cost.1
  exact ⟨c,fun x => (h x.1).trans (Nat.mul_le_mul_left c (Nat.le_add_right _ _))⟩⟩

def V := pred Peak.V
def J : F := ⟨fun x => x.1.val,⟨⟨1,fun x => by
  rw [Nat.one_mul]; exact Nat.le_add_right _ _⟩,pair_local pred_local⟩⟩

def E (s t : Tm) := fixed (eq s t)
def yes := E .zero .zero
def pickEq := E (.var 0) (.var 1)
def pickF (t a : F) := ((t.arr pickEq).both a).someF.univ

def limitAt (l : Language) (y b : Tm) : F :=
  ⟨fun x => plug l.right y b (address x.2),by
    refine ⟨?_,limit_local l.right y b⟩
    let d := tw y + tw b + 4
    refine ⟨factor l.right * d + 1,fun x => ?_⟩
    have hp : x.2+1 ≤ pairPrice x := by unfold pairPrice price; omega
    have h1 := Nat.mul_le_mul_left d (show 1 ≤ pairPrice x by omega)
    have h2 := Nat.mul_le_mul_right (pairPrice x) (show 4 ≤ d by unfold d; omega)
    rw [Nat.mul_one] at h1
    have bound : ∀ i, tw (tcons y (tcons b (tcons (address x.2) (fun _ => .zero))) i) ≤
        d * pairPrice x := by
      intro i
      have h3 : tw y + tw b + 4 ≤ d * pairPrice x := h1
      match i with
      | 0 | 1 | 2 | _+3 => simp only [tcons,address_weight,tw]; omega
    have h := wt_sub l.right (by omega : 1 ≤ d * pairPrice x) _ bound
    change wt (l.right.subst _) + 1 ≤ _
    rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    omega⟩

def sel (l : Language) (b i k : Tm) : F :=
  ((E (.var 2) i).both (E (.var 0) (.var 6))).either
    ((E (.var 2) k).both ((E (.var 0) (.var 4)).both (fixed (plug l.left (.var 4) b .zero))))

def block (l : Language) (b : Tm) : F :=
  let r := limitAt l (.var 6) b
  let a := (yes.both r.not).either (yes.not.both (r.both (sel l b .one .zero).not))
  let u := (yes.both (sel l b .zero .one)).either (yes.not.both r)
  a.either (u.both J)

def tail3 (l : Language) (b : Tm) : F :=
  pickF yes.not (pickF yes.not (pickF yes.not (block l b)))

def body5 (l : Language) := pickF yes (pickF yes (tail3 l (.var 8)))
def target (l : Language) := (limitAt l (.var 0) .one).arr V

variable {Γ : Ctx} {Δ : List F}

theorem J_as_plug (p : Pred2) : p.val = plug p.val (.var 0) .zero (.var 2) := by
  conv => lhs; rw [← identity_sub p.val]
  apply subst_congr
  intro v hv
  rcases p.property v hv with rfl|rfl <;> rfl

theorem J_sub (p : Pred2) (σ : ℕ → Tm) (h : σ 0 = .var 0) (k : σ 2 = .var 2) :
    p.val.subst σ = p.val := by
  refine (subst_congr p.val (σ' := Tm.var) ?_).trans (identity_sub _)
  intro v hv
  rcases p.property v hv with rfl|rfl
  · exact h
  · exact k

theorem transfer (b : Tm) (p : Pred2) (l : Language) :
    posAt (next l p) b =
      ((step (syntaxData l) p.val).subst
        (tcons b (tcons .zero (tcons .zero (fun _ => .zero))))) := rfl

theorem expand (l : Language) (x : X) :
    posAt (next l x.1) (address x.2) = (body5 l).val x := by
  rw [transfer]
  simp only [step,bind5,pick,sign,accept,Compact.guard,usePrev,choose,syntaxData,
    Bool.false_eq_true,↓reduceIte,disj,conj,exs,subst,plug_sub,Tm.subst,lift,tcons,
    Tm.shift,address_sub]
  rw [J_sub x.1] <;> rfl

theorem block_sub (l : Language) (b : Tm) (x : X) (σ : ℕ → Tm)
    (h0 : σ 0 = .var 0) (h2 : σ 2 = .var 2) (h4 : σ 4 = .var 4) (h6 : σ 6 = .var 6) :
    ((block l b).val x).subst σ = (block l (b.subst σ)).val x := by
  simp only [block,sel,limitAt,Form.both,Form.either,Form.not,Form.arr,yes,E,fixed,J,
    subst,plug_sub,Tm.subst,address_sub,h0,h2,h4,h6,J_sub _ _ h0 h2]

theorem specialize_first (l : Language) (h : ND Γ Δ (body5 l)) :
    ND Γ Δ (pickF yes (tail3 l .one)) := by
  apply ND.takePair (c := yes) (r := pickEq) (a := pickF yes (tail3 l (.var 8))) h
    .one (by intro i; cases i <;> simp [tcons,tw,Tm.size])
    (.logic (fun _ => .e1 _)) (fun _ => rfl)
  intro x
  simp only [tail3,pickF,Form.univ,Form.someF,Form.both,Form.arr,Form.not,pickEq,yes,E,
    fixed,inst,subst,Tm.subst,lift,Tm.shift]
  rw [block_sub,block_sub] <;> rfl

theorem specialize_second (l : Language) (h : ND Γ Δ (pickF yes (tail3 l .one))) :
    ND Γ Δ (tail3 l .one) := by
  apply ND.takePair (c := yes) (r := pickEq) (a := tail3 l .one) h
    (.var 0) (by intro i; cases i <;> simp [tcons,tw,Tm.size])
    (.logic (fun _ => .e1 _)) (fun _ => rfl)
  intro x
  simp only [tail3,pickF,Form.univ,Form.someF,Form.both,Form.arr,Form.not,pickEq,yes,E,
    fixed,inst,subst,Tm.subst,lift,Tm.shift]
  rw [block_sub,block_sub] <;> rfl

theorem selected (j : ND Γ Δ J) (h : ND Γ Δ ((E (.var 2) .zero).both
    (E (.var 0) (.var 6)))) : ND Γ Δ V.up.up.up.up.up.up := by
  have step1 : ND Γ Δ V := by
    refine ND.substitute j h.left (fun x => plug x.1.val (.var 1) .zero (.var 0))
      (fun _ => .var 2) (fun _ => .zero) (fun _ => rfl) ?_ ?_
    · intro x
      simp only [inst,plug_sub,Tm.subst,tcons]
      exact (J_as_plug _).symm
    · intro x
      simp only [inst,plug_sub,Tm.subst,tcons]
      rfl
  refine ND.substitute step1 h.right (fun x => posAt x.1 (.var 0))
    (fun _ => .var 0) (fun _ => .var 6) (fun _ => rfl) ?_ ?_
  · intro x
    simp only [posAt,inst,plug_sub,Tm.subst,tcons]
    rfl
  · intro x
    simp only [posAt,inst,V,pred,Peak.V,Peak.pos,Form.up,shift,plug_sub,Tm.subst,tcons]

theorem selector_out (l : Language) (s : ND Γ Δ (sel (frame l) .one .zero .one))
    (j : ND Γ Δ J) : ND Γ Δ V.up.up.up.up.up.up := by
  apply s.switch
  · exact selected j.more .here
  · let k := E (.var 2) .one
    let d := E (.var 0) (.var 4)
    let r := fixed (conj (imp (eq .one .zero) (eq .one (.var 4)))
      (imp (neg (eq .one .zero)) (plug l.left (.var 4) .one .zero)))
    let f := E .one .one
    have h : ND Γ ((k.both (d.both (f.not.both r)))::Δ)
        (k.both (d.both (f.not.both r))) := .here
    exact ND.absurd (.logic (a := f) (fun _ => .e1 _)) h.right.right.left _

theorem matrix_out (l : Language) : ND Γ [] ((block (frame l) .one).arr
    (target (frame l)).up.up.up.up.up.up) := by
  let r := limitAt (frame l) (.var 6) .one
  let a := (yes.both r.not).either
    (yes.not.both (r.both (sel (frame l) .one .one .zero).not))
  let u := (yes.both (sel (frame l) .one .zero .one)).either (yes.not.both r)
  let m := a.either (u.both J)
  have he : (target (frame l)).up.up.up.up.up.up = r.arr V.up.up.up.up.up.up := by
    apply Form.ext
    intro x
    simp only [target,r,Form.arr,Form.up,limitAt,shift,subst,plug_sub,Tm.subst,address_sub]
  rw [he]
  apply ND.introH
  apply ND.introH
  have hr : ND Γ [r,m] r := .here
  have hm : ND Γ [r,m] m := ND.here.more
  have e : ND Γ [] yes := .logic (fun _ => .e1 _)
  apply hm.switch
  · have h : ND Γ [a,r,m] a := .here
    apply h.switch
    · exact ND.absurd hr.more.more (ND.here (a := yes.both r.not)).right _
    · exact ND.absurd e.closed (ND.here (a := yes.not.both _)).left _
  · have h : ND Γ [u.both J,r,m] (u.both J) := .here
    apply h.left.switch
    · exact selector_out l (ND.here (a := yes.both _)).right h.right.more
    · exact ND.absurd e.closed (ND.here (a := yes.not.both r)).left _

theorem jump_out (l : Language) (h : ND Γ Δ (body5 (frame l))) :
    ND Γ Δ (target (frame l)) := by
  have v := specialize_second _ (specialize_first _ h)
  let t := yes.not.arr pickEq
  have h3 := ND.dropPair (Γ := Γ) (b := (target (frame l)).up.up.up.up) (matrix_out l) t
  have h2 := ND.dropPair (b := (target (frame l)).up.up) h3 t
  have h1 := ND.dropPair (b := target (frame l)) h2 t
  exact h1.closed.mp v

end MetaGrowth.Hardy.PA.Upper.Fall
