import MetaGrowth.HilbertEquiv
import MetaGrowth.UpperJumpOut

/-! Remove all five dummy variables of a compact jump within PA.
The two resulting prefixes are dual. -/
namespace MetaGrowth.Hardy.PA.Upper.Rise
open Fm Compact Build Peak

abbrev F := Form price
abbrev Ctx := Pred2 → Fm → Prop
variable {Γ : Ctx}

theorem hw (p : Pred2) : 1 ≤ price p := Nat.succ_pos _

def flag (s : Bool) := if s then fixed (eq .zero .zero) else fixed (eq .one .zero)

def inner (s : Bool) (a : F) : F := if s then a.someF else a.univ
def outer (s : Bool) (a : F) : F := if s then a.univ else a.someF

def pairI (s : Bool) (a : F) := a.pick (flag s).not hw
def pairO (s : Bool) (a : F) := a.pick (flag s) hw

theorem pair_congr {a b : F} (h : IffPA Γ a b) (c : F) :
    IffPA Γ (a.pick c hw) (b.pick c hw) :=
  ((IffPA.both (IffPA.refl _) h).someF).univ

theorem truth : ND Γ [] (flag true) := ND.logic (fun _ => .e1 _)
theorem falsity : ND Γ [] (flag false).not := ND.distinct hw

theorem inner_eq (s : Bool) {a b : F} (h : IffPA Γ a b.skip) :
    IffPA Γ (pairI s a) (inner s b) := by
  refine (pair_congr h (flag s).not).trans ?_
  cases s with
  | false => exact pick_all hw falsity (fun _ _ => rfl) b
  | true => exact pick_some hw truth.dni b

theorem outer_eq (s : Bool) {a b : F} (h : IffPA Γ a b.skip) :
    IffPA Γ (pairO s a) (outer s b) := by
  refine (pair_congr h (flag s)).trans ?_
  cases s with
  | false => exact pick_some hw falsity b
  | true => exact pick_all hw truth (fun _ _ => rfl) b

def bit : F := ⟨fun p => plug p.val (.var 0) .zero (.var 1),by
  refine ⟨?_,at_local (.var 0) .zero (.var 1)⟩
  refine ⟨1,fun p => ?_⟩
  rw [Nat.one_mul]
  apply Nat.succ_le_succ
  apply light_weight
  intro i
  match i with
  | 0 | 1 | 2 | _+3 => simp [tcons,tw,Tm.size]⟩

def E (t u : Tm) := fixed (eq t u)

def selector (l : Language) (z y b : ℕ) (i k : Tm) :=
  ((E (.var 1) i).both (E (.var 0) (.var y))).either
    ((E (.var 1) k).both ((E (.var 0) (.var z)).both
      (fixed (plug l.left (.var z) (.var b) .zero))))

def core (l : Language) (s : Bool) (z y b a : ℕ) :=
  let r := fixed (plug l.right (.var y) (.var b) (.var a))
  let ok := ((flag s).both r.not).either
    ((flag s).not.both (r.both (selector l z y b .one .zero).not))
  let useP := ((flag s).both (selector l z y b .zero .one)).either ((flag s).not.both r)
  ok.either (useP.both bit)

def full (l : Language) (s : Bool) :=
  pairO s (pairO s (pairI s (pairI s (pairI s (core l s 3 5 7 9).skip))))

def quantified (l : Language) (s : Bool) :=
  outer s (outer s (inner s (inner s (inner s (core l s 2 3 4 5)))))

def atSign (l : Language) (s : Bool) : F :=
  ⟨fun p => if s then posAt (next l p) (.var 0) else negAt (next l p) (.var 0), by
    have localBound : Dag.LocalCost (fun p => if s then posAt (next l p) (.var 0)
        else negAt (next l p) (.var 0)) := by
      cases s
      · exact next_at_local l (.var 0) .zero .one
      · exact next_at_local l (.var 0) .zero .zero
    refine ⟨?_,localBound⟩
    let g := syntaxData l
    let d := wt (accept g) + wt (usePrev g) + 124
    have e (p : Pred2) : wt (next l p).val + 1 ≤ d * price p := by
      change wt (step g p.val) + 1 ≤ d * (wt p.val + 1)
      rw [step_weight,Nat.mul_succ]
      have := Nat.mul_le_mul_right (wt p.val) (by unfold d; omega : 1 ≤ d)
      rw [Nat.one_mul] at this
      unfold d at *
      omega
    refine ⟨d,fun p => ?_⟩
    cases s
    · exact (Nat.succ_le_succ (neg_cost (next l p))).trans (e p)
    · exact (Nat.succ_le_succ (pos_cost (next l p))).trans (e p)⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem expand (l : Language) (s : Bool) : atSign l s = full l s := by
  apply Form.ext
  intro p
  have out (i : Tm) : plug (next l p).val (.var 0) .zero i =
      (step (syntaxData l) p.val).subst (tcons (.var 0) (tcons .zero (tcons i (fun _ => .zero)))) :=
    rfl
  cases s <;>
    simp only [atSign,posAt,negAt,out,step,bind5,pick,sign,accept,Compact.guard,
      usePrev,choose,syntaxData,Bool.false_eq_true,↓reduceIte,disj,conj,exs,subst,
      Tm.subst,lift,tcons,Tm.shift,plug_sub] <;>
    rw [Fall.J_sub p] <;> try rfl
  all_goals
    conv =>
      rhs
      unfold full pairO pairI Form.pick
      simp only [equalPair,fixedF,Form.skip,Form.someF,Form.both,Form.either,
        Form.not,Form.univ,Form.arr,inc,flag,core,selector,bit,E,fixed,
        Bool.false_eq_true,↓reduceIte,subst,Tm.subst,lift,Tm.shift,plug_sub]
    rw [← Fall.J_as_plug]

theorem prefix_eq (l : Language) (s : Bool) :
    IffPA Γ (atSign l s) (quantified l s) := by
  rw [expand]
  have h1 : inner s (core l s 3 5 7 9) = (inner s (core l s 2 4 6 8)).skip := by
    apply Form.ext
    intro p
    cases s <;> simp only [inner,Bool.false_eq_true,↓reduceIte,core,selector,flag,E,fixed,bit,
      Form.skip,Form.someF,Form.both,Form.either,Form.not,Form.univ,Form.arr,
      subst,plug_sub,Tm.subst,lift,inc,Tm.shift]
  have h2 : inner s (inner s (core l s 2 4 6 8)) =
      (inner s (inner s (core l s 2 3 5 7))).skip := by
    apply Form.ext
    intro p
    cases s <;> simp only [inner,Bool.false_eq_true,↓reduceIte,core,selector,flag,E,fixed,bit,
      Form.skip,Form.someF,Form.both,Form.either,Form.not,Form.univ,Form.arr,
      subst,plug_sub,Tm.subst,lift,inc,Tm.shift]
  have h3 : inner s (inner s (inner s (core l s 2 3 5 7))) =
      (inner s (inner s (inner s (core l s 2 3 4 6)))).skip := by
    apply Form.ext
    intro p
    cases s <;> simp only [inner,Bool.false_eq_true,↓reduceIte,core,selector,flag,E,fixed,bit,
      Form.skip,Form.someF,Form.both,Form.either,Form.not,Form.univ,Form.arr,
      subst,plug_sub,Tm.subst,lift,inc,Tm.shift]
  have h4 : outer s (inner s (inner s (inner s (core l s 2 3 4 6)))) =
      (outer s (inner s (inner s (inner s (core l s 2 3 4 5))))).skip := by
    apply Form.ext
    intro p
    cases s <;> simp only [outer,inner,Bool.false_eq_true,↓reduceIte,core,selector,flag,E,fixed,bit,
      Form.skip,Form.someF,Form.both,Form.either,Form.not,Form.univ,Form.arr,
      subst,plug_sub,Tm.subst,lift,inc,Tm.shift]
  have r := inner_eq (Γ := Γ) s (IffPA.refl (core l s 3 5 7 9).skip)
  rw [h1] at r
  have t := inner_eq s r
  rw [h2] at t
  have u := inner_eq s t
  rw [h3] at u
  have v := outer_eq s u
  rw [h4] at v
  exact outer_eq s v

end MetaGrowth.Hardy.PA.Upper.Rise
