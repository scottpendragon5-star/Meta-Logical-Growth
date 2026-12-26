import MetaGrowth.PAOrder

/-! # First-order induction with parameters in countable PA models -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section

variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

omit [IsStrictOrderedRing M] in
theorem nn (x : M) : 0 ≤ x := Peano.nn x
theorem step_le {x y : M} (h : x < y) : x+1 ≤ y := by
  obtain ⟨d,rfl⟩ := Peano.gap x y h
  have p : 0 < d := (add_lt_add_iff_left x).mp (by simpa using h)
  exact add_le_add_right (Peano.first d p) _

theorem lt_step {x y : M} : x < y+1 ↔ x ≤ y :=
  ⟨fun h => le_of_not_gt (fun p => h.not_ge (step_le p)),
   fun h => h.trans_lt (lt_add_one _)⟩

omit [IsStrictOrderedRing M] in
theorem pred_of_pos {x : M} (h : 0 < x) : ∃ y, x = y+1 := by
  rcases (Peano.first x h).eq_or_lt with e|e
  · exact ⟨0,by rw [zero_add,e]⟩
  · obtain ⟨y,k⟩ := Peano.gap _ _ e
    exact ⟨y,by rw [add_comm,k]⟩

def params (M : Type) [CommSemiring M] [LinearOrder M] [Peano M] : ℕ → M :=
  let _ : Countable M := Peano.count
  (exists_surjective_nat M).choose

theorem param_surj (M : Type) [CommSemiring M] [LinearOrder M] [Peano M] :
    Function.Surjective (params M) := by
  let _ : Countable M := Peano.count
  exact (exists_surjective_nat M).choose_spec

structure Env (I M : Type) where
  val : I → ℕ → M
  const : ∀ x, ∃ n, ∀ i, val i n = x

variable {I : Type} {r : Env I M}

def Env.more (r : Env I M) : Env (M × I) M where
  val j := push j.1 (r.val j.2)
  const x := by
    obtain ⟨n,h⟩ := r.const x
    exact ⟨n+1,fun j => h j.2⟩

def root (M : Type) [CommSemiring M] [LinearOrder M] [Peano M] : Env M M where
  val x := push x (params M)
  const x := by
    obtain ⟨n,h⟩ := param_surj M x
    exact ⟨n+1,fun _ => h⟩

def Term (r : Env I M) (f : I → M) := ∃ t, ∀ i, value (r.val i) t = f i
def Def (r : Env I M) (p : I → Prop) := ∃ a, ∀ i, Holds (r.val i) a ↔ p i
abbrev Unary (p : M → Prop) := Def (root M) p

variable {x y : I → M} {p q : I → Prop}
section
omit [IsStrictOrderedRing M] [Peano M]
section
omit [LinearOrder M]
theorem Term.slot (r : Env I M) (n : ℕ) : Term r (fun i => r.val i n) :=
  ⟨.var n,fun _ => rfl⟩

theorem Term.const (r : Env I M) (x : M) : Term r (fun _ => x) := by
  obtain ⟨n,h⟩ := r.const x; exact ⟨.var n,h⟩

theorem Term.add (a : Term r x) (b : Term r y) : Term r (fun i => x i + y i) := by
  obtain ⟨s,h⟩ := a; obtain ⟨t,k⟩ := b
  exact ⟨.add s t,fun i => by rw [value,h,k]⟩

theorem Term.mul (a : Term r x) (b : Term r y) : Term r (fun i => x i * y i) := by
  obtain ⟨s,h⟩ := a; obtain ⟨t,k⟩ := b
  exact ⟨.mul s t,fun i => by rw [value,h,k]⟩

theorem Term.up (a : Term r x) : Term r.more (fun i => x i.2) := by
  obtain ⟨s,h⟩ := a
  exact ⟨s.shift,fun i => (vshift _ _ _).trans (h i.2)⟩

end

theorem Def.eq (a : Term r x) (b : Term r y) : Def r (fun i => x i = y i) := by
  obtain ⟨s,h⟩ := a; obtain ⟨t,k⟩ := b
  exact ⟨.eq s t,fun i => by rw [Holds,h,k]⟩

theorem Def.lt (a : Term r x) (b : Term r y) : Def r (fun i => x i < y i) := by
  obtain ⟨s,h⟩ := a; obtain ⟨t,k⟩ := b
  exact ⟨.lt s t,fun i => by rw [Holds,h,k]⟩

theorem Def.neg (a : Def r p) : Def r (fun i => ¬p i) := by
  obtain ⟨s,h⟩ := a; exact ⟨.neg s,fun i => by rw [Holds,h]⟩

theorem Def.le (a : Term r x) (b : Term r y) : Def r (fun i => x i ≤ y i) := by
  simpa only [not_lt] using (Def.lt b a).neg

theorem Def.ne (a : Term r x) (b : Term r y) : Def r (fun i => x i ≠ y i) :=
  (Def.eq a b).neg

theorem Def.imp (a : Def r p) (b : Def r q) : Def r (fun i => p i → q i) := by
  obtain ⟨s,h⟩ := a; obtain ⟨t,k⟩ := b
  exact ⟨.imp s t,fun i => by rw [Holds,h,k]⟩

theorem Def.and (a : Def r p) (b : Def r q) : Def r (fun i => p i ∧ q i) := by
  obtain ⟨s,h⟩ := a; obtain ⟨t,k⟩ := b
  exact ⟨conj s t,fun i => by rw [hand,h,k]⟩

theorem Def.or (a : Def r p) (b : Def r q) : Def r (fun i => p i ∨ q i) := by
  obtain ⟨s,h⟩ := a; obtain ⟨t,k⟩ := b
  exact ⟨disj s t,fun i => by rw [hor,h,k]⟩

theorem Def.iff (a : Def r p) (b : Def r q) : Def r (fun i => p i ↔ q i) := by
  simpa only [iff_iff_implies_and_implies] using (a.imp b).and (b.imp a)

theorem Def.ex {f : I → M → Prop} (h : Def r.more (fun j => f j.2 j.1)) :
    Def r (fun i => ∃ v, f i v) := by
  obtain ⟨a,h⟩ := h
  exact ⟨exs a,fun i => (hex _ _).trans (exists_congr (fun v => h (v,i)))⟩

theorem Def.all {f : I → M → Prop} (h : Def r.more (fun j => f j.2 j.1)) :
    Def r (fun i => ∀ v, f i v) := by
  obtain ⟨a,h⟩ := h
  exact ⟨.all a,fun i => by rw [Holds]; exact forall_congr' (fun v => h (v,i))⟩

end

omit [IsStrictOrderedRing M] in
theorem Unary.use {p : M → Prop} (h : Unary p) (t : Term r x) :
    Def r (fun i => p (x i)) := by
  obtain ⟨a,f⟩ := h; obtain ⟨s,g⟩ := t
  choose k hk using fun i => r.const (params M i)
  refine ⟨a.subst (tcons s (fun i => .var (k i))),fun i => ?_⟩
  rw [hsub]
  apply Iff.trans _ (f (x i))
  apply Iff.of_eq; congr 1
  funext j; cases j with
  | zero => exact g i
  | succ j => exact hk j i

omit [IsStrictOrderedRing M] in
theorem induction {p : M → Prop} (defp : Unary p)
    (base : p 0) (step : ∀ n, p n → p (n+1)) (n : M) : p n := by
  obtain ⟨a,h⟩ := defp
  have ax := Peano.model _ (.inr ⟨a,rfl⟩) (params M)
  simp only [ind,Holds,inst,hsub] at ax
  have e (x : M) :
      (fun i => value (push x (params M)) (sigS i)) = (root M).val (x+1) := by
    funext i; cases i <;> rfl
  have z : (fun i => value (params M) (tcons .zero Tm.var i)) = (root M).val 0 := by
    funext i; cases i <;> rfl
  rw [z,h] at ax
  exact (h n).mp (ax base (fun x k => by rw [e,h]; exact step x ((h x).mp k)) n)

-- A term or a logical connective is reduced to its immediate arguments.
-- The slot cases cover the binder depths used by the table formulas.
scoped macro "defin_step" : tactic => `(tactic|
  (first
    | exact Term.const _ _
    | exact Term.slot _ 0
    | exact Term.slot _ 1
    | exact Term.slot _ 2
    | exact Term.slot _ 3
    | exact Term.slot _ 4
    | exact Term.slot _ 5
    | exact Term.slot _ 6
    | exact Term.slot _ 7
    | exact Term.slot _ 8
    | exact Term.slot _ 9
    | exact Term.slot _ 10
    | exact Term.slot _ 11
    | apply Term.add | apply Term.mul
    | apply Def.eq | apply Def.ne | apply Def.lt | apply Def.le
    | apply Def.and | apply Def.or | apply Def.iff | apply Def.neg | apply Def.imp
    | apply Def.ex | apply Def.all))

scoped macro "defin" : tactic => `(tactic| (repeat' defin_step))

theorem strong {p : M → Prop} (hp : Unary p)
    (step : ∀ n, (∀ x, x < n → p x) → p n) (n : M) : p n := by
  let q := fun b : M => ∀ x, x < b → p x
  have hq : Unary q := by
    unfold q
    apply Def.all
    apply Def.imp
    · defin
    · apply hp.use; defin
  apply step n
  apply induction hq _ _ n
  · exact fun x h => ((nn x).not_gt h).elim
  · intro i ih x h
    rcases (lt_step.mp h).eq_or_lt with rfl|l
    · exact step x ih
    · exact ih x l

theorem common (n : M) :
    ∃ d : M, 0 < d ∧ ∀ i, 0 < i → i ≤ n → ∃ j, d = i*j := by
  let p := fun x : M => ∃ d : M, 0 < d ∧ ∀ i, 0 < i → i ≤ x → ∃ j, d = i*j
  have dp : Unary p := by unfold p; defin
  apply induction dp _ _ n
  · exact ⟨1,zero_lt_one,fun i h k => (h.not_ge k).elim⟩
  · rintro x ⟨d,pos,h⟩
    refine ⟨(x+1)*d,mul_pos ((nn x).trans_lt (lt_add_one x)) pos,?_⟩
    intro i hi k
    rcases k.eq_or_lt with e|l
    · exact ⟨d,by rw [e]⟩
    obtain ⟨j,hj⟩ := h i hi (lt_step.mp l)
    exact ⟨(x+1)*j,by rw [hj]; ring⟩

end
end MetaGrowth.Hardy.PA.Henkin
