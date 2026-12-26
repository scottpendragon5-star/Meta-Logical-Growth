import MetaGrowth.UpperTemplates
import MetaGrowth.HilbertLinear
import MetaGrowth.Trimming

/-! The last Hilbert template. All costs include de Bruijn labels. -/
namespace MetaGrowth.Hardy.PA.Upper
open Fm Compact Build Quadratic

theorem num_sub (i : ℕ) (σ : ℕ → Tm) : (num i).subst σ = num i := by
  induction i <;> simp_all [num,Tm.subst]

theorem address_sub (i : ℕ) (σ : ℕ → Tm) : (address i).subst σ = address i := by
  simp [address,Tm.subst,num_sub]

theorem plug_sub (a : Fm) (x y z : Tm) (σ : ℕ → Tm) :
    (plug a x y z).subst σ = plug a (x.subst σ) (y.subst σ) (z.subst σ) := by
  unfold plug
  rw [fc]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

theorem trace_sub (l : Language) (a x y w : Tm) (σ : ℕ → Tm) :
    (traceAt l a x y w).subst σ =
      traceAt l (a.subst σ) (x.subst σ) (y.subst σ) (w.subst σ) := by
  unfold traceAt
  rw [fc]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

def total (l : Language) (i : ℕ) :=
  all (exs (matrix l (address i) (.var 3)))

theorem plug_total (l : Language) (i : ℕ) :
    plug (syntaxData l).base (address i) .zero .zero = total l i := by
  change (all (exs (matrix l (.var 4) (.var 3)))).subst _ = _
  simp only [total,exs,matrix,below,subst,trace_sub,Tm.subst,lift,tcons,Tm.shift,address_sub]

theorem total_inst (l : Language) (n : ℕ) :
    (exs (matrix l (address (n+1)) (.var 3))).inst (num n) = exs (output l n) := by
  simp only [inst,output,exs,matrix,below,subst,trace_sub,Tm.subst,lift,tcons,Tm.shift,
    address_sub,num_sub]

def test := eq .zero .zero
def branch (a : Fm) := imp (imp test (neg a)) (neg (imp (neg a) test))

theorem origin_inst (l : Language) (i : ℕ) :
    (posAt (origin l) (.var 0)).inst (address i) = branch (total l i) := by
  unfold posAt origin inst
  rw [plug_sub]
  simp only [start,branch,test,sign,plug,subst,Tm.subst,tcons]
  rw [fc]
  rw [← plug_total]
  have he (σ : ℕ → Tm) :
      (fun v => (tcons (.var 0) (tcons .zero (tcons .zero (fun _ => .zero))) v).subst σ) =
      tcons (σ 0) (tcons .zero (tcons .zero (fun _ => .zero))) := by
    funext v
    match v with
    | 0 | 1 | 2 | _+3 => rfl
  rw [he]
  rfl

def budget (n : ℕ) := n+1
theorem pos_budget (n : ℕ) : 1 ≤ budget n := Nat.succ_pos _

theorem address_weight (i : ℕ) : tw (address i) = 4*i+3 := by
  simp only [address,tw,num_weight]; omega

open Dag

/-- The final template also has bounded residual cost given the numeral. -/
instance : Sharing ℕ := ⟨fun R => BT R num⟩

theorem subst_local {X : Type} {S : Dag.Domain X} (f : Fm)
    (σ : X → ℕ → Tm) (hs : ∀ i τ, BT S (fun x => (σ x i).subst τ)) :
    BF S (fun x => f.subst (σ x)) := by
  have term (t : Tm) (τ : X → ℕ → Tm)
      (ht : ∀ i ρ, BT S (fun x => (τ x i).subst ρ)) :
      BT S (fun x => t.subst (τ x)) := by
    induction t with
    | zero => exact BT.const .zero
    | one => exact BT.const .one
    | var i =>
      have e := ht i Tm.var
      simpa only [Tm.subst,show ∀ u : Tm, u.subst Tm.var = u by
        intro u; induction u <;> simp_all only [Tm.subst]] using e
    | add _ _ a b => exact a.plus b
    | mul _ _ a b => exact a.times b
  induction f generalizing σ with
  | eq t u => exact (term t σ hs).equal (term u σ hs)
  | lt t u => exact (term t σ hs).less (term u σ hs)
  | neg _ a => exact (a σ hs).not
  | imp _ _ a b => exact (a σ hs).arr (b σ hs)
  | all _ a | ball _ _ a =>
    have hl : ∀ i τ, BT S (fun x => (lift (σ x) i).subst τ) := by
      intro i τ
      cases i with
      | zero => exact BT.const _
      | succ i =>
        simp only [lift,Tm.shift,tc]
        exact hs i _
    first
    | exact (a (fun x => lift (σ x)) hl).univ
    | exact BF.ball (term _ σ hs) (a (fun x => lift (σ x)) hl)

theorem last_addr {S : Dag.Domain ℕ} (h : Sharing.good S) :
    BT S (fun n => address (n+1)) := by
  have a := BT.plus (show BT S num from h) (.const .one)
  exact a.plus a

theorem total_linear (l : Language) : Linear budget (fun n => total l (n+1)) := by
  let a := (syntaxData l).base
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro S h σ
    simp only [← plug_total,plug_sub,address_sub,Tm.subst]
    apply subst_local
    intro i τ
    match i with
    | 0 => simp only [tcons,address_sub]; exact last_addr h
    | 1 | 2 | _+3 => exact BT.const _
  refine ⟨factor a * 7 + 1, fun n => ?_⟩
  change wt (total l (n+1)) + 1 ≤ _
  rw [← plug_total]
  unfold plug budget
  have h := wt_sub a (by omega : 1 ≤ 7*(n+1))
    (tcons (address (n+1)) (tcons .zero (tcons .zero (fun _ => .zero)))) (by
      intro i
      match i with
      | 0 | 1 | 2 | _+3 => simp only [tcons,address_weight,tw]; omega)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  unfold a at *
  omega

theorem conclusion_linear (l : Language) :
    Linear budget (fun n => exs (output l n)) := by
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro S h σ
    simp only [exs,output,matrix,below,subst,trace_sub,address_sub,num_sub]
    apply BF.not
    apply BF.univ
    apply BF.not
    apply BF.not
    apply BF.ball (.const _)
    apply BF.not
    apply BF.not
    apply BF.ball (.const _)
    apply BF.not
    unfold traceAt
    apply subst_local
    intro i τ
    match i with
    | 0 => simp only [tcons,address_sub]; exact last_addr h
    | 1 => simp only [tcons,num_sub]; exact h
    | 2 | 3 | _+4 => exact BT.const _
  refine ⟨factor l.trace * 7 + 20, fun n => ?_⟩
  have h := wt_sub l.trace (by omega : 1 ≤ 7*(n+1))
    (tcons (address (n+1)) (tcons (num n) (tcons (.var 1) (tcons (.var 0) (fun _ => .zero)))))
    (by
      intro i
      match i with
      | 0 | 1 | 2 | 3 | _+4 => simp only [tcons,address_weight,num_weight,tw]; omega)
  simp only [budget,exs,output,matrix,below,traceAt,wt,tw,Nat.add_mul,Nat.mul_assoc]
  omega

/-- From the last descent line derive the bounded existential sentence.
Only specialization, equality reflexivity and propositional logic are used. -/
theorem pack (l : Language) : Script budget
    (fun n a => a = down l (origin l) (n+1)) (fun n => exs (output l n)) := by
  let Γ := fun (n : ℕ) (a : Fm) => a = down l (origin l) (n+1)
  let E := fun n => eq (address (n+1)) (address (n+1))
  have e : Linear budget E := by
    refine ⟨?_,?_⟩
    case refine_2 =>
      intro S h σ
      simp only [E,subst,address_sub]
      exact (last_addr h).equal (last_addr h)
    refine ⟨16,fun n => ?_⟩
    simp only [E,wt,address_weight,budget]; omega
  have t := total_linear l
  have b := Linear.const pos_budget test
  have f := (b.arr t.not).arr (t.not.arr b).not
  have d : Linear budget (fun n => down l (origin l) (n+1)) := by
    have he : Linear budget (fun n => eq (.var 0) (address (n+1))) := by
      refine ⟨?_,?_⟩
      case refine_2 =>
        intro S h σ
        simp only [subst,address_sub]
        exact (BT.const _).equal (last_addr h)
      refine ⟨10,fun n => ?_⟩
      simp only [budget,wt,tw,address_weight]; omega
    exact (he.arr (Linear.const pos_budget (posAt (origin l) (.var 0)))).forallF
  have pre : Script budget Γ (fun n => down l (origin l) (n+1)) := .ref (fun _ => rfl)
  have spec : Script budget Γ (fun n => imp (E n) (branch (total l (n+1)))) := by
    apply Script.specialize (a := fun n =>
      imp (eq (.var 0) (address (n+1))) (posAt (origin l) (.var 0)))
      d (e.arr f) pre (fun n => address (n+1))
    intro n
    change imp ((eq (.var 0) (address (n+1))).inst _) ((posAt _ _).inst _) = _
    rw [origin_inst]
    simp only [E,inst,subst,Tm.subst,tcons,address_sub,branch]
  have br := Script.mp (.logic e (fun _ => .e1 _)) spec f
  have univ := Script.decode t b (.logic b (fun _ => .e1 _)) br
  exact Script.specialize (a := fun n => exs (matrix l (address (n+1)) (.var 3)))
    t (conclusion_linear l) univ num (total_inst l)

end MetaGrowth.Hardy.PA.Upper
