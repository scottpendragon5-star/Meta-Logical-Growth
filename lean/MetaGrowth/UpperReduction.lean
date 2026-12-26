import MetaGrowth.UpperSchema
import MetaGrowth.UpperFall
import MetaGrowth.QuadraticUpper

/-!
# Reduction to two fixed arithmetic proofs

No proof-generating function, growth bound or proof schema is required
as input to minimum_of_arithmetic. The final argument in QuadraticBudget
uses the coverage route of UpperCover instead of a PA(P) input.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Build Compact

namespace Schematic
open Formula

/-- Exactly the logical schemata of PAEmbed, with one more atomic
predicate in the formulas substituted into the schemata. -/
inductive Logical : Formula → Prop
  | a1 (a b : Formula) : Logical (imp a (imp b a))
  | a2 (a b c : Formula) : Logical (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  | a3 (a b : Formula) : Logical (imp (imp (neg b) (neg a)) (imp (imp (neg b) a) b))
  | a4 (a : Formula) (t : Tm) : Logical (imp (all a) (a.inst t))
  | a5 (a b : Formula) : Logical (imp (all (imp b.up a)) (imp b (all a)))
  | e1 (t : Tm) : Logical (eq t t)
  | e2 (a : Formula) (s t : Tm) : Logical (imp (eq s t) (imp (a.inst s) (a.inst t)))
  | b1 (t : Tm) (a : Formula) :
      Logical (imp (ball t a) (all (imp (lt (.var 0) t.shift) a)))
  | b2 (t : Tm) (a : Formula) :
      Logical (imp (all (imp (lt (.var 0) t.shift) a)) (ball t a))

theorem logical_sub {a : Formula} (h : Logical a) (p : Pred2) :
    LogAx (realize p a) := by
  cases h with
  | a1 => exact .a1 _ _
  | a2 => exact .a2 _ _ _
  | a3 => exact .a3 _ _
  | a4 => simp only [realize,realize_inst]; exact .a4 _ _
  | a5 => simp only [realize,realize_up]; exact .a5 _ _
  | e1 => exact .e1 _
  | e2 => simp only [realize,realize_inst]; exact .e2 _ _ _
  | b1 => exact .b1 _ _
  | b2 => exact .b2 _ _

/-- Finite Hilbert derivation with the closed progressiveness premise.
No primitive rule for substituting a predicate occurs here. -/
inductive Derivation (premise : Formula) : Formula → Prop
  | given : Derivation premise premise
  | basic {a : Fm} : a ∈ PAbasic → Derivation premise (Formula.embed a)
  | inductionPA (a : Formula) : Derivation premise a.inductionAx
  | logic {a : Formula} : Logical a → Derivation premise a
  | mp {a b : Formula} : Derivation premise a → Derivation premise (imp a b) →
      Derivation premise b
  | gen {a : Formula} : Derivation premise a → Derivation premise (all a)

theorem compile {a b : Formula} (h : Derivation a b) :
    Script price (fun p f => f = realize p a) (fun p => realize p b) := by
  induction h with
  | given => exact .ref (fun _ => rfl)
  | basic hb =>
    exact .pa (linear _) (fun p => by rw [realize_embed]; exact .inl hb)
  | inductionPA t =>
    exact .pa (linear _) (fun p => .inr ⟨_,realize_ind p t⟩)
  | logic h => exact .logic (linear _) (logical_sub h)
  | mp _ _ ha hab => exact .mp ha hab (linear _)
  | @gen a _ ha => exact .gen ha (linear (all a))

def progression (l : Language) (a : Formula) :=
  all (imp (Formula.embed (plug l.domain (.var 0) .zero .zero))
    (imp (all (imp (Formula.embed (plug l.left (.var 0) (.var 1) .zero)) a)) a))

def jump (l : Language) : Formula :=
  all (all (imp (Formula.embed (plug l.right (.var 0) (.var 1) (.var 2)))
    (imp (all (imp (Formula.embed (plug l.left (.var 0) (.var 2) .zero)) (atom (.var 0))))
      (atom (.var 0)))))

/-- This is a single finite proof problem, independent of n and k. -/
def Gentzen (l : Language) :=
  Derivation (progression l (atom (.var 0))) (progression l (jump l))

theorem gentzen_script {l : Language} (h : Gentzen l) : Rise.GentzenProof l := by
  have t := compile h
  simp only [progression,jump,realize,realize_embed] at t
  exact t

end Schematic

def PAProves (a : Fm) : Prop := ∃ p : Proof PAax, 0 < p.L ∧ p.line (p.L-1) = a

/-- A fixed ordered proof gives a constant script. Duplicating its
subderivations here affects the constant only. -/
theorem fixed_script {X : Type} [Dag.Sharing X] {w : X → ℕ} {Γ : X → Fm → Prop}
    {a : Fm} (hw : ∀ x, 1 ≤ w x) (h : PAProves a) : Script w Γ (fun _ => a) := by
  obtain ⟨p,hp,hl⟩ := h
  have f (i : ℕ) (hi : i < p.L) : Script w Γ (fun _ => p.line i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have w := Linear.const hw (p.line i)
      rcases p.valid i hi with h|h|⟨u,hu,v,hv,e⟩|⟨u,hu,e⟩
      · exact .pa w (fun _ => h)
      · exact .logic w (fun _ => h)
      · have a := ih u hu (hu.trans hi)
        have b := ih v hv (hv.trans hi)
        rw [e] at b
        exact .mp a b w
      · rw [e] at w ⊢
        exact .gen (ih u hu (hu.trans hi)) w
  rw [← hl]
  exact f _ (by omega)

theorem base_script {l : Language} (h : PAProves (baseProgress l)) : BaseProof l :=
  fixed_script (fun _ => le_rfl) h

theorem templates_of_arithmetic {l : Language}
    (base : PAProves (baseProgress (guarded l))) (step : Schematic.Gentzen (guarded l)) :
    Templates (guarded l) where
  initial := initial_script (base_script base)
  rise := Rise.compact_step _ (Schematic.gentzen_script step)
  peak := peak_script (withTower l)
  fall := fall_script l

/-- The guarded notation system has the same verified history checker.
Only the domain and the two comparison formulas change. -/
def system (d t r : Fm) := guarded (History.language d t r)

theorem minimum_of_arithmetic {d t r : Fm}
    (base : PAProves (baseProgress (system d t r))) (step : Schematic.Gentzen (system d t r)) :
    ∃ A : ℕ, ∀ n : ℕ, 32 ≤ n → ∃ k, IsLeast (costs n) k ∧
      n*n < 128*k ∧ k ≤ A*n*n := by
  let l := system d t r
  exact minimum_of_scripts (domain := l.domain) (left := l.left) (right := l.right)
    (templates_of_arithmetic (l := History.language d t r) base step)

theorem upper_of_arithmetic {d t r : Fm}
    (base : PAProves (baseProgress (system d t r))) (step : Schematic.Gentzen (system d t r)) :
    UpperBound := by
  let l := system d t r
  exact (quadratic_upper_of_scripts (domain := l.domain) (left := l.left) (right := l.right)
    (templates_of_arithmetic (l := History.language d t r) base step)).1

end MetaGrowth.Hardy.PA.Upper
