import MetaGrowth.UpperWitness

/-!
# Local PA proof obligations for the quadratic upper bound

Each script is a fixed finite tree of actual PA and logical axioms, MP,
generalization and references. No script has the iteration height as an
input. Its predicate parameter ranges over all formulas with two slots,
including arbitrarily large formulas. The separate numeral parameter is
the index of a tower notation. UpperPack discharges the final output step.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Fm Compact Build

def Slots (a : Fm) := ∀ v, a.occ v → v = 0 ∨ v = 2
abbrev Pred2 := {a : Fm // Slots a}

private theorem plug_scope (a : Fm) (t u w : Tm) (v : ℕ)
    (h : (plug a t u w).occ v) : t.occ v ∨ u.occ v ∨ w.occ v := by
  by_contra! hn
  unfold plug at h
  refine occ_subst _ _ _ ?_ h
  intro i
  match i with
  | 0 => exact hn.1
  | 1 => exact hn.2.1
  | 2 => exact hn.2.2
  | _+3 => simp [tcons,Tm.occ]

theorem start_slots (g : Data) : Slots (start g) := by
  intro v h
  simp only [start,occ,sign,Tm.occ] at h
  have h0 (h : (plug g.base (.var 0) .zero .zero).occ v) : v = 0 := by
    simpa [Tm.occ,eq_comm] using plug_scope _ _ _ _ _ h
  tauto

theorem step_slots (g : Data) {a : Fm} (ha : Slots a) : Slots (step g a) := by
  intro v h
  have hL : ¬ (plug g.left (.var 4) (.var 8) .zero).occ (v+10) := by
    intro ho
    have := plug_scope _ _ _ _ _ ho
    simp [Tm.occ] at this
  have hR (ho : (plug g.right (.var 6) (.var 8) (.var 10)).occ (v+10)) :
      v = 0 := by
    have := plug_scope _ _ _ _ _ ho
    simp [Tm.occ] at this
    omega
  have hA : ¬ a.occ (v+10) := fun ho => by have := ha _ ho; omega
  simp only [step,bind5,pick,exs,sign,disj,conj,occ,Tm.occ,
    Bool.false_eq_true,↓reduceIte,accept,usePrev,Compact.guard,choose] at h
  simp [hA,hL] at h
  exact h.elim Or.inr (fun ho => Or.inl (hR ho))

def predAt (l : Language) (k : ℕ) : Pred2 :=
  ⟨iter (syntaxData l) k, by
    induction k with
    | zero => exact start_slots _
    | succ k ih => exact step_slots _ ih⟩

def next (l : Language) (p : Pred2) : Pred2 :=
  ⟨step (syntaxData l) p.val, step_slots _ p.property⟩

def posAt (p : Pred2) (a : Tm) := plug p.val a .zero .zero
def negAt (p : Pred2) (a : Tm) := plug p.val a .zero .one

def hyp (p : Pred2) :=
  let a := neg (posAt p (.var 0))
  let b := negAt p (.var 0)
  all (conj (imp a b) (imp b a))

def prog (l : Language) (p : Pred2) :=
  all (imp (plug l.domain (.var 0) .zero .zero)
    (imp (all (imp (plug l.left (.var 0) (.var 1) .zero)
      (posAt p (.var 0)))) (posAt p (.var 0))))

def state (l : Language) (p : Pred2) := conj (hyp p) (prog l p)

/-- Bind the code once so that substitution never multiplies the costs
of a numeral and an arbitrary two-slot predicate. -/
def down (_l : Language) (p : Pred2) (i : ℕ) :=
  all (imp (eq (.var 0) (address i)) (posAt p (.var 0)))

/-- A jump parameter costs a bounded number of new vertices after any
fixed substitution. The descending template also has a stored numeral. -/
instance : Dag.Sharing Pred2 := ⟨fun R => Dag.Stable R Subtype.val⟩

def projected (R : Dag.Domain (Pred2 × ℕ)) : Dag.Domain Pred2 :=
  fun p s => ∃ i, R (p,i) s

instance : Dag.Sharing (Pred2 × ℕ) := ⟨fun R =>
  Dag.Stable (projected R) Subtype.val ∧ Dag.BT R (fun x => num x.2)⟩

theorem pair_local {a : Pred2 → Fm} (h : Dag.LocalCost a) :
    Dag.LocalCost (fun x : Pred2 × ℕ => a x.1) := by
  intro R hr σ
  obtain ⟨c,hc⟩ := h (projected R) hr.1 σ
  exact ⟨c, fun x s r => hc x.1 s ⟨x.2,r⟩⟩

theorem pred_local : Dag.LocalCost (fun p : Pred2 => p.val) := fun _ h => h

def price (p : Pred2) := wt p.val + 1
def pairPrice (x : Pred2 × ℕ) := price x.1 + x.2
def origin (l : Language) : Pred2 := ⟨start (syntaxData l),start_slots _⟩

/-- Interface for proof assembly. UpperCover constructs all four fields
from two arithmetic proof hypotheses. A semantic truth alone cannot
serve as a script. -/
structure Templates (l : Language) : Prop where
  initial : Script (fun _ : Unit => 1) (fun _ _ => False)
    (fun _ => state l (origin l))
  rise : Script price (fun p a => a = state l p) (fun p => state l (next l p))
  peak : Script price (fun p a => a = state l p) (fun p => down l p 0)
  fall : Script pairPrice
    (fun x a => a = state l x.1 ∨ a = down l (next l x.1) x.2)
    (fun x => down l x.1 (x.2+1))

end MetaGrowth.Hardy.PA.Upper
