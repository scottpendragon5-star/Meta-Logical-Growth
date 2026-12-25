import MetaGrowth.CompactJump

/-!
# Bounded output matrix for Paper III

Reserve even ordinal codes 2i for tower i, using odd codes for the
other notations. A common strict upper bound on output and history
suffices. HistoryFormula and HistorySound supply a concrete trace predicate.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Fm Compact Build

def num : ℕ → Tm
  | 0 => .zero
  | n+1 => .add (num n) .one

theorem num_eval (n : ℕ) (ρ : ℕ → ℕ) : (num n).eval ρ = n := by
  induction n <;> simp_all [num,Tm.eval]

theorem num_weight (n : ℕ) : tw (num n) = 2*n+1 := by
  induction n <;> simp_all [num,tw]; omega

theorem num_closed (n v : ℕ) : ¬(num n).occ v := by
  induction n <;> simp_all [num,Tm.occ]

theorem occ_subst (a : Fm) (σ : ℕ → Tm) (v : ℕ)
    (h : ∀ i, ¬ (σ i).occ v) : ¬ (a.subst σ).occ v := by
  have term (t : Tm) (f : ℕ → Tm) (j : ℕ) (hf : ∀ i, ¬(f i).occ j) :
      ¬(t.subst f).occ j := by
    induction t <;> simp_all only [Tm.subst,Tm.occ,not_false_eq_true,not_or,
      and_self]
  have ext (f : ℕ → Tm) (j : ℕ) (hf : ∀ i, ¬(f i).occ j) :
      ∀ i, ¬(lift f i).occ (j+1) := by
    intro i
    cases i with
    | zero => simp [lift,Tm.occ]
    | succ i =>
      have sh (t : Tm) : t.shift.occ (j+1) ↔ t.occ j := by
        induction t <;> simp_all [Tm.shift,Tm.subst,Tm.occ]
      exact fun ho => hf i ((sh _).mp ho)
  induction a generalizing σ v with
  | eq t u | lt t u => simp only [subst,occ,not_or]; exact ⟨term t σ v h,term u σ v h⟩
  | all a ih => exact ih _ _ (ext σ v h)
  | ball t a ih =>
    simp only [subst,occ,not_or]; exact ⟨term t σ v h, ih _ _ (ext σ v h)⟩
  | neg a ih => exact ih σ v h
  | imp a b ha hb => simp only [subst,occ,not_or]; exact ⟨ha σ v h,hb σ v h⟩

structure Language where
  trace : Fm
  domain : Fm
  left : Fm
  right : Fm
  traceB : trace.isB

def traceAt (l : Language) (a x y w : Tm) :=
  l.trace.subst (tcons a (tcons x (tcons y (tcons w (fun _ => .zero)))))

def run (l : Language) (a x y w : ℕ) :=
  sat l.trace (scons a (scons x (scons y (scons w (fun _ => 0)))))

theorem sat_trace (l : Language) (a x y w : Tm) (ρ : ℕ → ℕ) :
    sat (traceAt l a x y w) ρ = run l (a.eval ρ) (x.eval ρ) (y.eval ρ) (w.eval ρ) := by
  unfold traceAt run
  rw [sat_subst]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

def below (i : ℕ) (a : Fm) := neg (ball (.var i) (neg a))

theorem sat_below (i : ℕ) (a : Fm) (ρ : ℕ → ℕ) :
    sat (below i a) ρ ↔ ∃ x < ρ i, sat a (scons x ρ) := by
  simp [below,sat,Tm.eval]

def address (i : ℕ) := Tm.add (num i) (num i)

def matrix (l : Language) (a x : Tm) :=
  below 0 (below 1 (traceAt l a x (.var 1) (.var 0)))

def syntaxData (l : Language) : Data :=
  ⟨all (exs (matrix l (.var 4) (.var 3))), l.left, l.right⟩

theorem base_total (l : Language) (a : ℕ) :
    jumps (syntaxData l) 0 a ↔ ∀ x, ∃ z, ∃ y < z, ∃ w < z, run l a x y w := by
  simp only [jumps,syntaxData,read3,sat,sat_exs,matrix,sat_below,sat_trace,
    Tm.eval,scons_succ,scons_zero]

def output (l : Language) (n : ℕ) := matrix l (address (n+1)) (num n)

theorem output_bounded (l : Language) (n : ℕ) : (output l n).isB := by
  simp [output,matrix,below,traceAt,isB,isB_subst,l.traceB]

theorem output_scope (l : Language) (n v : ℕ) (h : (output l n).occ v) : v = 0 := by
  by_contra hv
  simp only [output,matrix,below,occ,Tm.occ,Nat.succ.injEq] at h
  rcases h with h|h|h
  · omega
  · omega
  · unfold traceAt at h
    refine occ_subst _ _ _ ?_ h
    intro i
    match i with
    | 0 => simp [tcons,address,Tm.occ,num_closed]
    | 1 => exact num_closed _ _
    | 2 | 3 | _+4 => simp [tcons,Tm.occ]

theorem output_iff (l : Language) (n : ℕ) (ρ : ℕ → ℕ) :
    sat (output l n) ρ ↔ ∃ y < ρ 0, ∃ w < ρ 0, run l ((n+1)+(n+1)) n y w := by
  simp only [output,matrix,sat_below,sat_trace,address,num_eval,Tm.eval,
    scons_zero,scons_succ]

/-- Soundness only on tower inputs. The other codes are needed inside PA
for progressiveness, but they need not be interpreted to read the result. -/
structure Correct (l : Language) : Prop where
  computation : ∀ i x y w, run l (i+i) x y w → y = F (tower i) x

theorem output_large {l : Language} (hc : Correct l) (n z : ℕ)
    (h : sat (output l n) (scons z (fun _ => 0))) : Fe0 n < z := by
  obtain ⟨y,hy,w,_,ht⟩ := (output_iff _ _ _).mp h
  rw [hc.computation _ _ _ _ ht] at hy
  exact hy

end MetaGrowth.Hardy.PA.Upper
