import MetaGrowth.HilbertBuild
import MetaGrowth.Polar

/-!
# A one-occurrence jump in the syntax of PAEmbed

Each block uses ∀u ∃x ((test → x = u) ∧ body). The test chooses between
universal and existential behaviour. The ten new binders put the next
argument and sign at precisely indices 0 and 2. We use ordinary natural
number quantification, putting all notation guards in the two relations.
-/
namespace MetaGrowth.Hardy.PA.Compact
open Fm Build
open MetaGrowth.Polar

def conj (a b : Fm) := neg (imp a (neg b))
def disj (a b : Fm) := imp (neg a) b

theorem sat_conj (a b : Fm) (ρ : ℕ → ℕ) :
    sat (conj a b) ρ ↔ sat a ρ ∧ sat b ρ := by simp [conj,sat]

theorem sat_disj (a b : Fm) (ρ : ℕ → ℕ) :
    sat (disj a b) ρ ↔ sat a ρ ∨ sat b ρ := by simp [disj,sat,imp_iff_not_or]

theorem sat_exs (a : Fm) (ρ : ℕ → ℕ) :
    sat (exs a) ρ ↔ ∃ x, sat a (scons x ρ) := by simp [exs,sat]

def plug (a : Fm) (x y z : Tm) :=
  a.subst (tcons x (tcons y (tcons z (fun _ => .zero))))

def read3 (a : Fm) (x y z : ℕ) :=
  sat a (scons x (scons y (scons z (fun _ => 0))))

theorem sat_plug (a : Fm) (x y z : Tm) (ρ : ℕ → ℕ) :
    sat (plug a x y z) ρ = read3 a (x.eval ρ) (y.eval ρ) (z.eval ρ) := by
  unfold plug read3
  rw [sat_subst]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

/-- left(z,b) includes the lower guard. right(y,b,a) includes the
domain tests on b,y and the comparison with b + ω^a. -/
structure Data where
  base : Fm
  left : Fm
  right : Fm

def lower (g : Data) (z b : ℕ) := read3 g.left z b 0
def upper (g : Data) (a y b : ℕ) := read3 g.right y b a

def sign (i : ℕ) := eq (.var i) .zero

def pick (i : ℕ) (pos : Bool) (a : Fm) :=
  all (exs (conj (imp (if pos then sign (i+2) else neg (sign (i+2)))
    (eq (.var 0) (.var 1))) a))

theorem sat_pick (i : ℕ) (pos : Bool) (a : Fm) (ρ : ℕ → ℕ) :
    sat (pick i pos a) ρ ↔ ∀ u, ∃ x,
      ((if pos then ρ i = 0 else ρ i ≠ 0) → x = u) ∧ sat a (scons x (scons u ρ)) := by
  cases pos <;> simp only [pick,sat,sat_exs,sat_conj,sign,Tm.eval,
    scons_succ,scons_zero,Bool.false_eq_true,↓reduceIte,ne_eq]

def bind5 (a : Fm) :=
  pick 2 true (pick 4 true (pick 6 false (pick 8 false (pick 10 false a))))

-- In the matrix, d,j,z,y,b,a,i occupy positions 0,2,4,6,8,10,12.
def choose (g : Data) (i k : Tm) :=
  disj (conj (eq (.var 2) i) (eq (.var 0) (.var 6)))
    (conj (eq (.var 2) k) (conj (eq (.var 0) (.var 4))
      (plug g.left (.var 4) (.var 8) .zero)))

def guard (g : Data) := plug g.right (.var 6) (.var 8) (.var 10)

def accept (g : Data) :=
  disj (conj (sign 12) (neg (guard g)))
    (conj (neg (sign 12)) (conj (guard g) (neg (choose g .one .zero))))

def usePrev (g : Data) :=
  disj (conj (sign 12) (choose g .zero .one)) (conj (neg (sign 12)) (guard g))

def step (g : Data) (a : Fm) := bind5 (disj (accept g) (conj (usePrev g) a))

def start (g : Data) :=
  let a := plug g.base (.var 0) .zero .zero
  imp (imp (sign 2) (neg a)) (neg (imp (neg a) (sign 2)))

def iter (g : Data) : ℕ → Fm
  | 0 => start g
  | k+1 => step g (iter g k)

theorem step_weight (g : Data) (a : Fm) :
    wt (step g a) = wt (accept g) + wt (usePrev g) + wt a + 123 := by
  simp only [step,bind5,pick,sign,disj,conj,exs,wt,tw,
    Bool.false_eq_true,↓reduceIte]
  omega

theorem weight (g : Data) (k : ℕ) :
    wt (iter g k) = wt (start g) + k * (wt (accept g) + wt (usePrev g) + 123) := by
  induction k with
  | zero => simp [iter]
  | succ k ih => rw [iter,step_weight,ih,Nat.succ_mul]; omega

def Denotes (a : Fm) (P : ℕ → ℕ → Prop) :=
  ∀ ρ, sat a ρ ↔ P (ρ 2) (ρ 0)

theorem step_semantics (g : Data) (a : Fm) (P : ℕ → ℕ → Prop)
    (ha : Denotes a P) (hp : ∀ x, P 1 x ↔ ¬P 0 x) (ρ : ℕ → ℕ) :
    sat (step g a) ρ ↔
      if ρ 2 = 0 then jump P (upper g (ρ 0)) (lower g)
      else ¬jump P (upper g (ρ 0)) (lower g) := by
  unfold Denotes at ha
  simp only [step,bind5,sat_pick,sat_disj,sat_conj,accept,usePrev,sign,guard,choose,
    sat_plug,ha,sat,Tm.eval,scons_zero,scons_succ,Bool.false_eq_true,↓reduceIte]
  by_cases h : ρ 2 = 0
  · rw [ite_eq_left h,pos P _ _ hp]
    simp [h,sel,upper,lower]
  · rw [ite_eq_right h,MetaGrowth.Polar.neg P _ _ hp]
    simp [h,sel,upper,lower]

def polarize (Q : ℕ → Prop) (i x : ℕ) := if i = 0 then Q x else ¬Q x

def jumps (g : Data) : ℕ → ℕ → Prop
  | 0, x => read3 g.base x 0 0
  | k+1, x => jump (polarize (jumps g k)) (upper g x) (lower g)

theorem iter_semantics (g : Data) (k : ℕ) :
    Denotes (iter g k) (polarize (jumps g k)) := by
  induction k with
  | zero =>
    intro ρ
    by_cases h : ρ 2 = 0 <;>
      simp [iter,start,sign,sat,sat_plug,Tm.eval,polarize,h,jumps]
  | succ k ih =>
    intro ρ
    rw [iter,step_semantics g _ _ ih (by simp [polarize])]
    rfl

theorem positive (g : Data) (k x : ℕ) :
    read3 (iter g k) x 0 0 ↔ jumps g k x := by
  unfold read3
  rw [iter_semantics g k _]
  simp [polarize]

theorem negative (g : Data) (k x : ℕ) :
    read3 (iter g k) x 0 1 ↔ ¬ read3 (iter g k) x 0 0 := by
  rw [positive]
  unfold read3
  rw [iter_semantics g k _]
  simp [polarize]

end MetaGrowth.Hardy.PA.Compact
