import MetaGrowth.Dag

/-!
# Syntax cost relative to an existing DAG

Stop at an exact raw-syntax match. No substitutions are performed by
an edge. Charge even a unary variable label at its full unary weight.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Fm Node
open scoped Classical

noncomputable def tcst (s : List Node) (t : Tm) : ℕ :=
  if term t ∈ s then 0 else
  match t with
  | .var v => v+1
  | .zero | .one => 1
  | .add a b | .mul a b => tcst s a + tcst s b + 1

noncomputable def fcst (s : List Node) (f : Fm) : ℕ :=
  if formula f ∈ s then 0 else
  match f with
  | .eq t u | .lt t u => tcst s t + tcst s u + 1
  | .neg a | .all a => fcst s a + 1
  | .imp a b => fcst s a + fcst s b + 1
  | .ball t a => tcst s t + fcst s a + 2

theorem term_hit {s : List Node} {t : Tm} (h : term t ∈ s) : tcst s t = 0 := by
  rw [tcst.eq_def, ite_eq_left h]

theorem formula_hit {s : List Node} {a : Fm} (h : formula a ∈ s) : fcst s a = 0 := by
  rw [fcst.eq_def, ite_eq_left h]

abbrev Domain (X : Type) := X → List Node → Prop

/-- A relation between script inputs and tables. It need not hold for
every input. In applications it holds simultaneously at all jump levels. -/
def Bdd {X : Type} (R : Domain X) (v : X → List Node → ℕ) :=
  ∃ c : ℕ, ∀ x s, R x s → v x s ≤ c

variable {X : Type} {R : Domain X} {f g : X → List Node → ℕ}

theorem Bdd.add (a : Bdd R f) (b : Bdd R g) : Bdd R (fun x s => f x s + g x s) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨c+d,fun x s r => Nat.add_le_add (h x s r) (k x s r)⟩

theorem Bdd.const (c : ℕ) : Bdd R (fun _ _ => c) := ⟨c,fun _ _ _ => le_rfl⟩

theorem Bdd.mono (h : Bdd R f) (e : ∀ x s, g x s ≤ f x s) : Bdd R g := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun x s r => (e x s).trans (h x s r)⟩

def BT (R : Domain X) (t : X → Tm) := Bdd R (fun x s => tcst s (t x))
def BF (R : Domain X) (a : X → Fm) := Bdd R (fun x s => fcst s (a x))

/-- Substitutions here are fixed across the entire parameter family. -/
def Stable (R : Domain X) (a : X → Fm) :=
  ∀ σ, BF R (fun x => (a x).subst σ)

class Sharing (X : Type) where
  good : Domain X → Prop

-- Initialization and final packing run only once. Use the tree estimate there.
instance : Sharing Unit := ⟨fun _ => False⟩
instance : Sharing ℕ := ⟨fun _ => False⟩

def LocalCost [Sharing X] (a : X → Fm) :=
  ∀ R : Domain X, Sharing.good R → Stable R a

variable {t u : X → Tm} {a b : X → Fm}

theorem BT.plus (h : BT R t) (k : BT R u) : BT R (fun x => .add (t x) (u x)) :=
  ((Bdd.add h k).add (.const 1)).mono fun x s => by
    change tcst s (.add _ _) ≤ _
    rw [tcst]; split <;> simp

theorem BT.times (h : BT R t) (k : BT R u) : BT R (fun x => .mul (t x) (u x)) :=
  ((Bdd.add h k).add (.const 1)).mono fun x s => by
    change tcst s (.mul _ _) ≤ _
    rw [tcst]; split <;> simp

theorem BT.equal (h : BT R t) (k : BT R u) : BF R (fun x => .eq (t x) (u x)) :=
  ((Bdd.add h k).add (.const 1)).mono fun x s => by
    change fcst s (.eq _ _) ≤ _
    rw [fcst]; split <;> simp

theorem BT.less (h : BT R t) (k : BT R u) : BF R (fun x => .lt (t x) (u x)) :=
  ((Bdd.add h k).add (.const 1)).mono fun x s => by
    change fcst s (.lt _ _) ≤ _
    rw [fcst]; split <;> simp

theorem BF.arr (h : BF R a) (k : BF R b) : BF R (fun x => imp (a x) (b x)) :=
  ((Bdd.add h k).add (.const 1)).mono fun x s => by
    change fcst s (.imp _ _) ≤ _
    rw [fcst]; split <;> simp

theorem BF.not (h : BF R a) : BF R (fun x => neg (a x)) :=
  (Bdd.add h (.const 1)).mono fun x s => by
    change fcst s (.neg _) ≤ _
    rw [fcst]; split <;> simp

theorem BF.univ (h : BF R a) : BF R (fun x => all (a x)) :=
  (Bdd.add h (.const 1)).mono fun x s => by
    change fcst s (.all _) ≤ _
    rw [fcst]; split <;> simp

theorem BF.ball (k : BT R t) (h : BF R a) : BF R (fun x => .ball (t x) (a x)) :=
  ((Bdd.add k h).add (.const 2)).mono fun x s => by
    change fcst s (.ball _ _) ≤ _
    rw [fcst]; split <;> simp

theorem BT.const (v : Tm) : BT R (fun _ => v) := by
  induction v with
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.times b
  | var v => exact ⟨v+1,fun _ s _ => by dsimp only; rw [tcst]; split <;> simp⟩
  | zero | one => exact ⟨1,fun _ s _ => by dsimp only; rw [tcst]; split <;> simp⟩

theorem BF.const (v : Fm) : BF R (fun _ => v) := by
  induction v with
  | eq t u => exact (BT.const t).equal (.const u)
  | lt t u => exact (BT.const t).less (.const u)
  | neg _ h => exact h.not
  | all _ h => exact h.univ
  | imp _ _ h k => exact h.arr k
  | ball t _ h => exact BF.ball (.const t) h

theorem LocalCost.sub [Sharing X] (h : LocalCost a) (τ : ℕ → Tm) :
    LocalCost (fun x => (a x).subst τ) := by
  intro S hs σ
  simp only [Quadratic.fc]
  exact h S hs _

end MetaGrowth.Hardy.PA.Dag
