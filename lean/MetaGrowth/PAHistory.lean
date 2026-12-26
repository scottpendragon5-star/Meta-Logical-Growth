import MetaGrowth.PAEncode

/-! # The history formula interpreted in arbitrary countable PA models -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M]

theorem hsmall (ρ : ℕ → M) (t : Tm) (a : Fm) :
    Holds ρ (History.someBelow t a) ↔ ∃ i < value ρ t, Holds (push i ρ) a := by
  simp [History.someBelow,Holds]

/-- Pairing for the table index and ordinary cons cells. -/
def key (x y : M) : M :=
  ((x + y) * (x + y)) + x

omit [LinearOrder M] in
theorem key_sem (x y : Tm) (ρ : ℕ → M) :
    value ρ (History.keyFm x y) = key (value ρ x) (value ρ y) := by
  simp only [History.keyFm,key,value]

/-- Code 1 is empty. The code 2i is reserved for tower i. -/
def node (c e t : M) : Prop :=
  ((c = 0) ∧ ((e = 1) ∧ (t = 1))) ∨
    (((∃ k < (c + 1), c = (k + k)) ∧ ((c = (e + 2)) ∧ (t = 1))) ∨
      (c = ((2 * (key e t)) + 3)))

theorem node_sem (c e t : Tm) (ρ : ℕ → M) :
    Holds ρ (History.nodeFm c e t) ↔ node (value ρ c) (value ρ e) (value ρ t) := by
  simp only [History.nodeFm,node,show (2:M)+1 = 3 by norm_num,key_sem,hsmall,hand,hor,Holds,vshift,push,value,one_add_one_eq_two]

/-- A divisibility test for a table entry. The soundness proof works even if some tags collide. -/
def index (k a x y z : M) := key k (key a (key x (key y z))) + 1

def row (d w k a x y z : M) : Prop :=
  Hit d w (index k a x y z)

theorem row_sem (d w k a x y z : Tm) (ρ : ℕ → M) :
    Holds ρ (History.rowFm d w k a x y z) ↔
      row (value ρ d) (value ρ w) (value ρ k) (value ρ a) (value ρ x) (value ρ y) (value ρ z) := by
  simp only [History.rowFm,row,Hit,md,index,key_sem,hsmall,Holds,vshift,push,value]

/-- Tag 2 prefixes a tail t with a copies of exponent e. -/
def copies (b d w : M) : Prop :=
  ∀ e < b,
    ∀ a < b,
      ∀ t < b,
        ∀ c < b,
          (row d w 2 e a t c) →
            (((a = 0) ∧ (t = c)) ∨
              (∃ j < b, ∃ u < b, (a = (j + 1)) ∧ ((node c e u) ∧ (row d w 2 e j t u))))

theorem copies_sem (b d w : Tm) (ρ : ℕ → M) :
    Holds ρ (History.copiesFm b d w) ↔ copies (value ρ b) (value ρ d) (value ρ w) := by
  simp only [History.copiesFm,copies,row_sem,node_sem,hsmall,
    hand,hor,Holds,vshift,push,value,one_add_one_eq_two]

/-- Tag 1 checks the fundamental step on a nonempty notation. -/
def steps (b d w : M) : Prop :=
  ∀ a < b,
    ∀ x < b,
      ∀ c < b,
        (row d w 1 a x c 0) →
          (∃ e < b,
            ∃ t < b,
              (node a e t) ∧
                (((e = 1) ∧ (c = t)) ∨
                  ((∃ r < b, (node e 1 r) ∧ (((x + 1) < b) ∧ (row d w 2 r (x + 1) t c))) ∨
                    (∃ f < b,
                      ∃ r < b,
                        ∃ v < b,
                          (node e f r) ∧
                            ((¬(f = 1)) ∧ ((row d w 1 e x v 0) ∧ (node c v t)))))))

theorem steps_sem (b d w : Tm) (ρ : ℕ → M) :
    Holds ρ (History.stepsFm b d w) ↔ steps (value ρ b) (value ρ d) (value ρ w) := by
  simp only [History.stepsFm,steps,row_sem,node_sem,hsmall,
    hand,hor,Holds,vshift,push,value,one_add_one_eq_two]

/-- Tag 0 checks a Hardy evaluation. All recursive calls stay within the checked box. -/
def runs (b d w : M) : Prop :=
  ∀ a < b,
    ∀ x < b,
      ∀ y < b,
        (row d w 0 a x y 0) →
          (((a = 1) ∧ (x = y)) ∨
            (∃ e < b,
              ∃ t < b,
                (node a e t) ∧
                  (((e = 1) ∧ (((x + 1) < b) ∧ (row d w 0 t (x + 1) y 0))) ∨
                    (∃ c < b, (¬(e = 1)) ∧ ((row d w 1 a x c 0) ∧ (row d w 0 c x y 0))))))

theorem runs_sem (b d w : Tm) (ρ : ℕ → M) :
    Holds ρ (History.runsFm b d w) ↔ runs (value ρ b) (value ρ d) (value ρ w) := by
  simp only [History.runsFm,runs,row_sem,node_sem,hsmall,
    hand,hor,Holds,vshift,push,value]

/-- The root computes H at ω raised to the input notation. -/
def check (a x y w : M) : Prop :=
  ∃ b < w,
    ∃ d < w,
      ∃ c < b,
        (x < b) ∧
          ((y < b) ∧
            ((node c a 1) ∧
              ((row d w 0 c x y 0) ∧
                ((copies b d w) ∧ ((steps b d w) ∧ (runs b d w))))))

theorem check_sem (a x y w : Tm) (ρ : ℕ → M) :
    Holds ρ (History.checkFm a x y w) ↔ check (value ρ a) (value ρ x) (value ρ y) (value ρ w) := by
  simp only [History.checkFm,check,node_sem,row_sem,copies_sem,steps_sem,runs_sem,hsmall,
    hand,Holds,vshift,push,value]

end
end MetaGrowth.Hardy.PA.Henkin
