import MetaGrowth.UpperWitness

/-!
# A bounded verifier for computations of F

Each predicate below has a natural-number definition and a corresponding
formula of PA. The translation lemmas use no assumptions on the inputs.
The table is checked only on indices below b. The soundness proof uses
well-founded descent, so rows need no time stamps or proof pointers.
-/
namespace MetaGrowth.Hardy.PA.History
open Fm Compact

private def someBelow (t : Tm) (a : Fm) := neg (ball t (neg a))

private theorem sat_someBelow (t : Tm) (a : Fm) (ρ : ℕ → ℕ) :
    sat (someBelow t a) ρ ↔ ∃ i < t.eval ρ, sat a (scons i ρ) := by
  simp [someBelow,sat]

private theorem eval_shift (t : Tm) (ρ : ℕ → ℕ) (i : ℕ) :
    t.shift.eval (scons i ρ) = t.eval ρ := by rw [Tm.shift,Tm.eval_subst]; rfl

/-- Pairing for the table index and ordinary cons cells. -/
def key (x y : ℕ) : ℕ :=
  ((x + y) * (x + y)) + x

def keyFm (x y : Tm) : Tm :=
  Tm.add (Tm.mul (Tm.add x y) (Tm.add x y)) x

theorem key_sem (x y : Tm) (ρ : ℕ → ℕ) :
    (keyFm x y).eval ρ = key (x.eval ρ) (y.eval ρ) := by
  simp only [keyFm,key,Tm.eval]

/-- Code 1 is empty. The code 2i is reserved for tower i. -/
def node (c e t : ℕ) : Prop :=
  ((c = 0) ∧ ((e = 1) ∧ (t = 1))) ∨
    (((∃ k < (c + 1), c = (k + k)) ∧ ((c = (e + 2)) ∧ (t = 1))) ∨
      (c = ((2 * (key e t)) + 3)))

def nodeFm (c e t : Tm) : Fm :=
  disj (conj (eq c Tm.zero) (conj (eq e Tm.one) (eq t Tm.one)))
    (disj (conj (someBelow (Tm.add c Tm.one) (eq c.shift (Tm.add (.var 0) (.var 0))))
        (conj (eq c (Tm.add e (Tm.add .one .one))) (eq t Tm.one)))
      (eq c (Tm.add (Tm.mul (Tm.add .one .one) (keyFm e t)) (Tm.add (.add .one .one) .one))))

theorem node_bounded (c e t : Tm) : (nodeFm c e t).isB := by
  simp [nodeFm,someBelow,conj,disj,isB]

theorem node_sem (c e t : Tm) (ρ : ℕ → ℕ) :
    sat (nodeFm c e t) ρ ↔ node (c.eval ρ) (e.eval ρ) (t.eval ρ) := by
  simp only [nodeFm,node,key_sem,sat_someBelow,sat_conj,sat_disj,sat,eval_shift,scons_zero,Tm.eval]

/-- A divisibility test for a table entry. The soundness proof works even if some tags collide. -/
def row (d w k a x y z : ℕ) : Prop :=
  ∃ q < (w + 1), w = (((d * ((key k (key a (key x (key y z)))) + 1)) + 1) * q)

def rowFm (d w k a x y z : Tm) : Fm :=
  someBelow (Tm.add w Tm.one)
    (eq w.shift
      (Tm.mul (Tm.add (Tm.mul d.shift
            (Tm.add (keyFm k.shift (keyFm a.shift (keyFm x.shift (keyFm y.shift z.shift)))) Tm.one))
          Tm.one)
        (.var 0)))

theorem row_bounded (d w k a x y z : Tm) : (rowFm d w k a x y z).isB := by
  simp [rowFm,someBelow,isB]

theorem row_sem (d w k a x y z : Tm) (ρ : ℕ → ℕ) :
    sat (rowFm d w k a x y z) ρ ↔
      row (d.eval ρ) (w.eval ρ) (k.eval ρ) (a.eval ρ) (x.eval ρ) (y.eval ρ) (z.eval ρ) := by
  simp only [rowFm,row,key_sem,sat_someBelow,sat,eval_shift,scons_zero,Tm.eval]

/-- Tag 2 prefixes a tail t with a copies of exponent e. -/
def copies (b d w : ℕ) : Prop :=
  ∀ e < b,
    ∀ a < b,
      ∀ t < b,
        ∀ c < b,
          (row d w 2 e a t c) →
            (((a = 0) ∧ (t = c)) ∨
              (∃ j < b, ∃ u < b, (a = (j + 1)) ∧ ((node c e u) ∧ (row d w 2 e j t u))))

def copiesFm (b d w : Tm) : Fm :=
  ball b
    (ball b.shift
      (ball b.shift.shift
        (ball b.shift.shift.shift
          (imp (rowFm d.shift.shift.shift.shift
              w.shift.shift.shift.shift
              (Tm.add .one .one)
              (.var 3)
              (.var 2)
              (.var 1)
              (.var 0))
            (disj (conj (eq (.var 2) Tm.zero) (eq (.var 1) (.var 0)))
              (someBelow b.shift.shift.shift.shift
                (someBelow b.shift.shift.shift.shift.shift
                  (conj (eq (.var 4) (Tm.add (.var 1) Tm.one))
                    (conj (nodeFm (.var 2) (.var 5) (.var 0))
                      (rowFm d.shift.shift.shift.shift.shift.shift
                        w.shift.shift.shift.shift.shift.shift
                        (Tm.add .one .one)
                        (.var 5)
                        (.var 1)
                        (.var 3)
                        (.var 0)))))))))))

theorem copies_bounded (b d w : Tm) : (copiesFm b d w).isB := by
  simp [copiesFm,someBelow,conj,disj,isB,row_bounded,node_bounded]

theorem copies_sem (b d w : Tm) (ρ : ℕ → ℕ) :
    sat (copiesFm b d w) ρ ↔ copies (b.eval ρ) (d.eval ρ) (w.eval ρ) := by
  simp only [copiesFm,copies,row_sem,node_sem,sat_someBelow,
    sat_conj,sat_disj,sat,eval_shift,scons_zero,scons_succ,Tm.eval]

/-- Tag 1 checks the fundamental step on a nonempty notation. -/
def steps (b d w : ℕ) : Prop :=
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

def stepsFm (b d w : Tm) : Fm :=
  ball b
    (ball b.shift
      (ball b.shift.shift
        (imp (rowFm d.shift.shift.shift w.shift.shift.shift Tm.one (.var 2) (.var 1) (.var 0) Tm.zero)
          (someBelow b.shift.shift.shift
            (someBelow b.shift.shift.shift.shift
              (conj (nodeFm (.var 4) (.var 1) (.var 0))
                (disj (conj (eq (.var 1) Tm.one) (eq (.var 2) (.var 0)))
                  (disj (someBelow b.shift.shift.shift.shift.shift
                      (conj (nodeFm (.var 2) Tm.one (.var 0))
                        (conj (lt (Tm.add (.var 4) Tm.one) b.shift.shift.shift.shift.shift.shift)
                          (rowFm d.shift.shift.shift.shift.shift.shift
                            w.shift.shift.shift.shift.shift.shift
                            (Tm.add .one .one)
                            (.var 0)
                            (Tm.add (.var 4) Tm.one)
                            (.var 1)
                            (.var 3)))))
                    (someBelow b.shift.shift.shift.shift.shift
                      (someBelow b.shift.shift.shift.shift.shift.shift
                        (someBelow b.shift.shift.shift.shift.shift.shift.shift
                          (conj (nodeFm (.var 4) (.var 2) (.var 1))
                            (conj (neg (eq (.var 2) Tm.one))
                              (conj (rowFm d.shift.shift.shift.shift.shift.shift.shift.shift
                                  w.shift.shift.shift.shift.shift.shift.shift.shift
                                  Tm.one
                                  (.var 4)
                                  (.var 6)
                                  (.var 0)
                                  Tm.zero)
                                (nodeFm (.var 5) (.var 0) (.var 3))))))))))))))))

theorem steps_bounded (b d w : Tm) : (stepsFm b d w).isB := by
  simp [stepsFm,someBelow,conj,disj,isB,row_bounded,node_bounded]

theorem steps_sem (b d w : Tm) (ρ : ℕ → ℕ) :
    sat (stepsFm b d w) ρ ↔ steps (b.eval ρ) (d.eval ρ) (w.eval ρ) := by
  simp only [stepsFm,steps,row_sem,node_sem,sat_someBelow,
    sat_conj,sat_disj,sat,eval_shift,scons_zero,scons_succ,Tm.eval]

/-- Tag 0 checks a Hardy evaluation. All recursive calls stay within the checked box. -/
def runs (b d w : ℕ) : Prop :=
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

def runsFm (b d w : Tm) : Fm :=
  ball b
    (ball b.shift
      (ball b.shift.shift
        (imp (rowFm d.shift.shift.shift w.shift.shift.shift Tm.zero (.var 2) (.var 1) (.var 0) Tm.zero)
          (disj (conj (eq (.var 2) Tm.one) (eq (.var 1) (.var 0)))
            (someBelow b.shift.shift.shift
              (someBelow b.shift.shift.shift.shift
                (conj (nodeFm (.var 4) (.var 1) (.var 0))
                  (disj (conj (eq (.var 1) Tm.one)
                      (conj (lt (Tm.add (.var 3) Tm.one) b.shift.shift.shift.shift.shift)
                        (rowFm d.shift.shift.shift.shift.shift
                          w.shift.shift.shift.shift.shift
                          Tm.zero
                          (.var 0)
                          (Tm.add (.var 3) Tm.one)
                          (.var 2)
                          Tm.zero)))
                    (someBelow b.shift.shift.shift.shift.shift
                      (conj (neg (eq (.var 2) Tm.one))
                        (conj (rowFm d.shift.shift.shift.shift.shift.shift
                            w.shift.shift.shift.shift.shift.shift
                            Tm.one
                            (.var 5)
                            (.var 4)
                            (.var 0)
                            Tm.zero)
                          (rowFm d.shift.shift.shift.shift.shift.shift
                            w.shift.shift.shift.shift.shift.shift
                            Tm.zero
                            (.var 0)
                            (.var 4)
                            (.var 3)
                            Tm.zero))))))))))))

theorem runs_bounded (b d w : Tm) : (runsFm b d w).isB := by
  simp [runsFm,someBelow,conj,disj,isB,row_bounded,node_bounded]

theorem runs_sem (b d w : Tm) (ρ : ℕ → ℕ) :
    sat (runsFm b d w) ρ ↔ runs (b.eval ρ) (d.eval ρ) (w.eval ρ) := by
  simp only [runsFm,runs,row_sem,node_sem,sat_someBelow,
    sat_conj,sat_disj,sat,eval_shift,scons_zero,scons_succ,Tm.eval]

/-- The root computes H at ω raised to the input notation. -/
def check (a x y w : ℕ) : Prop :=
  ∃ b < w,
    ∃ d < w,
      ∃ c < b,
        (x < b) ∧
          ((y < b) ∧
            ((node c a 1) ∧
              ((row d w 0 c x y 0) ∧
                ((copies b d w) ∧ ((steps b d w) ∧ (runs b d w))))))

def checkFm (a x y w : Tm) : Fm :=
  someBelow w
    (someBelow w.shift
      (someBelow (.var 1)
        (conj (lt x.shift.shift.shift (.var 2))
          (conj (lt y.shift.shift.shift (.var 2))
            (conj (nodeFm (.var 0) a.shift.shift.shift Tm.one)
              (conj (rowFm (.var 1)
                  w.shift.shift.shift
                  Tm.zero
                  (.var 0)
                  x.shift.shift.shift
                  y.shift.shift.shift
                  Tm.zero)
                (conj (copiesFm (.var 2) (.var 1) w.shift.shift.shift)
                  (conj (stepsFm (.var 2) (.var 1) w.shift.shift.shift)
                    (runsFm (.var 2) (.var 1) w.shift.shift.shift)))))))))

theorem check_bounded (a x y w : Tm) : (checkFm a x y w).isB := by
  simp [checkFm,someBelow,conj,isB,node_bounded,row_bounded,copies_bounded,steps_bounded,runs_bounded]

theorem check_sem (a x y w : Tm) (ρ : ℕ → ℕ) :
    sat (checkFm a x y w) ρ ↔ check (a.eval ρ) (x.eval ρ) (y.eval ρ) (w.eval ρ) := by
  simp only [checkFm,check,node_sem,row_sem,copies_sem,steps_sem,runs_sem,sat_someBelow,
    sat_conj,sat,eval_shift,scons_zero,scons_succ,Tm.eval]

end MetaGrowth.Hardy.PA.History
