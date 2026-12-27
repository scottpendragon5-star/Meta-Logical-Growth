import Std

/-!
Paper V. Structural results for the Fish 4 recursion and the Lévy separation.
The recursion uses the extension s'(0) = id. The definitions do not require
a particular implementation of the oracle Busy Beaver operator.
-/

namespace PaperV.Fish

abbrev Fn := Nat → Nat
abbrev Op := Fn → Fn

def iter {α : Type} (t : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => t (iter t n a)

def diag (T : Op) : Op := fun f x => iter T x f x

-- Index i denotes s'(i+1).
def stage (B : Op) : Nat → Op
  | 0 => B
  | i+1 => diag (stage B i)

def limitOp (B : Op) : Op
  | f, 0 => f 0
  | f, x+1 => stage B x f (x+1)

def block (B : Op) : Op := diag (limitOp B)
def fish4 (B : Op) : Fn := iter (block B) 63 Nat.succ
def fishNumber (B : Op) : Nat := iter (fish4 B) 63 3

inductive Letter
  | s (i : Nat)
  | lim
  | dbl

abbrev Word := List Letter
abbrev Table := Word → Fn
open Letter

def action (B : Op) : Letter → Op
  | s i => stage B i
  | lim => limitOp B
  | dbl => block B

def eval (B : Op) (base : Fn) : Table
  | [] => base
  | t :: w => action B t (eval B base w)

theorem eval_repeat (B : Op) (base : Fn) (t : Letter) (w : Word) (n : Nat) :
    eval B base (List.replicate n t ++ w) = iter (action B t) n (eval B base w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, eval, ih, iter]

/-- Constraints on a single table, without referring to eval or higher stages. -/
structure Valid (B : Op) (base : Fn) (A : Table) : Prop where
  empty : A [] = base
  first : ∀ w, A (s 0 :: w) = B (A w)
  next : ∀ i w x, A (s (i+1) :: w) x = A (List.replicate x (s i) ++ w) x
  limZero : ∀ w, A (lim :: w) 0 = A w 0
  limSucc : ∀ w x, A (lim :: w) (x+1) = A (s x :: w) (x+1)
  double : ∀ w x, A (dbl :: w) x = A (List.replicate x lim ++ w) x

theorem valid_eval (B : Op) (base : Fn) : Valid B base (eval B base) := by
  constructor
  · rfl
  · intro w; rfl
  · intro i w x; rw [eval_repeat]; rfl
  · intro w; rfl
  · intro w x; rfl
  · intro w x; rw [eval_repeat]; rfl

variable {B : Op} {base : Fn} {A : Table}

private theorem repeat_rule {t : Letter}
    (step : ∀ w, A (t :: w) = action B t (A w)) (w : Word) (n : Nat) :
    A (List.replicate n t ++ w) = iter (action B t) n (A w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, step, ih, iter]

theorem Valid.rule (v : Valid B base A) (t : Letter) (w : Word) :
    A (t :: w) = action B t (A w) := by
  have st : ∀ i w, A (s i :: w) = action B (s i) (A w) := by
    intro i
    induction i with
    | zero => exact v.first
    | succ i ih =>
      intro u
      funext x
      rw [v.next, repeat_rule ih]
      rfl
  have lm : ∀ u, A (lim :: u) = action B lim (A u) := by
    intro u
    funext x
    cases x with
    | zero => exact v.limZero u
    | succ x => rw [v.limSucc, st]; rfl
  cases t with
  | s i => exact st i w
  | lim => exact lm w
  | dbl =>
    funext x
    rw [v.double, repeat_rule lm]
    rfl

theorem Valid.unique (v : Valid B base A) : A = eval B base := by
  funext w
  induction w with
  | nil => exact v.empty
  | cons t w ih => rw [v.rule, ih, eval]

def row (A : Table) : Fn := A (List.replicate 63 dbl)

theorem read_fish (v : Valid B Nat.succ A) : row A = fish4 B := by
  have h := eval_repeat B Nat.succ dbl [] 63
  rw [List.append_nil] at h
  rw [v.unique]
  exact h

theorem positive (B : Op) (x y : Nat) :
    fish4 B x = y ↔ ∃ A, Valid B Nat.succ A ∧ row A x = y := by
  constructor
  · intro h
    exact ⟨_, valid_eval B Nat.succ, by rw [read_fish (valid_eval B Nat.succ), h]⟩
  · rintro ⟨A, v, eq⟩
    rw [read_fish v] at eq
    exact eq

theorem negative (B : Op) (x y : Nat) :
    fish4 B x ≠ y ↔ ∃ A, Valid B Nat.succ A ∧ row A x ≠ y := by
  constructor
  · intro h
    exact ⟨_, valid_eval B Nat.succ, by rw [read_fish (valid_eval B Nat.succ)]; exact h⟩
  · rintro ⟨A, v, ne⟩
    rw [read_fish v] at ne
    exact ne

/-- A bound on the diagonal dominates each fixed iterate on a known tail. -/
def Inflates (T : Op) (c : Nat) : Prop := ∀ f x, c ≤ x → f x ≤ T f x

theorem iter_le {T : Op} {c x i j : Nat} (inc : Inflates T c) (f : Fn)
    (hx : c ≤ x) (h : i ≤ j) : iter T i f x ≤ iter T j f x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (inc _ x hx)

theorem diag_tail {T : Op} {c x i : Nat} (inc : Inflates T c) (f : Fn)
    (hx : c ≤ x) (h : i ≤ x) : iter T i f x ≤ diag T f x :=
  iter_le inc f hx h

theorem stage_inc {c : Nat} (inc : Inflates B c) (i : Nat) :
    Inflates (stage B i) c := by
  induction i with
  | zero => exact inc
  | succ i ih =>
    intro f x hx
    exact diag_tail ih f hx (Nat.zero_le x)

theorem stage_tail {c x i : Nat} (inc : Inflates B c) (f : Fn)
    (hx : c ≤ x) (h : i < x) : stage B i f x ≤ limitOp B f x := by
  cases x with
  | zero => omega
  | succ n =>
    change stage B i f (n+1) ≤ stage B n f (n+1)
    have chain : ∀ j, i ≤ j → stage B i f (n+1) ≤ stage B j f (n+1) := by
      intro j le
      induction le with
      | refl => exact Nat.le_refl _
      | @step j _ ih =>
        exact Nat.le_trans ih (diag_tail (stage_inc inc j) f hx (Nat.succ_pos n))
    exact chain n (by omega)

#print axioms Valid.unique
#print axioms positive
#print axioms negative
#print axioms diag_tail
#print axioms stage_tail

end PaperV.Fish

namespace PaperV.Budgets

/-- Numerical form of the logarithmic overhead. -/
def cost (a b n : Nat) := a * (n+2).log2 + b

theorem log_eventually (a b : Nat) :
    ∃ N, ∀ n ≥ N, cost a b n ≤ n := by
  let m := a + b + 6
  have quad : ∀ t : Nat, 4 ≤ t → t*t ≤ 2^t := by
    intro t ht
    induction ht with
    | refl => decide
    | @step t ht ih =>
      rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
      have ht4 : 4 ≤ t := ht
      have := Nat.mul_le_mul_left t ht4
      omega
  refine ⟨2^m, ?_⟩
  intro n hn
  let t := (n+2).log2
  have ht : m ≤ t := (Nat.le_log2 (by omega : n+2 ≠ 0)).mpr (by omega)
  have hu : 2^t ≤ n+2 := Nat.log2_self_le (by omega)
  have hv := quad t (by unfold m at ht; omega)
  have hw := Nat.mul_le_mul_right t (show a+1 ≤ t by unfold m at ht; omega)
  rw [Nat.succ_mul] at hw
  change a*t + b ≤ n
  unfold m at ht
  omega

/-- K is only used for positive ranks, where every natural has a description. -/
structure Envelope where
  K : Nat → Nat
  R : Nat → Nat
  bound : ∀ m n, K m ≤ n → m < R n
  winner : ∀ n, 1 < R n → K (R n - 1) ≤ n

theorem Envelope.missing (E : Envelope) (n : Nat) : n < E.K (E.R n) := by
  apply Nat.lt_of_not_ge
  intro le
  exact Nat.lt_irrefl _ (E.bound _ _ le)

/-- For the bottom step use f(n) = 2^(h(n)); for higher steps f = R_k ∘ h. -/
theorem separation (E : Envelope) (f : Nat → Nat) (a b : Nat)
    (frame : ∀ n, E.K (f n) ≤ cost a b n) :
    ∃ N, ∀ n ≥ N, f n < E.R n := by
  obtain ⟨N, h⟩ := log_eventually a b
  exact ⟨N, fun n hn => E.bound _ _ (Nat.le_trans (frame n) (h n hn))⟩

theorem no_self_frame (E : Envelope) (a b : Nat) :
    ¬ ∀ n, E.K (E.R n) ≤ cost a b n := by
  intro frame
  obtain ⟨N, h⟩ := separation E E.R a b frame
  exact Nat.lt_irrefl _ (h N (Nat.le_refl _))

theorem gap (low high : Envelope) (a b : Nat)
    (frame : ∀ n, high.K (low.R n) ≤ cost a b n) :
    ∃ N, ∀ n ≥ N, high.K (low.R n) ≤ n ∧ n < low.K (low.R n) ∧
      low.R n < high.R n := by
  obtain ⟨N, h⟩ := log_eventually a b
  refine ⟨N, ?_⟩
  intro n hn
  have small := Nat.le_trans (frame n) (h n hn)
  exact ⟨small, low.missing n, high.bound _ _ small⟩

/-- Translation from the stronger to the weaker description system. -/
structure Translation (low high : Envelope) where
  tau : Nat → Nat
  upper : ∀ n x, high.K x ≤ n → low.K x ≤ tau n
  least : ∀ n z, (∀ x, high.K x ≤ n → low.K x ≤ z) → tau n ≤ z

theorem translate (L H : Envelope) (T : Translation L H)
    (c : Nat) (g : Nat → Nat)
    (cheap : ∀ x, L.K x ≤ g x)
    (lift : ∀ x, H.K (g x) ≤ H.K x + c)
    (compose : ∀ x, H.K (L.R x) ≤ H.K x + c) (n : Nat) (pos : 1 < H.R n) :
    H.R n ≤ T.tau (n+c) ∧ T.tau n ≤ H.R (n+c) := by
  constructor
  · have w := H.winner n pos
    have h := T.upper (n+c) _ (Nat.le_trans (compose _) (Nat.add_le_add_right w c))
    have miss := L.missing (H.R n - 1)
    omega
  · apply T.least
    intro x hx
    have h := H.bound _ _ (Nat.le_trans (lift x) (Nat.add_le_add_right hx c))
    exact Nat.le_trans (cheap x) (Nat.le_of_lt h)

#print axioms log_eventually
#print axioms separation
#print axioms no_self_frame
#print axioms gap
#print axioms translate

end PaperV.Budgets
