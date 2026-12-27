import Std

/- Fish 7, with higher components inherited from the final base argument.
The comparison index n is used only by the logical relation. -/
namespace Fish7

abbrev Fn := Nat → Nat
abbrev Op := Fn → Fn

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k+1, x => f (iter f k x)

structure Space (n : Nat) where
  A : Type
  ok : A → Prop
  le : A → A → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  mix : (Nat → A) → A → A
  select : ∀ (u : Nat → A) (d : A), ok (u n) → ok d →
    ok (mix u d) ∧ le (u n) (mix u d)

namespace Space
variable {n : Nat}

def base (n : Nat) : Space n where
  A := Fn
  ok := fun _ => True
  le := fun f g => f n ≤ g n
  refl := fun _ => Nat.le_refl _
  trans := Nat.le_trans
  mix := fun u _ x => u x x
  select := fun _ _ _ _ => ⟨trivial, Nat.le_refl _⟩

def arrow (S : Space n) : Space n where
  A := S.A → S.A
  ok := fun f => ∀ x, S.ok x → S.ok (f x) ∧ S.le x (f x)
  le := fun f g => ∀ x, S.ok x → S.le (f x) (g x)
  refl := fun _ _ _ => S.refl _
  trans := fun a b x h => S.trans (a x h) (b x h)
  mix := fun u _ x => S.mix (fun i => u i x) x
  select := by
    intro u d h _
    have aux := fun x hx => S.select (fun i => u i x) x (h x hx).1 hx
    exact ⟨fun x hx => ⟨(aux x hx).1, S.trans (h x hx).2 (aux x hx).2⟩,
      fun x hx => (aux x hx).2⟩

def up (S : Space n) : Nat → Space n
  | 0 => S
  | i+1 => (S.up i).arrow

abbrev Stream (S : Space n) := (i : Nat) → (S.up i).A

def product (S : Space n) : Space n where
  A := S.Stream
  ok := fun a => ∀ i, (S.up i).ok (a i)
  le := fun a b => S.le (a 0) (b 0)
  refl := fun _ => S.refl _
  trans := fun a b => S.trans a b
  mix := fun u d i => match i with
    | 0 => S.mix (fun j => u j 0) (d 0)
    | k+1 => d (k+1)
  select := by
    intro u d hu hd
    have h := S.select (fun j => u j 0) (d 0) (hu 0) (hd 0)
    refine ⟨?_, h.2⟩
    intro i
    cases i with
    | zero => exact h.1
    | succ k => exact hd (k+1)

def power (S : Space n) : S.arrow.A → S.arrow.A :=
  fun f => S.arrow.mix (fun j => iter f j) f

theorem iter_ok (S : Space n) {f : S.A → S.A} (h : S.arrow.ok f) (k : Nat) :
    S.arrow.ok (iter f k) := by
  induction k with
  | zero => exact fun x hx => ⟨hx, S.refl _⟩
  | succ k ih =>
    intro x hx
    have prev := ih x hx
    have next := h _ prev.1
    exact ⟨next.1, S.trans prev.2 next.2⟩

theorem power_ok (S : Space n) (hn : 1 ≤ n) : S.arrow.arrow.ok S.power := by
  intro f hf
  have h := S.arrow.select (fun j => iter f j) f (S.iter_ok hf n) hf
  refine ⟨h.1, S.arrow.trans ?_ h.2⟩
  intro x hx
  change S.le (f x) (iter f n x)
  suffices aux : ∀ k, 1 ≤ k → S.le (f x) (iter f k x) from aux n hn
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro _
    cases k with
    | zero => exact S.refl _
    | succ k =>
      have g := S.iter_ok hf (k+1) x hx
      exact S.trans (ih (by omega)) (hf _ g.1).2

-- Left-associated application a_(i+d) ... a_i. Indices start at zero.
def chain (S : Space n) (a : S.Stream) (i : Nat) : Nat → (S.up i).A
  | 0 => a i
  | d+1 => (S.chain a (i+1) d) (a i)

def diagonal (S : Space n) (a : S.Stream) : S.Stream :=
  fun i => (S.up i).mix (fun x => S.chain a i (x-(i+1))) (a i)

theorem chain_ok (S : Space n) {a : S.Stream} (ha : S.product.ok a)
    (i d : Nat) : (S.up i).ok (S.chain a i d) ∧
      (S.up i).le (a i) (S.chain a i d) := by
  induction d generalizing i with
  | zero => exact ⟨ha i, (S.up i).refl _⟩
  | succ d ih => exact (ih (i+1)).1 _ (ha i)

theorem diagonal_ok (S : Space n) : S.product.arrow.ok S.diagonal := by
  intro a ha
  have g := fun i => (S.up i).select (fun x => S.chain a i (x-(i+1))) (a i)
    (S.chain_ok ha i _).1 (ha i)
  exact ⟨fun i => (g i).1, S.trans (S.chain_ok ha 0 (n-1)).2 (g 0).2⟩

end Space

structure Row (n : Nat) where
  S : Space n
  read : S.A → Fn
  sound : ∀ {a b}, S.le a b → read a n ≤ read b n
  a : S.Stream

namespace Row
variable {n : Nat}

def first (n : Nat) (R : Op) : Row n where
  S := Space.base n
  read := id
  sound := fun h => h
  a := fun i => match i with
    | 0 => Nat.succ
    | 1 => R
    | k+2 => ((Space.base n).up k).power

def next (r : Row n) : Row n where
  S := r.S.product
  read := fun x => r.read (x 0)
  sound := fun h => r.sound h
  a := fun i => match i with
    | 0 => r.a
    | 1 => r.S.diagonal
    | k+2 => (r.S.product.up k).power

def valid (r : Row n) := r.S.product.ok r.a

def output (r : Row n) := r.read (r.a 1 (r.a 0)) n

theorem first_valid {R : Op} (hn : 1 ≤ n) (hr : ∀ f, f n ≤ R f n) :
    (first n R).valid := by
  intro i
  match i with
  | 0 => trivial
  | 1 => exact fun f _ => ⟨trivial, hr f⟩
  | k+2 => exact ((Space.base n).up k).power_ok hn

theorem next_valid {r : Row n} (hn : 1 ≤ n) (hr : r.valid) : r.next.valid := by
  intro i
  match i with
  | 0 => exact hr
  | 1 => exact r.S.diagonal_ok
  | k+2 => exact (r.S.product.up k).power_ok hn

theorem bound (r : Row n) (hr : r.valid) :
    r.read (r.S.chain r.a 0 (n-1)) n ≤ r.next.output :=
  r.sound (r.S.select (fun x => r.S.chain r.a 0 (x-1)) (r.a 0)
    (r.S.chain_ok hr 0 _).1 (hr 0)).2

theorem climb {r : Row n} (hn : 2 ≤ n) (hr : r.valid) : r.output ≤ r.next.output := by
  apply Nat.le_trans _ (bound r hr)
  rw [show n-1 = (n-2)+1 by omega]
  exact r.sound ((r.S.chain_ok hr 1 (n-2)).2 (r.a 0) (hr 0))

theorem first_jump {R : Op} (hn : 3 ≤ n) (hr : (first n R).valid) :
    iter R n Nat.succ n ≤ (first n R).next.output := by
  let r := first n R
  apply Nat.le_trans _ (bound r hr)
  rw [show n-1 = (n-3)+1+1 by omega]
  exact r.sound ((r.S.chain_ok hr 2 (n-3)).2 (r.a 1) (hr 1) (r.a 0) (hr 0))

end Row

def row (R : Op) (n : Nat) : Nat → Row n
  | 0 => Row.first n R
  | m+1 => (row R n m).next

def generator (R : Op) (n : Nat) := (row R n n).output
def entry (R : Op) := iter (generator R) 63 (10^100)

theorem finite_diagonal {R : Op} {n : Nat} (hn : 3 ≤ n) (hR : ∀ f, f n ≤ R f n) :
    iter R n Nat.succ n ≤ generator R n := by
  have h0 := Row.first_valid (by omega : 1 ≤ n) hR
  have aux : ∀ m, (row R n (m+1)).valid ∧
      iter R n Nat.succ n ≤ (row R n (m+1)).output := by
    intro m
    induction m with
    | zero => exact ⟨Row.next_valid (by omega) h0, Row.first_jump hn h0⟩
    | succ m ih =>
      exact ⟨Row.next_valid (by omega) ih.1,
        Nat.le_trans ih.2 (Row.climb (by omega) ih.1)⟩
  unfold generator
  have p := (aux (n-1)).2
  rw [Nat.sub_add_cancel (by omega)] at p
  exact p

theorem strict_finite {R : Op} {n k : Nat} (hn : 3 ≤ n)
    (hR : ∀ f, f n < R f n) (hk : k < n) :
    iter R k Nat.succ n < generator R n := by
  have h : ∀ j, iter R j Nat.succ n < iter R (j+1) Nat.succ n :=
    fun j => hR (iter R j Nat.succ)
  have aux : ∀ j, k < j → iter R k Nat.succ n < iter R j Nat.succ n := by
    intro j hj
    induction hj with
    | refl => exact h k
    | step _ ih => exact Nat.lt_trans ih (h _)
  exact Nat.lt_of_lt_of_le (aux n hk) (finite_diagonal hn (fun f => Nat.le_of_lt (hR f)))

theorem at_one (R : Op) : generator R 1 = 2 := rfl

theorem at_two (R : Op) : generator R 2 = R Nat.succ 2 := rfl

-- The three clauses for a row from the identity-seeded hierarchy.
inductive Hierarchy (R : Op) : Fn → Prop where
  | initial : Hierarchy R id
  | step {f} : Hierarchy R f → Hierarchy R (R f)
  | limit {u : Nat → Fn} : (∀ i, Hierarchy R (u i)) →
      Hierarchy R (fun i => u i i)

theorem not_identical {R : Op} (h : ∀ f, R f 1 = 1) {g : Fn}
    (hg : Hierarchy R g) : generator R ≠ g := by
  have e : g 1 = 1 := by
    induction hg with
    | initial => rfl
    | step => exact h _
    | limit _ ih => exact ih 1
  intro eq
  rw [← eq, at_one] at e
  contradiction

-- A finite list is the interface to the external satisfaction relation.
-- Values are already filtered for uniqueness over the whole universe.
abbrev Menu := Fn → Nat → List Nat
def peak : List Nat → Nat
  | [] => 0
  | x::xs => max x (peak xs)

def RR (L : Menu) : Op := fun f b => peak (L f b) + 1

theorem peak_le {xs : List Nat} {v : Nat} (h : v ∈ xs) : v ≤ peak xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with e | hm
    · subst v; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem named {L : Menu} {f : Fn} {v b : Nat} (h : v ∈ L f b) :
    v < RR L f b := Nat.lt_succ_of_le (peak_le h)

-- Every value named within budget in an earlier finite language is exceeded.
theorem beats_named {L : Menu} {n k v : Nat} (hn : 3 ≤ n)
    (self : ∀ f : Fn, f n ∈ L f n) (hk : k < n)
    (hv : v ∈ L (iter (RR L) k Nat.succ) n) :
    v < generator (RR L) n := by
  have s : ∀ f : Fn, f n < RR L f n := fun f => named (self f)
  have h := named hv
  by_cases eq : n = k+1
  · subst n
    exact Nat.lt_of_lt_of_le h (finite_diagonal hn (R := RR L)
      (fun f => Nat.le_of_lt (s f)))
  · exact Nat.lt_trans h (strict_finite (R := RR L) (k := k+1) hn s (by omega))

theorem growing {R : Op} {b : Nat} (hb : 3 ≤ b)
    (s : ∀ n, b ≤ n → ∀ f : Fn, f n < R f n) (j : Nat) :
    b + j ≤ iter (generator R) j b := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    let x := iter (generator R) j b
    have g : x.succ < generator R x :=
      strict_finite (R := R) (k := 0) (n := x)
        (by unfold x; omega) (s _ (by unfold x; omega)) (by unfold x; omega)
    change b + j.succ ≤ generator R x
    unfold x at *
    omega

theorem repeat_le {R : Op} {b : Nat} (hb : 3 ≤ b)
    (h : ∀ n, b ≤ n → ∀ f : Fn, f n < R f n) (j : Nat) :
    generator R b ≤ iter (generator R) (j+1) b := by
  induction j with
  | zero => rw [iter, iter]; exact Nat.le_refl _
  | succ j ih =>
    let v := iter (generator R) (j+1) b
    have cv : b ≤ v := Nat.le_trans (Nat.le_add_right _ _) (growing hb h (j+1))
    have gt : v.succ < generator R v :=
      strict_finite (R := R) (k := 0) (n := v) (by omega) (h _ cv) (by omega)
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt gt))

theorem entry_gt {L : Menu}
    (s : ∀ n, 10^100 ≤ n → ∀ f : Fn, f n ∈ L f n) :
    RR L Nat.succ (10^100) < entry (RR L) :=
  Nat.lt_of_lt_of_le
    (strict_finite (R := RR L) (k := 1) (n := 10^100) (by decide)
      (fun f => named (s _ (Nat.le_refl _) f)) (by decide))
    (repeat_le (R := RR L) (b := 10^100) (by decide)
      (fun _ hn f => named (s _ hn f)) 62)

end Fish7
