import Fish7

/- An explicit prefix presentation of OFOST. Model-relative, with
   external standard natural numbers. Variables use unary indices. -/
namespace Fish7

inductive Formula where
  | eq (i j : Nat)
  | mem (i j : Nat)
  | ask (i j : Nat)
  | neg (p : Formula)
  | conj (p q : Formula)
  | ex (i : Nat) (p : Formula)
  deriving DecidableEq

namespace Formula

def cost : Formula → Nat
  | eq i j | mem i j | ask i j => i+j+3
  | neg p => p.cost+1
  | conj p q => p.cost+q.cost+1
  | ex i p => p.cost+i+2

def free (k : Nat) : Formula → Prop
  | eq i j | mem i j | ask i j => i=k ∨ j=k
  | neg p => free k p
  | conj p q => free k p ∨ free k q
  | ex i p => i ≠ k ∧ free k p

def pool : Nat → List Formula
  | 0 => []
  | r+1 =>
    let vs := List.range (r+1)
    let ps := pool r
    (vs.flatMap fun i => vs.flatMap fun j => [eq i j, mem i j, ask i j]) ++
    ps.map neg ++
    (ps.flatMap fun p => ps.map (conj p)) ++
    (vs.flatMap fun i => ps.map (ex i))

def grammar (b : Nat) := (pool b).filter fun p => decide (p.cost ≤ b)

theorem mem_pool {b : Nat} {p : Formula} (h : p.cost ≤ b) : p ∈ pool b := by
  induction b generalizing p with
  | zero => cases p <;> simp [cost] at h
  | succ b ih =>
    rw [pool]
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    cases p with
    | eq i j =>
      rw [cost] at h
      exact .inl (.inl (.inl ⟨i, by omega, j, by omega, by simp⟩))
    | mem i j =>
      rw [cost] at h
      exact .inl (.inl (.inl ⟨i, by omega, j, by omega, by simp⟩))
    | ask i j =>
      rw [cost] at h
      exact .inl (.inl (.inl ⟨i, by omega, j, by omega, by simp⟩))
    | neg a =>
      rw [cost] at h
      exact .inl (.inl (.inr ⟨a, ih (by omega), rfl⟩))
    | conj a c =>
      rw [cost] at h
      exact .inl (.inr ⟨a, ih (by omega), c, ih (by omega), rfl⟩)
    | ex i a =>
      rw [cost] at h
      exact .inr ⟨i, by omega, a, ih (by omega), rfl⟩

theorem complete {b : Nat} {p : Formula} : p ∈ grammar b ↔ p.cost ≤ b := by
  simp only [grammar, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_pool h, h⟩⟩

theorem at_one : grammar 1 = [] := by decide

end Formula

universe u
structure Universe where
  U : Type u
  inside : U → U → Prop
  num : Nat → U
  inj : ∀ {i j}, num i = num j → i = j

namespace Universe
variable (M : Universe.{u})

def sat (f : Fn) (a : Nat → M.U) : Formula → Prop
  | .eq i j => a i = a j
  | .mem i j => M.inside (a i) (a j)
  | .ask i j => ∃ k, a i = M.num k ∧ a j = M.num (f k)
  | .neg p => ¬ sat f a p
  | .conj p q => sat f a p ∧ sat f a q
  | .ex i p => ∃ y : M.U, sat f (fun k => if k = i then y else a k) p

def names (f : Fn) (p : Formula) (v : Nat) : Prop :=
  (∀ i, p.free i → i = 0) ∧ ∀ a, M.sat f a p ↔ a 0 = M.num v

theorem unique {f : Fn} {p : Formula} {v w : Nat}
    (hv : M.names f p v) (hw : M.names f p w) : v = w :=
  M.inj ((hw.2 (fun _ => M.num v)).mp ((hv.2 _).mpr rfl))

open Classical in
noncomputable def value (f : Fn) (p : Formula) : Nat :=
  if h : ∃ v, M.names f p v then h.choose else 0

theorem assigned {f : Fn} {p : Formula} {v : Nat} (h : M.names f p v) :
    M.value f p = v := by
  unfold value
  rw [dite_eq_left (show ∃ v, M.names f p v from ⟨_, h⟩)]
  exact M.unique (Classical.choose_spec _) h

-- Invalid expressions contribute the same zero as the empty maximum.
noncomputable def menu : Menu := fun f b => (Formula.grammar b).map (M.value f)
noncomputable def oracleOp : Op := RR M.menu
noncomputable def F7 : Fn := generator M.oracleOp
noncomputable def number := entry M.oracleOp

theorem listed {f : Fn} {p : Formula} {v b : Nat} (h : M.names f p v)
    (len : p.cost ≤ b) : v ∈ M.menu f b :=
  List.mem_map.mpr ⟨p, Formula.complete.mpr len, M.assigned h⟩

theorem small (f : Fn) : M.oracleOp f 1 = 1 := by
  simp [oracleOp, RR, menu, Formula.at_one, peak]

theorem distinction {g : Fn} (h : Hierarchy M.oracleOp g) : M.F7 ≠ g :=
  not_identical M.small h

theorem fixed_comparison
    (numerals : ∀ n, 10^100 ≤ n → ∀ f : Fn, ∃ p : Formula,
      M.names f p (f n) ∧ p.cost ≤ n) :
    M.oracleOp Nat.succ (10^100) < M.number := by
  apply entry_gt (L := M.menu)
  intro n hn f
  obtain ⟨p, h, len⟩ := numerals n hn f
  exact M.listed h len

-- Constant-size first-order templates. The paper constructs these
-- from ordinal, disjoint union and bijection formulas in set universes.
def Templates : Prop :=
  (∀ i : Nat, (i = 1 ∨ i = 2) → ∃ p : Formula, p.cost ≤ 10000000 ∧
    (∀ k, p.free k → k = i) ∧ ∀ f a, M.sat f a p ↔ a i = M.num 0) ∧
  (∀ i j : Nat, (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) → ∀ d : Nat, d < 2 →
    ∃ p : Formula, p.cost ≤ 10000000 ∧ (∀ k, p.free k → k = i ∨ k = j) ∧
      ∀ f a m, a j = M.num m → (M.sat f a p ↔ a i = M.num (2*m+d)))

theorem numeral (t : M.Templates) (r m i : Nat) (hm : m < 2^r) (hi : i=1 ∨ i=2) :
    ∃ p : Formula, p.cost ≤ (r+1)*100000000 ∧ (∀ k, p.free k → k=i) ∧
      ∀ f a, M.sat f a p ↔ a i = M.num m := by
  induction r generalizing i m with
  | zero =>
    have hz : m = 0 := by simp at hm; omega
    subst m
    obtain ⟨p, h, g⟩ := t.1 i hi
    exact ⟨p, by omega, g⟩
  | succ r ih =>
    let j := 3-i
    have hij : i=1 ∧ j=2 ∨ i=2 ∧ j=1 := by unfold j; omega
    have hne : i ≠ j := by omega
    rw [Nat.pow_succ] at hm
    obtain ⟨p, hp, fp, sp⟩ := ih (m/2) j (by omega) (by omega)
    obtain ⟨q, hq, fq, sq⟩ := t.2 i j hij (m%2) (by omega)
    refine ⟨.ex j (.conj p q), ?_, ?_, ?_⟩
    · simp only [Formula.cost]; omega
    · intro k hk
      simp only [Formula.free] at hk
      rcases hk with ⟨ne, a|b⟩
      · exact (ne (fp k a).symm).elim
      · exact (fq k b).resolve_right (Ne.symm ne)
    · intro f a
      let u := fun y k => if k = j then y else a k
      have h (y : M.U) : M.sat f (u y) p ↔ y = M.num (m/2) := by
        rw [sp]; simp [u]
      have he : M.sat f (u (M.num (m/2))) q ↔ a i = M.num m := by
        rw [sq f _ (m/2) (by simp [u]), Nat.div_add_mod]
        simp [u, hne]
      change (∃ y, M.sat f (u y) p ∧ M.sat f (u y) q) ↔ _
      constructor
      · rintro ⟨y, g, w⟩
        cases (h y).mp g
        exact he.mp w
      · exact fun e => ⟨_, (h _).mpr rfl, he.mpr e⟩

theorem oracle_name (t : M.Templates) (r n : Nat) (h : n < 2^r) (f : Fn) :
    ∃ p : Formula, M.names f p (f n) ∧ p.cost ≤ (r+1)*100000000 + 8 := by
  obtain ⟨p, hp, fp, sp⟩ := M.numeral t r n 1 h (.inl rfl)
  refine ⟨.ex 1 (.conj p (.ask 1 0)), ⟨?_, ?_⟩, ?_⟩
  · intro k hk
    simp only [Formula.free] at hk
    rcases hk with ⟨ne, a|b⟩
    · exact (ne (fp k a).symm).elim
    · exact (b.resolve_left ne).symm
  · intro a
    simp only [sat, sp, ite_true, Nat.zero_ne_one, ite_false]
    constructor
    · rintro ⟨y, hy, k, e, v⟩
      have ke := M.inj (e.symm.trans hy)
      subst k
      exact v
    · exact fun e => ⟨_, rfl, n, rfl, e⟩
  · simp only [Formula.cost]; omega

private theorem large_exp : ∀ j : Nat, 100 ≤ j → (j+1)*1000000000 ≤ 2^j := by
    intro j hj
    induction hj with
    | refl => decide
    | step _ ih =>
      rw [Nat.pow_succ]
      have m := Nat.mul_le_mul_right 2 ih
      rw [Nat.mul_right_comm] at m
      apply Nat.le_trans _ m
      apply Nat.mul_le_mul_right
      omega

theorem room (t : M.Templates) (n : Nat) (hn : 10^100 ≤ n) (f : Fn) :
    ∃ p : Formula, M.names f p (f n) ∧ p.cost ≤ n := by
  let j := n / 1000000000
  have le := large_exp j (by unfold j; omega)
  obtain ⟨p, g, len⟩ := M.oracle_name t j n (by unfold j at *; omega) f
  exact ⟨p, g, by unfold j at *; omega⟩

theorem compare_entry (t : M.Templates) : M.oracleOp Nat.succ (10^100) < M.number :=
  M.fixed_comparison (M.room t)

set_option exponentiation.threshold 1024 in
theorem cubic_comparison (t : M.Templates) :
    M.oracleOp Nat.succ ((10^100)^3) < M.number := by
  let b : Nat := 10^100
  have self : ∀ n, b ≤ n → ∀ f : Fn, f n ∈ M.menu f n := by
    intro n hn f
    obtain ⟨p, h, len⟩ := M.room t n hn f
    exact M.listed h len
  obtain ⟨p, hp, len⟩ :=
    M.oracle_name t 1000 (b^3) (by decide) (M.oracleOp Nat.succ)
  have ok : p.cost ≤ b := Nat.le_trans len (by decide)
  have g := beats_named (L := M.menu) (n := b) (k := 1)
    (by decide) (self b (Nat.le_refl _)) (by decide)
    (M.listed hp ok)
  exact Nat.lt_of_lt_of_le g
    (repeat_le (R := M.oracleOp) (b := b) (by decide)
      (fun _ hn f => named (self _ hn f)) 62)

end Universe
end Fish7
