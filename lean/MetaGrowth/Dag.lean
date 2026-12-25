import MetaGrowth.Quadratic

/-!
# Paper III, Question 9.3. Sharing terms and formulas

A decoded table stores one term or formula per vertex, in reverse topological order.
The label is its unfolding, and the immediate operands must be present in the tail.
Membership witnesses allow equal operands and arbitrary fan-out. Proof lines are
ordered roots in the table. This representation forgets addresses and their bit cost.

The unfolded length can be exponential. The cut rank stays linear, so the two
parameters in `embed_of_rank` together with `Quadratic.absorb` suffice.
-/

namespace MetaGrowth.Hardy.PA.Dag

open Fm Quadratic

inductive Node where
  | term (t : Tm)
  | formula (a : Fm)

open Node

/-- Each edge points to a vertex strictly later in the table. -/
def HasChildren (xs : List Node) : Node → Prop
  | term (.var _) | term .zero | term .one => True
  | term (.add t u) | term (.mul t u) | formula (.eq t u) | formula (.lt t u) =>
      term t ∈ xs ∧ term u ∈ xs
  | formula (.neg a) | formula (.all a) => formula a ∈ xs
  | formula (.imp a b) => formula a ∈ xs ∧ formula b ∈ xs
  | formula (.ball t a) => term t ∈ xs ∧ formula a ∈ xs

def Valid : List Node → Prop
  | [] => True
  | a :: xs => HasChildren xs a ∧ Valid xs

def Covers (xs : List Node) (p : Proof PAax) : Prop :=
  Valid xs ∧ ∀ j < p.L, formula (p.line j) ∈ xs

/-- Adding two absorbs even the two symbols charged at a bounded quantifier. -/
def Small (d : ℕ) : Node → Prop
  | term t => t.size + 2 ≤ 2 * 2^d
  | formula a => a.size + 2 ≤ 2 * 2^d ∧ rank a ≤ 2 * d

private theorem step {d : ℕ} {xs : List Node} (ih : ∀ a ∈ xs, Small d a)
    (a : Node) (h : HasChildren xs a) : Small (d+1) a := by
  have hp := Nat.one_le_two_pow (n := d)
  cases a with
  | term t =>
    cases t with
    | zero | one | var => simp only [Small, Tm.size, pow_succ]; omega
    | add t u | mul t u =>
      have ht := ih (term t) h.1
      have hu := ih (term u) h.2
      simp only [Small, Tm.size, pow_succ] at ht hu ⊢
      omega
  | formula a =>
    cases a with
    | eq t u | lt t u =>
      have ht := ih (term t) h.1
      have hu := ih (term u) h.2
      simp only [Small, size, rank, pow_succ] at ht hu ⊢
      omega
    | neg a | all a =>
      have ha := ih (formula a) h
      simp only [Small, size, rank, pow_succ] at ha ⊢
      omega
    | imp a b =>
      have ha := ih (formula a) h.1
      have hb := ih (formula b) h.2
      simp only [Small, size, rank, pow_succ] at ha hb ⊢
      omega
    | ball t a =>
      have ht := ih (term t) h.1
      have ha := ih (formula a) h.2
      simp only [Small, size, rank, pow_succ] at ht ha ⊢
      split <;> omega

theorem unfold_bound (xs : List Node) (h : Valid xs) :
    ∀ a ∈ xs, Small xs.length a := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    intro a ha
    rw [List.length_cons]
    rcases List.mem_cons.mp ha with rfl | hm
    · exact step (ih h.2) _ h.1
    · have hh := ih h.2 a hm
      cases a <;> simp only [Small, pow_succ] at hh ⊢ <;> omega

theorem line_bounds {xs : List Node} {p : Proof PAax} (h : Covers xs p) (i : ℕ) (hi : i < p.L) :
    (p.line i).size + 2 ≤ 2 * 2^xs.length ∧ rank (p.line i) ≤ 2 * xs.length :=
  unfold_bound xs h.1 _ (h.2 i hi)

/-- Charge one root for every line, including repetitions. -/
def cost (xs : List Node) (p : Proof PAax) := xs.length + p.L

theorem length_bound {xs : List Node} {p : Proof PAax} (h : Covers xs p) :
    p.len ≤ 2 * 2^(cost xs p) := by
  calc
    p.len ≤ ∑ _i ∈ Finset.range p.L, 2 * 2^xs.length :=
      Finset.sum_le_sum fun i hi =>
        (Nat.le_add_right _ 2).trans (line_bounds h i (Finset.mem_range.mp hi)).1
    _ = p.L * (2 * 2^xs.length) := by simp
    _ ≤ 2^p.L * (2 * 2^xs.length) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2 * 2^(cost xs p) := by rw [cost, pow_add]; ring

private theorem control {d n : ℕ} (hn : 2*d+4 ≤ n) :
    2 * (2 * 2^d) + 12 < 2^(n+1) := by
  have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show d + 5 ≤ n+1 by omega)
  rw [pow_add] at h
  have := Nat.one_le_two_pow (n := d)
  omega

/-- A bounded existential theorem with a graph of cost d has a small witness. -/
theorem witness_bound {xs : List Node} {p : Proof PAax} (h : Covers xs p)
    (δ : Fm) (hδ : δ.isB) (hL : 0 < p.L) (last : p.line (p.L-1) = exs δ)
    (n : ℕ) (hn : 2 * cost xs p + 4 ≤ n) :
    ∃ m < Fe0 n, sat δ (scons m (fun _ => 0)) := by
  let ℓ := 2 * 2^(cost xs p)
  let x := 2 * ℓ + 12
  have hlen : p.len ≤ ℓ := length_bound h
  have hr : ∀ i < p.L, ∀ ρ, RkLe (tr (p.line i) ρ) (2 * xs.length) :=
    fun i hi ρ => (tr_rank _ ρ).mono (line_bounds h i hi).2
  have d := embed_of_rank PAax_ok p hlen hr (p.L-1) (by omega)
    x le_rfl (fun _ => 0) (fun _ => Nat.zero_le _)
  rw [last, tr_exs, show p.L-1+1 = p.L by omega] at d
  have cut := Der.elim_iter (show 2 ≤ x by unfold x; omega) (2 * xs.length) d
  obtain ⟨A,hA,hB⟩ := cut.elim0.bound (by
    intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst A
    exact Or.inr ⟨_, rfl, fun i => qf_tr _ _ hδ⟩)
  rw [Set.mem_singleton_iff] at hA
  subst A
  obtain ⟨m,hm,ht⟩ := hB
  have htower := absorb (n := n) (x := x) (M := p.L) (r := 2 * xs.length) (by omega)
    (by have := L_le_len p; unfold x; omega) (by unfold cost at hn; omega) (control hn)
  exact ⟨m, lt_of_le_of_lt hm htower, (tr_true _ _).mp ht⟩

/-- The value is the least witness, so a description reaching the threshold
requires *every* witness to reach it. Extra encoding costs only increase the bound. -/
theorem linear_lower {xs : List Node} {p : Proof PAax} (h : Covers xs p)
    (δ : Fm) (hδ : δ.isB) (hL : 0 < p.L) (last : p.line (p.L-1) = exs δ)
    (n : ℕ) (large : ∀ m, sat δ (scons m (fun _ => 0)) → Fe0 n ≤ m) :
    n < 2 * cost xs p + 4 := by
  by_contra! hn
  obtain ⟨m,hm,hs⟩ := witness_bound h δ hδ hL last n hn
  exact (Nat.not_le_of_lt hm) (large m hs)

/-! ### The shared syntax of unmodified Gentzen jumps

The three fixed guards express OT(b), z < b and z < b + ω^a, with the
appropriate domain restrictions. The combinatorics works for any such guards.
This section accounts for the iterates only, not the complete Hilbert proof.
-/

def Scope (k : ℕ) (a : Fm) : Prop := ∀ v, a.occ v → v < k

structure Guards where
  domain : Fm
  left : Fm
  right : Fm
  domain_ok : Scope 1 domain
  left_ok : Scope 2 left
  right_ok : Scope 3 right

def body (b l r a : Fm) : Fm :=
  all (imp b (imp (all (imp l a)) (all (imp r a))))

def towerFm (g : Guards) (base : Fm) : ℕ → Fm
  | 0 => base
  | k+1 => body g.domain g.left g.right (towerFm g base k)

theorem tower_scope (g : Guards) {base : Fm} (hb : Scope 1 base) (k : ℕ) :
    Scope 1 (towerFm g base k) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    intro v h
    simp only [towerFm, body, occ] at h
    rcases h with hd | ((hl|ha)|(hr|ha))
    · have := g.domain_ok _ hd; omega
    · have := g.left_ok _ hl; omega
    · have := ih _ ha; omega
    · have := g.right_ok _ hr; omega
    · have := ih _ ha; omega

private theorem subst_id (a : Fm) : a.subst Tm.var = a := by
  have tm (t : Tm) : t.subst Tm.var = t := by
    induction t <;> simp_all [Tm.subst]
  have hl : lift Tm.var = Tm.var := by funext i; cases i <;> rfl
  induction a <;> simp only [subst, *]

private theorem unchanged {k : ℕ} {a : Fm} (ha : Scope k a) (σ : ℕ → Tm)
    (hσ : ∀ i < k, σ i = Tm.var i) : a.subst σ = a :=
  (subst_congr a (fun i hi => hσ i (ha i hi))).trans (subst_id a)

/-- After arbitrary outer substitution only the right guard can change.
Both operands still point to exactly the same previous iterate. -/
theorem shared_tail (g : Guards) {base : Fm} (hb : Scope 1 base) (k : ℕ) (σ : ℕ → Tm) :
    (towerFm g base (k+1)).subst σ =
      body g.domain g.left (g.right.subst (lift (lift σ))) (towerFm g base k) := by
  have h1 : ∀ i < 1, lift σ i = Tm.var i := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  have h2 : ∀ i < 2, lift (lift σ) i = Tm.var i := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  simp only [towerFm, body, subst, unchanged g.domain_ok _ h1, unchanged g.left_ok _ h2,
    unchanged (tower_scope g hb k) (lift (lift σ)) (fun i hi => h2 i (by omega))]

def block (g : Guards) (a : Fm) (xs : List Node) : List Node :=
  let l := imp g.left a
  let r := imp g.right a
  let c := imp (all l) (all r)
  formula (all (imp g.domain c)) :: formula (imp g.domain c) :: formula c ::
    formula (all l) :: formula (all r) :: formula l :: formula r :: xs

def Ready (g : Guards) (a : Fm) (xs : List Node) :=
  Valid xs ∧ formula g.domain ∈ xs ∧ formula g.left ∈ xs ∧
  formula g.right ∈ xs ∧ formula a ∈ xs

theorem block_ok (g : Guards) (a : Fm) (xs : List Node) (h : Ready g a xs) :
    Ready g (body g.domain g.left g.right a) (block g a xs) := by
  obtain ⟨hv,hd,hl,hr,ha⟩ := h
  simp only [Ready, block, body, Valid, HasChildren, List.mem_cons, hv, hd, hl, hr, ha,
    and_true, true_or, or_true, eq_self]

def table (g : Guards) (base : Fm) (xs : List Node) : ℕ → List Node
  | 0 => xs
  | k+1 => block g (towerFm g base k) (table g base xs k)

/-- Seven new vertices per jump suffice once the fixed guards and seed are stored. -/
theorem tower_table (g : Guards) (base : Fm) (xs : List Node) (h : Ready g base xs) (k : ℕ) :
    Ready g (towerFm g base k) (table g base xs k) ∧
    (table g base xs k).length = xs.length + 7*k := by
  induction k with
  | zero => exact ⟨h, by simp [table]⟩
  | succ k ih =>
    refine ⟨block_ok _ _ _ ih.1, ?_⟩
    simp only [table, block, List.length_cons, ih.2]
    omega

theorem unfolded_tower (g : Guards) (base : Fm) (k : ℕ) :
    2^k ≤ (towerFm g base k).size := by
  induction k with
  | zero => exact size_pos' _
  | succ k ih =>
    simp only [towerFm, body, size, pow_succ]
    omega

/-! ### A second bound from the sum of the logical depths of the lines -/

def depthSum (p : Proof PAax) := ∑ j ∈ Finset.range p.L, ht (p.line j)

private theorem mark_mass (a : Fm) (k : ℕ) :
    (marks k a).sum ≤ (2^k - 1) * ht a := by
  induction k generalizing a with
  | zero => simp [marks]
  | succ k ih =>
    have hp := Nat.one_le_two_pow (n := k)
    have e : 2^(k+1) - 1 = (2^k-1) + (2^k-1) + 1 := by rw [pow_succ]; omega
    rw [e, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have sub (b : Fm) (h : ht b ≤ ht a) :
        (marks k b).sum ≤ (2^k-1) * ht a :=
      (ih b).trans (Nat.mul_le_mul_left _ h)
    cases a with
    | eq | lt => simp [marks]
    | neg a | all a | ball _ a =>
      have := sub a (by simp [ht])
      simp only [marks, List.sum_cons]; omega
    | imp a b =>
      have := sub a (by simp only [ht]; omega)
      have := sub b (by simp only [ht]; omega)
      simp only [marks, List.sum_cons, List.sum_append]; omega

theorem depth_mass (p : Proof PAax) : (depths p).sum ≤ 15 * depthSum p + 21 := by
  have app (l : List Fm) (a : Fm) :
      (support (l ++ [a])).sum = (support l).sum + (marks 4 a).sum := by
    induction l <;> simp_all [support, Nat.add_assoc]
  have h (k : ℕ) : (support ((List.range k).map p.line)).sum ≤
      15 * ∑ i ∈ Finset.range k, ht (p.line i) := by
    induction k with
    | zero => simp [support]
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, app, Finset.sum_range_succ, Nat.mul_add]
      exact Nat.add_le_add ih (mark_mass _ 4)
  unfold depths
  rw [List.sum_append]
  exact Nat.add_le_add_right (h _) 21

private theorem w2_le {n : ℕ} (hn : 1 ≤ n) : 2^(n+1) ≤ H W2 n := by
  have := H_W2 n
  have := Nat.mul_le_mul_left (2^(n+1)) (show 2 ≤ n+1 by omega)
  have := Nat.one_le_two_pow (n := n+1)
  omega

/-- One more application of H_{ω²} absorbs the exponential cost of unfolding
even when the graph itself has quadratic size. -/
theorem absorb_exp {n x M : ℕ} (hn : 32 ≤ n) (hx : M+4 ≤ x)
    (hp : x < 2^(n*n+12)) : H (iterOp (n-1) (omul3 M)) x < Fe0 n := by
  have h1 : Reach x (omul3 M) (omul3 (x+1)) := reach_replicate_le x _ (by omega)
  have h2 : Reach x (omul3 (x+1)) (opow (fin 4)) := by
    have : P x (opow (fin 4)) = omul3 (x+1) := by
      simp [opow, fin, omul3, P, List.replicate_succ, zero]
    rw [← this]; exact Reach.step _ _
  have h3 : Reach x (opow (fin 4)) (tower 2) :=
    reach_opow (fin_reach x (by omega) _ (by simp [tower, opow, IsFin, one, zero]))
  have hb := reach_iterOp (h1.trans (h2.trans h3)) (n-1)
  rw [iterOp_tower, show 2 + (n-1) = n+1 by omega] at hb
  have hw : Reach n W2 (tower 2) :=
    reach_opow (fin_reach n (by omega) _ (by simp [tower, opow, IsFin, one, zero]))
  have hy := (w2_le (show 1 ≤ n by omega)).trans (H_reach hw)
  have hy' := (pow_bound n hn).trans_le hy
  have hz : x < H (tower 2) (H (tower 2) n) := by
    refine hp.trans_le ((Nat.pow_le_pow_right (by decide)
      (show n*n+12 ≤ H (tower 2) n + 1 by omega)).trans ?_)
    exact (w2_le (by omega)).trans (H_reach (reach_opow
      (fin_reach _ (by omega) _ (by simp [tower, opow, IsFin, one, zero]))))
  rw [← H_add] at hz
  have hm : x < H (tower (n+1)) n :=
    hz.trans_le (H_reach ((reach_double (by omega) 1).trans (reach_tower_le n (by omega))))
  refine lt_of_le_of_lt (H_reach hb) (lt_of_lt_of_le (H_strictMono _ hm) ?_)
  rw [← H_add, Fe0, F_eq_H]
  exact H_reach (reach_double (by omega) n)

/-- Under a quadratic ceiling on graph size, the total depth must be quadratic. -/
theorem depth_witness {xs : List Node} {p : Proof PAax} (h : Covers xs p)
    (δ : Fm) (hδ : δ.isB) (hL : 0 < p.L) (last : p.line (p.L-1) = exs δ)
    (n : ℕ) (hn : 32 ≤ n) (hd : cost xs p ≤ n*n) (hs : 256 * depthSum p ≤ n*n) :
    ∃ m < Fe0 n, sat δ (scons m (fun _ => 0)) := by
  have hr : ∀ i < (trimmed p).L, ∀ ρ, RkLe (tr ((trimmed p).line i) ρ) (n-1) := by
    intro i _ ρ
    apply (tr_rank _ _).mono
    change rank (trim (depths p) (p.line i)) ≤ n-1
    have := rank_square (depths p) (p.line i)
    have := depth_mass p
    by_contra! hbad
    have := Nat.mul_le_mul (show n ≤ rank (trim (depths p) (p.line i)) by omega)
      (show n ≤ rank (trim (depths p) (p.line i)) by omega)
    have := Nat.mul_le_mul hn hn
    omega
  let x := 2*(4*p.len)+12
  have v := vis p (p.L-1) (by omega)
  rw [last] at v
  obtain ⟨he,hb,heq⟩ := end_ok (depths p) δ v hδ
  have d := embed_of_rank PAax_ok (trimmed p) (len_trim p) hr (p.L-1)
    (show p.L-1 < p.L by omega) x le_rfl (fun _ => 0) (fun _ => Nat.zero_le _)
  change Der _ x _ {tr (trim (depths p) (p.line (p.L-1))) _} at d
  rw [last,he,tr_exs,show p.L-1+1 = p.L by omega] at d
  have cut := Der.elim_iter (show 2 ≤ x by unfold x; omega) (n-1) d
  obtain ⟨A,hA,hB⟩ := cut.elim0.bound (by
    intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst A
    exact Or.inr ⟨_, rfl, fun i => qf_tr _ _ hb⟩)
  rw [Set.mem_singleton_iff] at hA
  subst A
  obtain ⟨m,hm,ht⟩ := hB
  have hp : x < 2^(n*n+12) := by
    have := length_bound h
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
    have := Nat.one_le_two_pow (n := n*n)
    rw [pow_add]
    unfold x
    omega
  have hh := absorb_exp (M := p.L) hn (by have := L_le_len p; unfold x; omega) hp
  exact ⟨m, hm.trans_lt hh, (heq _).mp ((tr_true _ _).mp ht)⟩

/-- A path in line j can charge at most one unit to each logical vertex it visits.
The charge hypothesis follows by double counting if each vertex is reachable
from at most b line roots. -/
theorem reuse_lower {xs : List Node} {p : Proof PAax} (h : Covers xs p)
    (δ : Fm) (hδ : δ.isB) (hL : 0 < p.L) (last : p.line (p.L-1) = exs δ)
    (n b : ℕ) (hn : 32 ≤ n) (hb : 1 ≤ b) (charge : depthSum p ≤ b * xs.length)
    (large : ∀ m, sat δ (scons m (fun _ => 0)) → Fe0 n ≤ m) :
    n*n < 256 * (b * cost xs p) := by
  have h1 := Nat.mul_le_mul_left b (show xs.length ≤ cost xs p by unfold cost; omega)
  have h2 := Nat.mul_le_mul_right (cost xs p) hb
  by_contra! hsmall
  obtain ⟨m,hm,hs⟩ := depth_witness h δ hδ hL last n hn (by omega) (by omega)
  exact (Nat.not_le_of_lt hm) (large m hs)

/-! ### Certificates of bounded sharing

Number vertices from the tail. Row j selects a dependency-closed subtable
containing its root. The same vertex can be selected in at most b rows.
Equal unfoldings may have different copies in the table.
-/

def view (use : ℕ → Bool) : List Node → List Node
  | [] => []
  | a :: xs => if use xs.length then a :: view use xs else view use xs

def BoundedUse (xs : List Node) (p : Proof PAax) (b : ℕ) (use : ℕ → ℕ → Bool) :=
  (∀ j < p.L, Valid (view (use j) xs) ∧ formula (p.line j) ∈ view (use j) xs) ∧
  (∀ i < xs.length, (∑ j ∈ Finset.range p.L, if use j i then 1 else 0 : ℕ) ≤ b)

theorem height_bound (xs : List Node) (h : Valid xs) :
    ∀ a, formula a ∈ xs → ht a ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    intro a ha
    rw [List.length_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hh := h.1
      have sub := ih h.2
      cases a with
      | eq | lt => simp [ht]
      | neg a | all a =>
        have := sub a hh
        simp only [ht]; omega
      | ball t a =>
        have := sub a hh.2
        simp only [ht]; omega
      | imp a c =>
        have := sub a hh.1
        have := sub c hh.2
        simp only [ht]; omega
    · exact Nat.le_succ_of_le (ih h.2 _ hmem)

theorem count_views (xs : List Node) (L b : ℕ) (use : ℕ → ℕ → Bool)
    (h : ∀ i < xs.length, (∑ j ∈ Finset.range L, if use j i then 1 else 0 : ℕ) ≤ b) :
    (∑ j ∈ Finset.range L, (view (use j) xs).length) ≤ b * xs.length := by
  induction xs with
  | nil => simp [view]
  | cons a xs ih =>
    have e (j : ℕ) : (view (use j) (a :: xs)).length =
        (view (use j) xs).length + (if use j xs.length then 1 else 0) := by
      rw [view]; split <;> simp
    simp only [e, Finset.sum_add_distrib, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (by simp; omega))) (h _ (by simp))

theorem bounded_use_lower {xs : List Node} {p : Proof PAax} (h : Covers xs p)
    (δ : Fm) (hδ : δ.isB) (hL : 0 < p.L) (last : p.line (p.L-1) = exs δ)
    (n b : ℕ) (hn : 32 ≤ n) (hb : 1 ≤ b) {use : ℕ → ℕ → Bool}
    (hu : BoundedUse xs p b use)
    (large : ∀ m, sat δ (scons m (fun _ => 0)) → Fe0 n ≤ m) :
    n*n < 256 * (b * cost xs p) := by
  refine reuse_lower h δ hδ hL last n b hn hb ?_ large
  refine le_trans ?_ (count_views xs p.L b use hu.2)
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hv,hm⟩ := hu.1 j (Finset.mem_range.mp hj)
  exact height_bound _ hv _ hm

end MetaGrowth.Hardy.PA.Dag
