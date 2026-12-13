import Std

/-!
  MetaGrowth / Paper II. Finite parts of the Q10 proofs.
  Tested using Lean 4.35.0 with the standard library only.
  States can be nodes of an infinitely splitting tree, with pick taking
  the least admissible child at or above a given lower bound.
  Statements below do not axiomatize projective sets or Turing reducibility.
-/
namespace Q10

universe u
variable {α : Type u}

def top (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => max (f a) (top f l)

theorem top_ge {a : α} {l : List α} (f : α → Nat) (ha : a ∈ l) :
    f a ≤ top f l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [top]
    rcases ha with h | h
    · subst a; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

structure Machine (α : Type u) where
  root : α
  pick : α → Nat → Nat
  lower : ∀ a k, k ≤ pick a k
  extend : α → Nat → α

namespace Machine
variable (M : Machine α)

def layer : Nat → Nat × List α
  | 0 => (0, [M.root])
  | q + 1 =>
    let z := layer q
    let f := fun a => M.pick a z.1
    (max z.1 (top f z.2) + 1, z.2 ++ z.2.map (fun a => M.extend a (f a)))

def L (q : Nat) := (M.layer q).1
def states (q : Nat) := (M.layer q).2
def label (a : α) (q : Nat) := M.pick a (M.L q)
def move (a : α) (q : Nat) := M.extend a (M.label a q)

theorem L_step (q : Nat) :
    M.L (q+1) = max (M.L q) (top (fun a => M.label a q) (M.states q)) + 1 := by
  simp [L, layer, label, states]

theorem states_step (q : Nat) :
    M.states (q+1) = M.states q ++ (M.states q).map (fun a => M.move a q) := by
  simp [states, layer, move, label, L]

theorem L_grows (q : Nat) : M.L q < M.L (q+1) := by
  rw [M.L_step]; omega

theorem L_ge (q : Nat) : q ≤ M.L q := by
  induction q with
  | zero => omega
  | succ q h => have := M.L_grows q; omega

theorem L_mono {q r : Nat} (h : q ≤ r) : M.L q ≤ M.L r := by
  induction r with
  | zero => have : q = 0 := by omega
            subst q; exact Nat.le_refl _
  | succ r ih =>
    by_cases he : q = r + 1
    · subst q; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (M.L_grows r))

theorem states_mono {q r : Nat} {a : α} (h : q ≤ r) (ha : a ∈ M.states q) :
    a ∈ M.states r := by
  induction r with
  | zero => have : q = 0 := by omega
            subst q; exact ha
  | succ r ih =>
    by_cases he : q = r + 1
    · subst q; exact ha
    · rw [M.states_step]; exact List.mem_append.mpr (.inl (ih (by omega)))

theorem band {q : Nat} {a : α} (h : a ∈ M.states q) :
    M.L q ≤ M.label a q ∧ M.label a q < M.L (q+1) := by
  refine ⟨M.lower _ _, ?_⟩
  rw [M.L_step]
  have := top_ge (fun x => M.label x q) h
  omega

theorem moved {q : Nat} {a : α} (h : a ∈ M.states q) :
    M.move a q ∈ M.states (q+1) := by
  rw [M.states_step]
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,h,rfl⟩))

def run (q : Nat → Nat) : Nat → α
  | 0 => M.root
  | i + 1 => M.move (run q i) (q i)

def out (q : Nat → Nat) (i : Nat) := M.label (M.run q i) (q i)

theorem reachable {q : Nat → Nat} (inc : ∀ i, q i < q (i+1)) (i : Nat) :
    M.run q i ∈ M.states (q i) := by
  induction i with
  | zero =>
    apply M.states_mono (Nat.zero_le (q 0))
    simp [states, layer, run]
  | succ i ih =>
    exact M.states_mono (inc i) (M.moved ih)

theorem separated {q r : Nat → Nat}
    (hq : ∀ i, q i < q (i+1)) (hr : ∀ i, r i < r (i+1))
    {i k : Nat} (h : q i < r k) : M.out q i < M.out r k := by
  exact Nat.lt_of_lt_of_le (M.band (M.reachable hq i)).2
    (Nat.le_trans (M.L_mono h) (M.band (M.reachable hr k)).1)

theorem out_ge (q : Nat → Nat) (i : Nat) : q i ≤ M.out q i :=
  Nat.le_trans (M.L_ge _) (M.lower _ _)

theorem prefix_run {q r : Nat → Nat} {i : Nat} (h : ∀ k, k < i → q k = r k) :
    M.run q i = M.run r i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [run, ih (fun k hk => h k (by omega)), h i (by omega)]

theorem prefix_out {q r : Nat → Nat} {i : Nat} (h : ∀ k, k ≤ i → q k = r k) :
    M.out q i = M.out r i := by
  unfold out
  rw [M.prefix_run (q:=q) (r:=r) (i:=i) (fun k hk => h k (by omega)), h i (Nat.le_refl _)]

end Machine

/-- A pair records the first eligible row and a payload. Each contribution
    is positive, even when the payload itself is zero. -/
abbrev Event := Nat × Nat

def weight (i : Nat) : List Event → Nat
  | [] => 0
  | e :: l => (if e.1 ≤ i then e.2 + 1 else 0) + weight i l

def score (base : Nat) (l : List Event) (i : Nat) := base + i + weight i l

theorem rising (b : Nat) (l : List Event) (i : Nat) :
    score b l i < score b l (i+1) := by
  have h : weight i l ≤ weight (i+1) l := by
    induction l with
    | nil => simp [weight]
    | cons e l ih => simp only [weight]; split <;> split <;> omega
  unfold score
  omega

theorem weight_append (i : Nat) (a b : List Event) :
    weight i (a ++ b) = weight i a + weight i b := by
  induction a with
  | nil => simp [weight]
  | cons e l ih => simp only [List.cons_append, weight, ih]; omega

theorem weight_le_of_mem {i : Nat} {e : Event} {l : List Event}
    (hm : e ∈ l) (h : e.1 ≤ i) : e.2 < weight i l := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    simp only [weight]
    rcases List.mem_cons.mp hm with he | he
    · subst a; rw [ite_eq_left h]; omega
    · have := ih he; omega

theorem slot_rises (M : Machine α) (b i : Nat) (l : List Event)
    (e : Event) (h : e.1 ≤ i) :
    M.out (score b l) i < M.out (score b (l ++ [e])) i := by
  apply M.separated (rising _ _) (rising _ _)
  unfold score
  rw [weight_append]
  simp only [weight, ite_eq_left h]
  omega

theorem raw_below (M : Machine α) (b i : Nat) (l : List Event)
    (e : Event) (hm : e ∈ l) (h : e.1 ≤ i) :
    e.2 < M.out (score b l) i := by
  apply Nat.lt_of_lt_of_le _ (M.out_ge _ _)
  have := weight_le_of_mem hm h
  unfold score
  omega

def cut (i : Nat) (l : List Event) := l.filter (fun e => decide (e.1 ≤ i))

theorem weight_cut {k i : Nat} (h : k ≤ i) (l : List Event) :
    weight k (cut i l) = weight k l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases he : e.1 ≤ i
    · simp [cut, he, weight] at ih ⊢
      rw [ih]
    · have hk : ¬e.1 ≤ k := by omega
      simp [cut, he, weight, hk] at ih ⊢
      exact ih

theorem coherent (M : Machine α) (b i : Nat) (l : List Event) :
    M.out (score b (cut i l)) i = M.out (score b l) i := by
  apply M.prefix_out
  intro k hk
  unfold score
  rw [weight_cut hk]

theorem successive (M : Machine α) (b i : Nat) (l : List Event) :
    M.out (score b (cut i l)) i < M.out (score b l) (i+1) := by
  rw [coherent]
  exact M.separated (rising _ _) (rising _ _) (rising b l i)

/-- Maximum formula for simultaneous value and complexity records. -/
def Greatest (P : Nat → Prop) (x : Nat) := P x ∧ ∀ y, P y → y ≤ x

structure Tracks where
  A : Nat → Nat
  B : Nat → Nat → Nat
  K : Nat → Nat
  start : Nat
  big : ∀ j, start ≤ j → j < A j
  hard : ∀ j t, start ≤ j → t ≤ 1 → j < K (B j t)
  small : ∀ j t, start ≤ j → t ≤ 1 → B j t < A j
  easy : ∀ j t, start ≤ j → t ≤ 1 → K (A j + t) < K (B j 0)
  gap : ∀ j k, start ≤ j → j < k → A j + 1 < A k
  ordered : ∀ j k t u, start ≤ j → start ≤ k → t ≤ 1 → u ≤ 1 →
    2*j + t < 2*k + u → K (B j t) < K (B k u)

namespace Tracks

variable (F : Tracks)
theorem records {p a c : Nat} {P : Nat → Prop}
    (hp : F.start ≤ p) (ha : a ≤ 1) (hc : c ≤ 1)
    (attA : P (F.A p + a)) (attB : P (F.B p c))
    (casesP : ∀ x, P x → (x < p ∧ F.K x < p) ∨
      ∃ j t, F.start ≤ j ∧ j ≤ p ∧ t ≤ 1 ∧
      ((x = F.A j + t ∧ (j = p → t ≤ a)) ∨
       (x = F.B j t ∧ (j = p → t ≤ c)))) :
    Greatest P (F.A p + a) ∧ Greatest (fun k => ∃ x, P x ∧ F.K x = k) (F.K (F.B p c)) := by
  have bounds : ∀ x, P x → x ≤ F.A p + a ∧ F.K x ≤ F.K (F.B p c) := by
    intro x hx
    rcases casesP x hx with raw | ⟨j,t,hj,hjp,ht,H⟩
    · have := F.big p hp
      have := F.hard p c hp hc
      omega
    · have vb : F.A j + 0 ≤ F.A p + a := by
        by_cases h : j = p
        · subst j; omega
        · have := F.gap j p hj (by omega); omega
      have kb : ∀ u, u ≤ 1 → (j = p → u ≤ c) →
          F.K (F.B j u) ≤ F.K (F.B p c) := by
        intro u hu he
        by_cases h : j = p ∧ u = c
        · rw [h.1, h.2]; exact Nat.le_refl _
        · exact Nat.le_of_lt (F.ordered j p u c hj hp hu hc (by omega))
      rcases H with ⟨rfl,ht'⟩ | ⟨rfl,ht'⟩
      · have easy := F.easy j t hj ht
        have low := kb 0 (by omega) (by omega)
        by_cases h : j = p
        · subst j; omega
        · have := F.gap j p hj (by omega); omega
      · have := F.small j t hj ht
        exact ⟨by omega, kb t ht ht'⟩
  refine ⟨⟨attA, fun x hx => (bounds x hx).1⟩, ⟨⟨_,attB,rfl⟩, ?_⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (bounds x hx).2

end Tracks

/- Finitely branching trees as a root and finite successor lists.
    Use a fresh root if the empty word is absent. -/
namespace Levels
variable (ch : α → List α)
def reaches (a : α) : Nat → Prop
  | 0 => True
  | n+1 => ∃ b ∈ ch a, reaches b n

def tall (a : α) := ∀ n, reaches ch a n
def hasPath (a : α) := ∃ p : Nat → α, p 0 = a ∧ ∀ i, p (i+1) ∈ ch (p i)

theorem down {n m : Nat} (h : m ≤ n) (a : α) (ha : reaches ch a n) :
    reaches ch a m := by
  induction m generalizing a n with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨b,hb,hr⟩ := ha
      exact ⟨b,hb,ih (by omega : m ≤ n) b hr⟩

theorem common_cut (l : List α) (h : ∀ b ∈ l, ¬ tall ch b) :
    ∃ n, ∀ b ∈ l, ¬ reaches ch b n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    have hna : ¬ ∀ n, reaches ch a n := h a (by simp)
    obtain ⟨n,hn⟩ := Classical.not_forall.mp hna
    obtain ⟨m,hm⟩ := ih (fun b hb => h b (List.mem_cons.mpr (.inr hb)))
    refine ⟨max n m, ?_⟩
    intro b hb hr
    rcases List.mem_cons.mp hb with he | he
    · subst b; exact hn (down ch (Nat.le_max_left n m) _ hr)
    · exact hm b he (down ch (Nat.le_max_right n m) _ hr)

theorem next_tall (a : α) (ha : tall ch a) : ∃ b ∈ ch a, tall ch b := by
  apply Classical.byContradiction
  intro h
  obtain ⟨n,hn⟩ := common_cut ch (ch a) (fun b hb ht => h ⟨b,hb,ht⟩)
  obtain ⟨b,hb,hr⟩ := ha (n+1)
  exact hn b hb hr

theorem path_iff (a : α) : hasPath ch a ↔ tall ch a := by
  constructor
  · rintro ⟨p,rfl,hp⟩ n
    have all : ∀ i, reaches ch (p i) n := by
      induction n with
      | zero => intro i; trivial
      | succ n ih => exact fun i => ⟨_,hp i,ih (i+1)⟩
    exact all 0
  · intro ha
    let V := {x : α // tall ch x}
    have ex : ∀ v : V, ∃ w : V, w.val ∈ ch v.val := by
      intro v
      obtain ⟨b,hb,ht⟩ := next_tall ch v.val v.property
      exact ⟨⟨b,ht⟩,hb⟩
    let step := fun v : V => Classical.choose (ex v)
    let p : Nat → V := Nat.rec ⟨a,ha⟩ (fun _ v => step v)
    exact ⟨fun i => (p i).val,rfl,fun i => Classical.choose_spec (ex (p i))⟩

theorem empty_iff (a : α) :
    (¬ hasPath ch a) ↔ ∃ n, ¬ reaches ch a n := by
  rw [path_iff, tall]
  exact ⟨Classical.not_forall.mp,fun ⟨n,hn⟩ h => hn (h n)⟩

theorem cutoff_iff (a : α) (q : Nat) :
    ((¬hasPath ch a) → ∃ n, n ≤ q ∧ ¬reaches ch a n) ↔
    ((¬hasPath ch a) ↔ ¬reaches ch a q) := by
  constructor
  · intro h
    refine ⟨?_,fun hn hp => hn ((path_iff ch a).mp hp q)⟩
    intro hn hq
    obtain ⟨n,hle,he⟩ := h hn
    exact he (down ch hle a hq)
  · exact fun h hn => ⟨q,Nat.le_refl _,h.mp hn⟩

end Levels

#print axioms Levels.empty_iff
#print axioms Levels.cutoff_iff
#print axioms Machine.separated
#print axioms coherent
#print axioms successive
#print axioms slot_rises
#print axioms raw_below
#print axioms Tracks.records
end Q10

