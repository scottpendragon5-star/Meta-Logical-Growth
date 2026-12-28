import Std

/- Paper IX. The numerical optimization is parametric in a seed evaluator.
   The BM4 facts behind the hypotheses are proved in the paper. -/
namespace PaperIX

def best (b : Nat) := 2^(b+1) - 1
def budget (h b : Nat) := 2*h+4+b
def index (d b : Nat) := 2^(2*d+1+b) - 1

structure Seed (F : Nat → Nat → Nat) : Prop where
  strict : ∀ r x y, 0 < r → x < y → F r x < F r y
  jump : ∀ r x, 0 < r → 0 < x → F r (4*(x+1)) ≤ F (r+1) x
  small : 2^11 ≤ F 2 1
  large : ∀ x, 0 < x → 2^(2*x+2) ≤ F 2 x

variable {F : Nat → Nat → Nat}

theorem mono (H : Seed F) {r x y : Nat} (hr : 0 < r) (h : x ≤ y) :
    F r x ≤ F r y := by
  by_cases e : x = y
  · simp [e]
  · exact Nat.le_of_lt (H.strict r x y hr (by omega))

theorem index_zero (b : Nat) : index 0 b = best b := by
  simp [index, best, Nat.add_comm]

theorem next_index (d b : Nat) : index (d+1) b + 1 = 4 * (index d b + 1) := by
  unfold index
  rw [show 2*(d+1)+1+b = (2*d+1+b)+2 by omega, Nat.pow_add]
  have p := Nat.lt_two_pow_self (n := 2*d+1+b)
  rw [show 2^2 = (4:Nat) by decide]
  omega

theorem index_bound (d b : Nat) : 2*d+1+b ≤ index d b := by
  unfold index
  have := Nat.lt_two_pow_self (n := 2*d+1+b)
  omega

theorem rise (H : Seed F) (r d b : Nat) (hr : 0 < r) :
    F r (index d b) ≤ F (r+d) (best b) := by
  induction d generalizing r with
  | zero => simp [index_zero]
  | succ d ih =>
    have t := next_index d b
    have l := index_bound d b
    rw [show r + (d+1) = r+1+d by omega]
    exact Nat.le_trans (mono H hr (by omega : index (d+1) b ≤ 4*(index d b+1)))
      (Nat.le_trans (H.jump r _ hr (by omega)) (ih (r+1) (by omega)))

theorem stronger_index (d b : Nat) (hd : 1 ≤ d) :
    2*d+5+b ≤ index d b := by
  cases d with
  | zero => omega
  | succ d =>
    have t := next_index d b
    have l := index_bound d b
    omega

theorem beats_literal (H : Seed F) {h b : Nat} (hh : 2 ≤ h) (hb : b ≤ 1) :
    2^(budget h b) ≤ F h (best b) := by
  by_cases e : h = 2
  · subst h
    have l := index_bound 0 b
    rw [index_zero] at l
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold budget; omega : budget 2 b ≤ 11))
      (Nat.le_trans H.small (mono H (by decide) (by omega)))
  · let d := h - 2
    have hd : 1 ≤ d := by unfold d; omega
    have t := stronger_index d b hd
    have k : h = 2+d := by unfold d; omega
    have lt : budget h b ≤ 2 * index d b + 2 := by unfold budget; omega
    have a := rise H 2 d b (by decide)
    rw [← k] at a
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) lt)
      (Nat.le_trans (H.large _ (by omega)) a)

-- The third alternative records the width-sensitive hitting lemma.
inductive Candidate (F : Nat → Nat → Nat) (N : Nat) : Nat → Prop
  | numeral (v : Nat) (low : v < 2^N) : Candidate F N v
  | seed (r x e : Nat) (hr : 1 ≤ r) (he : 1 ≤ e)
      (fits : 2*r+3+e ≤ N) (bits : x < 2^e) : Candidate F N (F r x)
  | wide (s w x e v : Nat) (hs : 1 ≤ s) (hw : 3 ≤ w) (he : 1 ≤ e)
      (fits : (s+1)*w+1+e ≤ N) (bits : x < 2^e)
      (hit : ∀ t, w ≤ t+2 → x ≤ t → v < F (s+1) t) : Candidate F N v

theorem wide_budget {s w e h b : Nat}
    (hs : 1 ≤ s) (hw : 3 ≤ w) (he : 1 ≤ e) (_hh : 2 ≤ h) (hb : b ≤ 1)
    (fits : (s+1)*w+1+e ≤ budget h b) :
    s+1 ≤ h ∧ e ≤ 2*(h-(s+1))+1+b ∧ w ≤ index (h-(s+1)) b + 2 := by
  unfold budget at fits
  have a := Nat.mul_le_mul_left (s+1) hw
  have u := Nat.mul_le_mul_right w (show 2 ≤ s+1 by omega)
  have m := Nat.mul_le_mul_left (s+1-2) hw
  have eq : (s+1-2)*w + 2*w = (s+1)*w := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have j : s+1 ≤ h := by omega
  have z := index_bound (h-(s+1)) b
  by_cases d : h = s+1
  · omega
  · have k := stronger_index (h-(s+1)) b (by omega)
    omega

theorem envelope (H : Seed F) {h b : Nat} (hh : 2 ≤ h) (hb : b ≤ 1) :
    Candidate F (budget h b) (F h (best b)) ∧
      ∀ v, Candidate F (budget h b) v → v ≤ F h (best b) := by
  constructor
  · apply Candidate.seed h (best b) (b+1) (by omega) (by omega) (by unfold budget; omega)
    unfold best
    have := Nat.lt_two_pow_self (n := b+1)
    omega
  intro v hv
  cases hv with
  | numeral v low => exact Nat.le_trans (Nat.le_of_lt low) (beats_literal H hh hb)
  | seed r x e hr he fits bits =>
    unfold budget at fits
    have j : r ≤ h := by omega
    have z := Nat.pow_le_pow_right (n := 2) (by decide)
      (show e ≤ 2*(h-r)+1+b by omega)
    have a := rise H r (h-r) b hr
    rw [Nat.add_sub_of_le j] at a
    exact Nat.le_trans (mono H hr (by unfold index; omega : x ≤ index (h-r) b)) a
  | wide s w x e v hs hw he fits bits hit =>
    obtain ⟨j, k, l⟩ := wide_budget hs hw he hh hb fits
    have z := Nat.pow_le_pow_right (n := 2) (by decide) k
    have a := rise H (s+1) (h-(s+1)) b (by omega)
    rw [Nat.add_sub_of_le j] at a
    exact Nat.le_trans (Nat.le_of_lt (hit _ l (by unfold index; omega))) a

-- Exact-length lower bounds, including the bit immediately before a new row.
theorem previous (H : Seed F) {h : Nat} (hh : 3 ≤ h)
    {v : Nat} (hv : Candidate F (2*h+3) v) : v < F h 1 := by
  rw [show 2*h+3 = budget (h-1) 1 by unfold budget; omega] at hv
  have a := (envelope H (h := h-1) (b := 1) (by omega) (by decide)).2 v hv
  have c := H.strict (h-1) (best 1) 8 (by omega) (by decide)
  have d := H.jump (h-1) 1 (by omega) (by decide)
  rw [Nat.sub_add_cancel (by omega)] at d
  exact Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le c d)

theorem extra_bit (H : Seed F) {h : Nat} (hh : 2 ≤ h)
    {v : Nat} (hv : Candidate F (2*h+4) v) : v < F h 3 := by
  have a := (envelope H (h := h) (b := 0) hh (by decide)).2 v hv
  exact Nat.lt_of_le_of_lt a (H.strict h _ _ (by omega) (by decide))

-- A binary-height macro of length N uses i bits for height, e for input.
def expanded (N : Nat) := 2^(N-1)+2
def peak (N : Nat) := 2^(N-2)-1

theorem unpack {N i e h : Nat} (hi : 1 ≤ i) (he : 1 ≤ e)
    (fits : i+1+e ≤ N) (bits : h < 2^i) : 2*h+3+e ≤ expanded N := by
  have a : 2^i + (e-1) ≤ 2^(N-2) := by
    have more (k : Nat) : 2^i + k ≤ 2^(i+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ i k, Nat.pow_succ]
        have := Nat.lt_two_pow_self (n := i+k)
        omega
    exact Nat.le_trans (more (e-1)) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold expanded
  rw [show N-1 = (N-2)+1 by omega, Nat.pow_succ]
  omega

theorem peak_size {N : Nat} (hN : 4 ≤ N) :
    3 ≤ peak N ∧ peak N < 2^(N-2) ∧ expanded N = 2*peak N+4 := by
  unfold peak expanded
  rw [show N-1 = (N-2)+1 by omega, Nat.pow_succ]
  have a := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ N-2 by omega)
  rw [show (2:Nat)^2 = 4 by decide] at a
  omega

-- Any literal target cost for this macro value attains the unpacking bound.
theorem macro_lower (H : Seed F) {N : Nat} (hN : 4 ≤ N)
    (short : Candidate F (expanded N - 1) (F (peak N) 1)) : False := by
  obtain ⟨a, _, b⟩ := peak_size hN
  rw [b, show 2*peak N+4-1 = 2*peak N+3 by omega] at short
  exact Nat.lt_irrefl _ (previous H a short)

-- An all-zero matrix with w columns adds w steps to a binary input.
theorem zero_row {w e x : Nat} (bits : x < 2^e) : x+w < 2^(w+e) := by
  induction w with
  | zero => simpa using bits
  | succ w ih =>
    rw [Nat.succ_add, Nat.pow_succ]
    have := Nat.lt_two_pow_self (n := w+e)
    omega

theorem even_escape (v : Nat) (he : v % 2 = 0) (t : Nat) : v ≠ 2*t+3 := by
  omega

-- A first passage through a shorter prefix costs at least one step.
-- If the discarded column is positive the counter at least doubles.
inductive Passage : Nat → Nat → Nat → Prop
  | done (x : Nat) : Passage 0 x x
  | plain {k x y z} : x ≤ y → Passage k y z → Passage k x z
  | active {k x y z} : 2*x ≤ y → Passage k y z → Passage (k+1) x z

theorem amplify {k x z : Nat} (h : Passage k x z) : 2^k*x ≤ z := by
  induction h with
  | done x => simp
  | plain u _ ih => exact Nat.le_trans (Nat.mul_le_mul_left _ u) ih
  | active u _ ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ u) ih

-- The first two BM4 expansions leave 2*x+1 positive columns after the
-- shorter seed. For height two, all 2*x+2 positive columns can be counted.
theorem derive_seed
    (strict : ∀ r x y, 0 < r → x < y → F r x < F r y)
    (across : ∀ r x, 0 < r → 0 < x →
      ∃ t, Passage (2*x+1) (x+2) t ∧ F (r+1) x = F r t)
    (down : ∀ x, 0 < x → Passage (2*x+2) (x+2) (F 2 x))
    (trace : Passage 15 4 (F 2 1)) : Seed F := by
  refine ⟨strict, ?_, Nat.le_trans (by decide : 2^11 ≤ 2^15*4) (amplify trace), ?_⟩
  · intro r x hr hx
    obtain ⟨t,a,b⟩ := across r x hr hx
    have p := Nat.pow_le_pow_right (n := 2) (by decide) (show 3 ≤ 2*x+1 by omega)
    have m := Nat.le_trans (Nat.mul_le_mul_right (x+2) p) (amplify a)
    rw [show (2:Nat)^3 = 8 by decide] at m
    rw [b]
    exact Nat.le_of_lt (strict r _ _ hr (by omega))
  · intro x hx
    have m := Nat.mul_le_mul_left (2^(2*x+2)) (show 1 ≤ x+2 by omega)
    rw [Nat.mul_one] at m
    exact Nat.le_trans m (amplify (down x hx))

-- A finite trace in a total order cannot skip the target if every step
-- starting strictly above it stays at least as high.
theorem no_skipping {α : Type} (lt : α → α → Prop) (p : α)
    (a : Nat → α) (n : Nat) (start : lt p (a 0) ∨ p = a 0)
    (step : ∀ i, i < n → lt p (a i) → lt p (a (i+1)) ∨ p = a (i+1))
    (stop : ¬ lt p (a n)) : ∃ i, i ≤ n ∧ p = a i := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, start.resolve_left stop⟩
  | succ n ih =>
    by_cases h : lt p (a n)
    · exact ⟨n+1, Nat.le_refl _, (step n (by omega) h).resolve_left stop⟩
    obtain ⟨i, hi, e⟩ := ih (fun i v => step i (by omega)) h
    exact ⟨i, by omega, e⟩

end PaperIX
