import Std

/- Numerical and diagonal steps in Paper VI. No machine semantics assumed
except through the hypotheses of the individual theorems. -/
namespace PaperVI

namespace Budget

abbrev Cost := Nat → Nat

def Bound (K L : Cost) (n b : Nat) := ∀ v, K v ≤ n → L v ≤ b

-- A winner and a program which escapes the target list suffice.
theorem reverse {K L : Cost} {n m overhead b : Nat}
    (winner : K m ≤ n)
    (escape : ∀ v, K v ≤ n → ∃ w, K w ≤ overhead ∧ v < L w)
    (bound : Bound K L overhead b) : m+1 ≤ b := by
  obtain ⟨w, hw, hl⟩ := escape m winner
  exact Nat.le_trans hl (bound w hw)

theorem forward {K L : Cost} (a c n : Nat)
    (compiler : ∀ v, L v ≤ a*K v+c) : Bound K L n (a*n+c) :=
  fun v h => Nat.le_trans (compiler v) (Nat.add_le_add_right (Nat.mul_le_mul_left a h) c)

-- The winning value can be simulated and then exceeded.
theorem rescale {K L : Cost} {m n b : Nat} (winner : K m ≤ n)
    (increase : ∀ v, K v ≤ n → L (v+1) ≤ b) {u : Nat}
    (upper : ∀ w, L w ≤ b → w ≤ u) : m < u := upper _ (increase m winner)

end Budget

namespace Loader

def pair (r a : Nat) := (2*r+1)*2^a
def tower : Nat → Nat
  | 0 => 1
  | h+1 => 2^(tower h)

theorem grow (n : Nat) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem twice (n : Nat) : 2*n ≤ 2^n := by
  cases n with
  | zero => decide
  | succ n => rw [Nat.pow_succ]; have := grow n; omega

theorem mono {m n : Nat} (h : m ≤ n) : tower m ≤ tower n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (grow _))

theorem reserve {k : Nat} (hk : 1 ≤ k) : 2*(tower k + 2) ≤ tower (k+2) := by
  have h : 2 ≤ tower k := mono hk
  have g : tower k + 2 ≤ tower (k+1) := by
    rw [tower]
    have := twice (tower k)
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left 2 g) (twice _)

theorem pair_gt (r a : Nat) : a < pair r a :=
  Nat.lt_of_lt_of_le (grow a) (Nat.le_mul_of_pos_left _ (by omega))

-- H is the least tower height bounding r.
def Height (r h : Nat) := r ≤ tower h ∧ ∀ i, i < h → tower i < r

-- An invariant for the running maximum of the shifted record heights.
def Window (a h : Nat) := (∀ i, i < h → tower i < a) ∧ 2*a ≤ tower (h+3)

theorem start : Window 0 0 := by
  constructor
  · intro i hi; omega
  · exact Nat.zero_le _

theorem update {a h r j : Nat} (win : Window a h) (hr : 0 < r)
    (recHeight : Height r j) : Window (pair r a) (max (h+1) j) := by
  let k := max (h+1) j
  have hk : 1 ≤ k := by unfold k; omega
  have pos : 0 < 2^a := Nat.pow_pos (by decide)
  have low : 2*r+1 ≤ pair r a := Nat.le_mul_of_pos_right _ pos
  constructor
  · intro i hi
    by_cases lt : i < j
    · have := recHeight.2 i lt
      omega
    cases i with
    | zero => rw [tower]; omega
    | succ i =>
      have g := win.1 i (by omega)
      have p := Nat.pow_lt_pow_right (a := 2) (by decide) g
      exact Nat.lt_of_lt_of_le p (Nat.le_mul_of_pos_left _ (by omega))
  · change 2*pair r a ≤ tower (k+3)
    have ha : 2*a ≤ tower (k+2) :=
      Nat.le_trans win.2 (mono (by unfold k; omega))
    have hj : r ≤ tower k := Nat.le_trans recHeight.1 (mono (Nat.le_max_right _ _))
    have hg := reserve hk
    have e : a+(r+1)+1 ≤ tower (k+2) := by omega
    have p : 2*r+1 ≤ 2^(r+1) := by have := twice (r+1); omega
    rw [tower]
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) e)
    rw [Nat.pow_succ, Nat.pow_add, Nat.mul_comm 2, pair, Nat.mul_comm (2*r+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)

def fold (a : Nat) (rs : List Nat) := rs.foldl (fun x r => pair r x) a
def profile (height : Nat → Nat) (h : Nat) (rs : List Nat) :=
  rs.foldl (fun i r => max (i+1) (height r)) h

theorem trace (height : Nat → Nat) (spec : ∀ r, Height r (height r))
    (rs : List Nat) (pos : ∀ r ∈ rs, 0 < r) {a h : Nat} (win : Window a h) :
    Window (fold a rs) (profile height h rs) := by
  induction rs generalizing a h with
  | nil => exact win
  | cons r rs ih =>
    exact ih (fun s hs => pos s (List.mem_cons_of_mem _ hs))
      (update win (pos r (by simp)) (spec r))

theorem sharp (height : Nat → Nat) (spec : ∀ r, Height r (height r))
    (rs : List Nat) (pos : ∀ r ∈ rs, 0 < r) :
    profile height 0 rs ≤ height (fold 0 rs) ∧
    height (fold 0 rs) ≤ profile height 0 rs + 3 := by
  have w := trace height spec rs pos start
  have s := spec (fold 0 rs)
  constructor
  · exact Nat.le_of_not_lt fun h => Nat.not_lt_of_le s.1 (w.1 _ h)
  · apply Nat.le_of_not_lt
    intro h
    have := s.2 _ h
    have := w.2
    omega

theorem existsHeight (r : Nat) : ∃ h, Height r h := by
  have aux : ∀ n, r ≤ tower n → ∃ h, Height r h := by
    intro n
    induction n with
    | zero =>
      intro hr
      exact ⟨0, hr, by intro i hi; omega⟩
    | succ n ih =>
      intro hr
      by_cases h : r ≤ tower n
      · exact ih h
      · refine ⟨n+1, hr, ?_⟩
        intro i hi
        exact Nat.lt_of_le_of_lt (mono (show i ≤ n by omega)) (by omega)
  have b : ∀ n, n ≤ tower n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (grow _)
  exact aux r (b r)

noncomputable def ell (r : Nat) := Classical.choose (existsHeight r)
theorem ell_spec (r : Nat) : Height r (ell r) :=
  Classical.choose_spec (existsHeight r)

theorem log_bound (rs : List Nat) (pos : ∀ r ∈ rs, 0 < r) :
    profile ell 0 rs ≤ ell (fold 0 rs) ∧
    ell (fold 0 rs) ≤ profile ell 0 rs + 3 := sharp ell ell_spec rs pos

-- Certification step for the much tighter finite bootstrap calculation.
theorem exact_step {a r h : Nat} (big : 4 ≤ h)
    (lo : tower h < a) (hi : 2*a ≤ tower (h+1)) (cap : r ≤ tower (h+1)) :
    tower (h+1) < pair r a ∧ 2*pair r a ≤ tower (h+2) := by
  have k : 16 ≤ tower h := mono (show 3 ≤ h by omega)
  have g : 2*(tower h + 3) ≤ tower (h+1) := by
    have p := twice (tower h - 1)
    have pe : tower (h+1) = 2^(tower h - 1) * 2 := by
      rw [tower, ← Nat.pow_succ, show (tower h - 1).succ = tower h by omega]
    omega
  constructor
  · exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (a := 2) (by decide) lo)
      (Nat.le_mul_of_pos_left _ (by omega))
  · have b : 2*r+1 ≤ 2^(tower h + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ]
      have := grow (tower h)
      rw [tower] at cap
      omega
    have e : a+(tower h+2)+1 ≤ tower (h+1) := by omega
    rw [tower]
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) e)
    rw [Nat.pow_succ, Nat.pow_add, Nat.mul_comm 2, pair, Nat.mul_comm (2*r+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)

-- The small-stream recurrence is proved for x < 100 in the paper.
-- Index the table in increasing order, with T(0) = 1.
def residual (x : Nat) :=
  if x / 4 % 2 = 1 then 0
  else if x / 8 % 2 = 0 then x / 16
  else if x / 16 % 2 = 0 then x / 32
  else x / 64

def nextCount (t : List Nat) (x : Nat) : Nat :=
  let get := fun i => t[i]?.getD 0
  let w := residual x
  1 + get (x-1) +
    (if x / 2 % 2 = 0 then 0 else
      get (x/2) + (if w = 0 then 0 else get (w-1)) +
        (if w / 2 % 2 = 0 then 0 else get (w/2)))

def counts : Nat → List Nat
  | 0 => [1]
  | n+1 => let t := counts n; t ++ [nextCount t (n+1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem bootstrap : (counts 99)[99]? = some 30418 := by decide +kernel

-- Apply the exact-step lemma to a whole suffix. This avoids expanding
-- either the accumulator or the 30422nd tower.
def Caps : Nat → List Nat → Prop
  | _, [] => True
  | h, r :: rs => r ≤ tower (h+1) ∧ Caps (h+1) rs

theorem suffix {a h : Nat} (big : 4 ≤ h) (lo : tower h < a)
    (hi : 2*a ≤ tower (h+1)) (rs : List Nat) (caps : Caps h rs) :
    ell (fold a rs) = h + rs.length + 1 := by
  induction rs generalizing a h with
  | nil =>
    change ell a = h + 0 + 1
    have s := ell_spec a
    have m : h < ell a := by
      apply Nat.lt_of_not_ge
      intro le
      exact Nat.not_lt_of_le (Nat.le_trans s.1 (mono le)) lo
    have b : ell a ≤ h+1 := by
      apply Nat.le_of_not_lt
      intro lt
      have := s.2 _ lt
      omega
    omega
  | cons r rs ih =>
    obtain ⟨l, u⟩ := exact_step big lo hi caps.1
    change ell (fold (pair r a) rs) = _
    rw [ih (by omega) l u caps.2, List.length_cons]
    omega

theorem initial_call (rs : List Nat) (len : rs.length + 1 = ((counts 99)[99]?).getD 0)
    (caps : Caps 4 rs) : ell (fold (pair (15*2^58) 0) rs) = 30422 := by
  rw [bootstrap] at len
  change rs.length + 1 = 30418 at len
  have lo : tower 4 < pair (15*2^58) 0 := by decide
  have hi : 2 * pair (15*2^58) 0 ≤ tower 5 := by
    have p : 2 * pair (15*2^58) 0 ≤ 2^64 := by decide
    exact Nat.le_trans p (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64 ≤ tower 4 by decide))
  rw [suffix (Nat.le_refl 4) lo hi rs caps]
  omega

end Loader
end PaperVI
