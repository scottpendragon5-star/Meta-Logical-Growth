import Std

/-!
Structural checks for the Paper V addendum. The hypotheses separate the
semantic, ordinal and graph-theoretic arguments from the finite calculations.
-/
namespace PaperV.Extensions

/-- If predecessor rows determine the same row on both sides, the two
entire recursions agree, including at limit stages. -/
theorem tower_agreement {ι α : Type} {r : ι → ι → Prop} (wf : WellFounded r)
    (A B : ι → α) (step : ∀ i, (∀ j, r j i → A j = B j) → A i = B i) :
    A = B := by
  funext i
  exact wf.induction i step

namespace Blocks

/-- Two decreasing counters with their limits fixed at block entry. -/
def count (B : Nat) := (B / 12 + 1) * (B / 4 + 1)

def room (B s x : Nat) : Prop := 64 * (s + x + 1) ≤ B

theorem initial {n B : Nat} (large : 3 ≤ n) (h : 256*n ≤ B) :
    room B (n+4) n := by
  unfold room
  omega

theorem fits {B s x b c : Nat} (inv : room B s x)
    (hb : b ≤ B / 12) (hc : c ≤ B / 4) :
    5*s + 4 + 3*b + c ≤ B := by
  unfold room at inv
  omega

theorem rectangle (B : Nat) : B * B ≤ 48 * count B := by
  have hb : B ≤ 12 * (B/12 + 1) := by omega
  have hc : B ≤ 4 * (B/4 + 1) := by omega
  apply Nat.le_trans (Nat.mul_le_mul hb hc)
  unfold count
  rw [show 48 = 12*4 from rfl]
  exact Nat.le_of_eq (by ac_rfl)

theorem growth {B s x : Nat} (inv : room B s x) :
    (x+2)*B ≤ B + count B := by
  unfold room at inv
  have h := Nat.mul_le_mul_right B (show 48*(x+1) ≤ B by omega)
  rw [Nat.mul_assoc] at h
  have := rectangle B
  rw [Nat.succ_mul]
  omega

theorem advance {B s x s' x' : Nat} (inv : room B s x)
    (step : s' ≤ (x+1)*s) (dx : x' ≤ x+1) :
    room (B + count B) s' x' := by
  have g := growth inv
  have h := Nat.mul_le_mul_left (x+2) inv
  rw [Nat.mul_left_comm (x+2) 64] at h
  apply Nat.le_trans _ (Nat.le_trans h g)
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.succ_mul (x+1) s]
  omega

/-- A numerical trace. Each transition accounts for one nonzero ordinal. -/
inductive Schedule : Nat → Nat → Nat → Nat → Nat → Prop where
  | stop (B s x) : Schedule B s x B x
  | more {B s x t y D z} (size : t ≤ (x+1)*s) (inc : y ≤ x+1)
      (tail : Schedule (B + count B) t y D z) : Schedule B s x D z

theorem whole_schedule {B s x D z : Nat} (h : Schedule B s x D z)
    (inv : room B s x) : B + z ≤ D + x ∧
      ∀ b c, b ≤ B/12 → c ≤ B/4 → 5*s + 4 + 3*b + c ≤ B := by
  refine ⟨?_, fun _ _ hb hc => fits inv hb hc⟩
  induction h with
  | stop => exact Nat.le_refl _
  | @more B s x t y D z size inc _ ih =>
    have ht := ih (advance inv size inc)
    have pos : 0 < count B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega

/-- The final length counts positions, not the additive allowance on
graph size. Only the increase D-B is added to the prefix length. -/
theorem amortize {n B D z prefixLen : Nat} (hn : 3 ≤ n) (hp : 256*n ≤ prefixLen)
    (hb : prefixLen ≤ B) (trace : Schedule B (n+4) n D z) :
    z ≤ prefixLen + (D - B) := by
  have h := (whole_schedule trace (initial hn (Nat.le_trans hp hb))).1
  omega

/-- A strictly increasing image of all d+1 successive cycle depths
in a tree of maximum depth d must fix each depth. -/
theorem depths (f : Nat → Nat) (d : Nat)
    (inc : ∀ i, i < d → f i < f (i+1)) (last : f d ≤ d) :
    ∀ i, i ≤ d → f i = i := by
  have low : ∀ j, j ≤ d → j ≤ f j := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro h
      have := inc j h
      have := ih (by omega)
      omega
  intro i hi
  have dist : ∀ j, i ≤ j → j ≤ d → f i + j ≤ f j + i := by
    intro j le
    induction le with
    | refl => exact fun _ => Nat.le_refl _
    | @step j _ ih =>
      intro hj
      have hjump : f j < f j.succ := inc j hj
      have := ih (by omega)
      omega
  have := low i hi
  have := dist d hi (Nat.le_refl _)
  omega

theorem threshold {F bud : Nat → Nat} {r m : Nat} (hr : 0 < r)
    (lo : F (r-1) < m) (hi : m ≤ F r)
    (mono : ∀ a b, a ≤ b → bud a ≤ bud b) :
    bud (F (r-1)) ≤ bud m ∧ bud m ≤ bud (F r) ∧ r-1 < r :=
  ⟨mono _ _ (Nat.le_of_lt lo), mono _ _ hi, by omega⟩

end Blocks

namespace Outcomes

abbrev Rel (T V : Type) := T → V → Prop

def sub {T V : Type} (A B : Rel T V) : Prop := ∀ t v, A t v → B t v

/-- Intersection of all relations closed under the outcome rules. -/
def grounded {T V : Type} (F : Rel T V → Rel T V) : Rel T V :=
  fun t v => ∀ A, sub (F A) A → A t v

theorem fixed {T V : Type} (F : Rel T V → Rel T V)
    (mono : ∀ A B, sub A B → sub (F A) (F B)) :
    ∀ t v, grounded F t v ↔ F (grounded F) t v := by
  have closed : sub (F (grounded F)) (grounded F) := by
    intro t v h A ha
    exact ha t v (mono _ A (fun _ _ p => p A ha) t v h)
  exact fun t v => ⟨fun h => h _ (mono _ _ closed), closed t v⟩

/-- Two outcome rules for the same term agree if all their query
answers agree. A well-founded supporting relation then gives uniqueness. -/
theorem unique {T V : Type} (A : Rel T V) (r : T → T → Prop) (wf : WellFounded r)
    (det : ∀ t, (∀ q, r q t → ∀ u v, A q u → A q v → u = v) →
      ∀ u v, A t u → A t v → u = v) :
    ∀ t u v, A t u → A t v → u = v := fun t => wf.induction t det

/-- The interpreter uses a winner of value X n - 1 and selects an
output missing from all binary programs of at most that length. -/
theorem missing (C X tau : Nat → Nat) (n a b v : Nat)
    (avoid : ∀ p, C v ≤ p → X n - 1 < p)
    (cost : C v ≤ tau (a*n+b)) : X n ≤ tau (a*n+b) := by
  have := avoid _ cost
  omega

end Outcomes

#print axioms tower_agreement
#print axioms Blocks.fits
#print axioms Blocks.advance
#print axioms Blocks.amortize
#print axioms Blocks.depths
#print axioms Blocks.threshold
#print axioms Outcomes.fixed
#print axioms Outcomes.unique
#print axioms Outcomes.missing

end PaperV.Extensions
