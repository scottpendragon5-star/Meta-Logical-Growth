import MetaGrowth.OmegaCalc

/- Recheck the schedule directly on Paper III expressions. -/
namespace AmpAudit
open MetaGrowth.Hardy MetaGrowth.Hardy.CE

def Fits : Nat → CE → Prop
  | 0, mk l => l = []
  | d+1, mk l => ∀ a ∈ l, Fits d a

-- Empty lists require d+1 dummy vertices below the current root.
def padded : Nat → CE → Nat
  | 0, _ => 1
  | d+1, mk l => 1 + max (d+1) (l.map (padded d)).sum

theorem lower (d : Nat) (a : CE) : d+1 ≤ padded d a := by
  cases a
  cases d <;> rw [padded]
  omega

theorem pop (d : Nat) (a : CE) (l : List CE) :
    padded d (mk l) ≤ padded d (mk (a :: l)) := by
  cases d <;> simp only [padded, List.map_cons, List.sum_cons] <;> omega

theorem dropFits {d : Nat} {a : CE} {l : List CE} (h : Fits d (mk (a :: l))) :
    Fits d (mk l) := by
  cases d with
  | zero => simp [Fits] at h
  | succ d => exact fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem node {x a b : Nat} (d r : Nat) (h : a ≤ (x+1)*b) :
    1 + max d (a+r) ≤ (x+1)*(1 + max d (b+r)) := by
  have hm := Nat.mul_le_mul_left (x+1) (le_max_right d (b+r))
  have hz : r ≤ (x+1)*r := Nat.le_mul_of_pos_left _ (Nat.succ_pos x)
  have hd : max d (b+r) ≤ (x+1)*max d (b+r) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos x)
  rw [Nat.mul_add] at hm
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem step (x d : Nat) (a : CE) (h : Fits d a) :
    Fits d (P x a) ∧ padded d (P x a) ≤ (x+1) * padded d a := by
  induction d generalizing a with
  | zero =>
    obtain ⟨l⟩ := a
    simp [Fits] at h
    subst l
    simp [P, Fits, padded]
  | succ d ih =>
    obtain ⟨l⟩ := a
    cases l with
    | nil => simp [P, Fits, padded, Nat.succ_mul]
    | cons e l =>
      have he : Fits d e := h e (by simp)
      have hl : Fits (d+1) (mk l) := dropFits h
      obtain ⟨u⟩ := e
      cases u with
      | nil =>
        rw [P]
        exact ⟨hl, (pop (d+1) (mk []) l).trans (by rw [Nat.succ_mul]; omega)⟩
      | cons b es =>
        obtain ⟨v⟩ := b
        cases v with
        | nil =>
          rw [P]
          constructor
          · intro c hc
            rcases List.mem_append.mp hc with hr | hr
            · have eq := (List.mem_replicate.mp hr).2
              subst c
              exact dropFits he
            · exact hl c hr
          · have le := Nat.mul_le_mul_left (x+1) (pop d (mk []) es)
            simp only [padded, List.map_append, List.map_replicate,
              List.sum_append, List.sum_replicate, List.map_cons, List.sum_cons]
            exact node _ _ le
        | cons c cs =>
          obtain ⟨hf, hs⟩ := ih _ he
          rw [P]
          constructor
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hm
            · exact hf
            · exact hl _ hm
          · simp only [padded, List.map_cons, List.sum_cons]
            exact node _ _ hs

theorem start (n : Nat) :
    Fits (n+1) (tower n) ∧ padded (n+1) (tower n) = n+2 := by
  induction n with
  | zero => simp [tower, one, zero, Fits, padded]
  | succ n ih =>
    simp only [tower, opow, Fits, List.mem_singleton, forall_eq, padded,
      List.map_singleton, List.sum_singleton, ih.2, max_self]
    exact ⟨ih.1, by omega⟩


def blocks (B : Nat) := (B/12+1)*(B/4+1)
def Room (B s x : Nat) := 16*s ≤ B ∧ 48*(x+1) ≤ B

theorem advance {B s x t y : Nat} (h : Room B s x)
    (ht : t ≤ (x+1)*s) (hy : y ≤ x+1) : Room (B + blocks B) t y := by
  obtain ⟨hs, hx⟩ := h
  have rect : B*B ≤ 48 * blocks B := by
    have p : B ≤ 12 * (B/12+1) := by omega
    have q : B ≤ 4 * (B/4+1) := by omega
    refine (Nat.mul_le_mul p q).trans ?_
    unfold blocks
    rw [show 48 = 12*4 from rfl]
    exact Nat.le_of_eq (by ac_rfl)
  have big := (Nat.mul_le_mul_right B hx).trans rect
  rw [Nat.mul_assoc] at big
  have g : (x+1)*B ≤ blocks B := by omega
  have m := Nat.mul_le_mul_left (x+1) hs
  rw [Nat.mul_left_comm (x+1) 16] at m
  have b : B ≤ (x+1)*B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold Room
  omega

def nextX (x : Nat) : CE → Nat
  | mk [] => x+1
  | mk (_::_) => x

-- Every nonzero step certifies *all* positions of its rectangle.
inductive Trace (d : Nat) : CE → Nat → Nat → Nat → Nat → Prop where
  | stop (x B) : Trace d (mk []) x B B x
  | more {e : CE} {l : List CE} {x B D z : Nat}
      (dec : val (P x (mk (e :: l))) < val (mk (e :: l)))
      (height : Fits d (mk (e :: l)))
      (ok : ∀ b c : Nat, b ≤ B/12 → c ≤ B/4 →
        5*padded d (mk (e :: l)) + 4 + 3*b + c ≤ B)
      (tail : Trace d (P x (mk (e :: l))) (nextX x e) (B + blocks B) D z) :
      Trace d (mk (e :: l)) x B D z

theorem schedule (d : Nat) (a : CE) (x B : Nat)
    (f : Fits d a) (h : Room B (padded d a) x) :
    ∃ D, Trace d a x B D (H a x) ∧ B + H a x ≤ D + x := by
  match a with
  | mk [] =>
    rw [H_zero]
    exact ⟨B, .stop _ _, Nat.le_refl _⟩
  | mk (e :: l) =>
    have dec := val_P_lt x e l
    have inc : nextX x e ≤ x+1 := by
      obtain ⟨u⟩ := e
      cases u <;> simp [nextX]
    have eq : H (mk (e :: l)) x = H (P x (mk (e :: l))) (nextX x e) := by
      obtain ⟨u⟩ := e
      cases u with
      | nil => rw [H_succ, P, nextX]
      | cons b bs => exact H_lim b bs l x
    obtain ⟨hf, hs⟩ := step x d _ f
    obtain ⟨D, tr, length⟩ := schedule d _ _ _ hf (advance h hs inc)
    rw [eq]
    refine ⟨D, .more dec f ?_ tr, ?_⟩
    · unfold Room at h
      intro b c hb hc
      omega
    · have pos : 0 < blocks B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      omega
termination_by val a
decreasing_by exact dec

theorem amplificationBudget (n L B : Nat) (hn : 3 ≤ n) (hl : 64*n ≤ L) (hb : L ≤ B) :
    ∃ D, Trace (n+3) (tower (n+2)) n B D (Fe0 n) ∧
      Fe0 n ≤ L + (D-B) := by
  rw [Fe0, F_eq_H]
  obtain ⟨f, sz⟩ := start (n+2)
  have h : Room B (padded (n+3) (tower (n+2))) n := by
    rw [sz]
    unfold Room
    omega
  obtain ⟨D, tr, le⟩ := schedule _ _ _ _ f h
  exact ⟨D, tr, show H (tower (n+2)) n ≤ L + (D-B) by omega⟩

end AmpAudit
