import MetaGrowth.BitCost
import MetaGrowth.BitStream

/-!
# Paper III, DAG addendum, Corollary 3

Minimum bit budgets over all eligible PA descriptions with arbitrary
physical orders, for either signed relative or fixed absolute fields.
The cap concerns syntax reachable from distinct proof lines.
-/
namespace MetaGrowth.Hardy.PA.Dag.Bits
open Build
noncomputable section

def scale (m : Mode) (b n : ℕ) := (n+n*n/b)*rate m (n+1)

variable {n d b C W : ℕ}

theorem records {p : Book} {t : Table} {S : ℕ → Finset Node}
    (h : Layers p n C W S) (u : Layout t p b n W) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    t.d ≤ (7*C+1)*(8*W)*2*(n+n*n/b) := by
  have := Nat.zero_le (n*n/b)
  have a : p.L ≤ 7*C*n := h.count.trans (by
    rw [show 7*C*n = (7*n)*C by ring]
    exact Nat.mul_le_mul_right _ (by omega))
  have c : span W n ≤ 8*W*n := by
    rw [span,show 8*W*n = 4*n*(2*W) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have e : b*(p.L/b+1) ≤ 7*C*n+b := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right ((Nat.mul_div_le _ _).trans a) _
  have g : n*n ≤ b*(n*n/b+1) := (Nat.lt_mul_div_succ _ hb).le
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [u.size,← Nat.mul_assoc]
  calc
    _ ≤ (7*C*n+b)*(8*W*n) := Nat.mul_le_mul e c
    _ = 8*W*(7*C*(n*n)+b*n) := by ring
    _ ≤ 8*W*(7*C*(b*(n*n/b+1))+b*n) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ g) _)
    _ = b*(8*W*(7*C*(n*n/b+1)+n)) := by ring
    _ ≤ b*(8*W*((7*C+1)*(2*(n+n*n/b)))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by ring

theorem rate_upper (m : Mode) {K : ℕ} (hd : 1 ≤ d)
    (e : d ≤ K*(n+n*n/b)) : rate m d ≤ (K+2)*rate m (n+1) := by
  cases m with
  | relative => simp [rate]
  | fixed =>
    let r := width (n+1)
    have a : n+1 < 2^r := Nat.lt_log2_self
    have c : n+n*n/b ≤ (n+1)*(n+1) := by
      have := Nat.div_le_self (n*n) b
      rw [Nat.mul_add,Nat.add_mul]; omega
    have u : d < 2^(K+r+r) := by
      rw [pow_add,pow_add]
      refine e.trans_lt ?_
      rw [Nat.mul_assoc]
      have hp : 0 < n+n*n/b := by
        have := Nat.zero_le (n*n/b)
        by_contra! bad
        rw [show n+n*n/b = 0 by omega,Nat.mul_zero] at e
        omega
      exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := K)) hp).trans_le
        (Nat.mul_le_mul_left _ (c.trans (Nat.mul_le_mul a.le a.le)))
    have f := (Nat.log2_lt (by omega : d ≠ 0)).mpr u
    have v := Nat.le_mul_of_pos_right K (show 0 < r from Nat.succ_pos _)
    change d.log2+1 ≤ (K+2)*r
    rw [Nat.add_mul]; omega

theorem bit_family :
    ∃ A : ℕ, ∀ b n : ℕ, 1 ≤ b → 1 ≤ n →
      ∃ (p : Book) (t : Table), Eligible (History.delta n) p ∧ Reaches (History.delta n) n ∧
        Reads t p b ∧ ∀ m, bits t m p ≤ A*scale m b n := by
  obtain ⟨C,W,h⟩ := layers
  let K := (7*C+1)*(8*W)*2
  refine ⟨(34*W+33)*K*(K+2),fun b n hb hn => ?_⟩
  obtain ⟨p,S,e,r,g⟩ := h n
  obtain ⟨t,u⟩ := layout g hb
  have hd : 1 ≤ t.d := e.2.2.1.trans_le u.toReads.capacity.2
  have v : t.d ≤ K*(n+n*n/b) := records g u hb hn
  refine ⟨p,t,e,r,u.toReads,fun m => (u.cost m e.2.2.1).trans ?_⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ v) (rate_upper m hd v)).trans_eq
    (by unfold scale; ring)

/-- Uniform constants, even when the cap varies with the target. -/
theorem bit_budget :
    ∃ A : ℕ, ∀ (m : Mode) (b n : ℕ), 1 ≤ b → 32 ≤ n →
      ∃ k, IsLeast (budgets m b n) k ∧ scale m b n ≤ 2860*k ∧ k ≤ A*scale m b n := by
  classical
  obtain ⟨A,h⟩ := bit_family
  refine ⟨A,fun m b n hb hn => ?_⟩
  obtain ⟨p,t,e,r,g,u⟩ := h b n hb (by omega)
  have v : bits t m p ∈ budgets m b n := ⟨_,p,t,e,r,g,rfl⟩
  have ex : ∃ k, k ∈ budgets m b n := ⟨_,v⟩
  exact ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ a => Nat.find_min' ex a⟩,
    lower m hb hn (Nat.find_spec ex),(Nat.find_min' ex v).trans (u m)⟩

/-- The budget can equivalently minimize lengths of actual bit strings.
Only constructor tags, variable names and physical addresses are sent. -/
def streams (m : Mode) (b n : ℕ) : Set Codec.Word := {z |
  ∃ (δ : Fm) (p : Book) (t : Table) (f : ℕ → Codec.Record),
    Eligible δ p ∧ Reaches δ n ∧ Reads t p b ∧ Codec.Physical t p f ∧
      Codec.encode m t.d (t.line 0) f = z}

theorem lengths (m : Mode) (b n : ℕ) :
    List.length '' streams m b n = budgets m b n := by
  ext k
  constructor
  · rintro ⟨_,⟨δ,p,t,f,e,r,h,a,rfl⟩,rfl⟩
    exact ⟨δ,p,t,e,r,h,(Codec.exact_length m h a).symm⟩
  · rintro ⟨δ,p,t,e,r,h,rfl⟩
    obtain ⟨f,a⟩ := Codec.physical h
    exact ⟨_,⟨δ,p,t,f,e,r,h,a,rfl⟩,Codec.exact_length m h a⟩

theorem stream_budget :
    ∃ A : ℕ, ∀ (m : Mode) (b n : ℕ), 1 ≤ b → 32 ≤ n →
      ∃ k, IsLeast (List.length '' streams m b n) k ∧
        scale m b n ≤ 2860*k ∧ k ≤ A*scale m b n := by
  simp only [lengths]
  exact bit_budget

/-- Unrestricted sharing is the union over positive finite caps:
each individual proof has only finitely many lines. -/
def unrestricted (m : Mode) (n : ℕ) : Set ℕ :=
  {k | ∃ b, 1 ≤ b ∧ k ∈ budgets m b n}

theorem unrestricted_budget :
    ∃ A : ℕ, ∀ (m : Mode) (n : ℕ), 32 ≤ n →
      ∃ k, IsLeast (unrestricted m n) k ∧ n*rate m (n+1) ≤ 2860*k ∧
        k ≤ A*(n*rate m (n+1)) := by
  classical
  obtain ⟨A,h⟩ := bit_budget
  refine ⟨2*A,fun m n hn => ?_⟩
  have hp : 1 ≤ n := by omega
  obtain ⟨k,g,_,v⟩ := h m n n hp hn
  have w : k ∈ unrestricted m n := ⟨n,hp,g.1⟩
  have ex : ∃ k, k ∈ unrestricted m n := ⟨k,w⟩
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ a => Nat.find_min' ex a⟩,?_,
    (Nat.find_min' ex w).trans (v.trans_eq ?_)⟩
  · obtain ⟨b,hb,u⟩ := Nat.find_spec ex
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (lower m hb hn u)
  · rw [scale,Nat.mul_div_cancel _ hp]; ring

end
end MetaGrowth.Hardy.PA.Dag.Bits
