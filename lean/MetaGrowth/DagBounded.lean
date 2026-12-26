import MetaGrowth.DagBatch

/-!
# Uniform finite sharing bounds for structural cost

The cap may depend on the unlabelled number of records d = s + m.
The minimized cost also pays for binary variable labels. All descriptions
may compete, with arbitrary bounded matrices and arbitrary PA proofs.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Fm Build

def Eligible (δ : Fm) (p : Book) :=
  δ.isB ∧ (∀ v, δ.occ v → v = 0) ∧ 0 < p.L ∧ p.line (p.L-1) = exs δ

def Reaches (δ : Fm) (n : ℕ) :=
  ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z

def priced (cap : ℕ → ℕ) (n : ℕ) : Set ℕ := {k |
  ∃ (δ : Fm) (p : Book) (s : List Node), Eligible δ p ∧
    Shared s p (cap (cost s p)) ∧ structural s p = k ∧ Reaches δ n}

def boundedCosts (b : ℕ) := priced (fun _ => b)

theorem Shared.mono {s p b c} (h : Shared s p b) (e : b ≤ c) : Shared s p c := by
  obtain ⟨h,u,⟨v,f⟩,w⟩ := h
  exact ⟨h,u,⟨v,fun i hi => (f i hi).trans e⟩,w⟩

theorem Shared.lower {s p b δ n} (h : Shared s p b) (hb : 1 ≤ b) (hn : 32 ≤ n)
    (e : Eligible δ p) (r : Reaches δ n) :
    n < 2*cost s p+4 ∧ n*n < 256*(b*cost s p) := by
  obtain ⟨hs,u,hu,_⟩ := h
  obtain ⟨hd,_,hp,hl⟩ := e
  exact ⟨linear_lower hs δ hd hp hl n r,
    bounded_use_lower hs δ hd hp hl n b hn hb hu r⟩

theorem batch_price {s : List Node} {p : Book} {A n : ℕ}
    (h : structural s p ≤ A*n) (b : ℕ) :
    b * structural (copies s (p.L/b+1)) p ≤ (A*A+A)*(b*n+n*n) := by
  have hp : p.L ≤ A*n := (Nat.le_add_left _ _).trans h
  have hs : volume s ≤ A*n := (Nat.le_add_right _ _).trans h
  rw [structural,copies_volume]
  calc
    _ = (b*(p.L/b))*volume s + b*structural s p := by unfold structural; ring
    _ ≤ A*n*(A*n) + b*(A*n) := Nat.add_le_add
      (Nat.mul_le_mul ((Nat.mul_div_le _ _).trans hp) hs) (Nat.mul_le_mul_left _ h)
    _ ≤ (A*A+A)*(b*n+n*n) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add A]
      calc
        _ = A*A*(n*n)+A*(b*n) := by ring
        _ ≤ _ := by omega

/-- A single constant works for all positive caps, including b > n. -/
theorem bounded_family :
    ∃ C : ℕ, ∀ b n : ℕ, 1 ≤ b → 1 ≤ n →
      ∃ (s : List Node) (p : Book), Eligible (History.delta n) p ∧
        Reaches (History.delta n) n ∧ Shared s p b ∧
        b * structural s p ≤ C*(b*n+n*n) := by
  obtain ⟨A,hA⟩ := linear_family
  refine ⟨A*A+A,fun b n hb hn => ?_⟩
  obtain ⟨s,p,h,hp,hl,e⟩ := hA n hn
  obtain ⟨hd,hv,_,hw,_⟩ := Upper.explicit_family.2 n
  exact ⟨_,p,⟨hd,hv,hp,hl⟩,fun z hz => (hw z hz).le,
    batch_shared h b hb,batch_price e b⟩

theorem bounded_budget :
    ∃ A : ℕ, ∀ b n : ℕ, 1 ≤ b → 32 ≤ n →
      ∃ k, IsLeast (boundedCosts b n) k ∧
        n + n*n/b ≤ 260*k ∧ k ≤ A*(n + n*n/b) := by
  classical
  obtain ⟨C,hC⟩ := bounded_family
  refine ⟨2*C,fun b n hb hn => ?_⟩
  obtain ⟨s,p,e,r,h,v⟩ := hC b n hb (by omega)
  have m : structural s p ∈ boundedCosts b n := ⟨_,p,s,e,h,rfl,r⟩
  have ex : ∃ k, k ∈ boundedCosts b n := ⟨_,m⟩
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩,?_,
    (Nat.find_min' ex m).trans ?_⟩
  · obtain ⟨δ,q,t,he,hs,eq,hr⟩ := Nat.find_spec ex
    obtain ⟨a,f⟩ := Shared.lower (b := b) hs hb hn he hr
    have l := cost_le t q
    have d : n*n/b < 256 * cost t q := by
      apply (Nat.div_lt_iff_lt_mul hb).mpr
      exact f.trans_eq (by ring)
    omega
  · apply Nat.le_of_mul_le_mul_left _ hb
    refine v.trans ?_
    have z : n*n ≤ b*(n*n/b+1) := (Nat.lt_mul_div_succ _ hb).le
    calc
      _ ≤ C*(b*n+b*(n*n/b+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left z _)
      _ = b*(C*(n+n*n/b+1)) := by ring
      _ ≤ b*(2*C*(n+n*n/b)) := by
        apply Nat.mul_le_mul_left
        rw [show 2*C*(n+n*n/b) = C*(2*(n+n*n/b)) by ring]
        exact Nat.mul_le_mul_left _ (by have := Nat.zero_le (n*n/b); omega)

end MetaGrowth.Hardy.PA.Dag
