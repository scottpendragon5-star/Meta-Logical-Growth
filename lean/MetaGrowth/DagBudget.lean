import MetaGrowth.QuadraticBudget
import MetaGrowth.DagCompile
import MetaGrowth.DagPointers

/-!
# Paper III, Question 9.3: linear structural budget

The PA axioms, line rules, final sentence and witness test are the same
as in the tree theorem. Only representation and accounting change.
A graph stores syntax constructors with raw addresses and line roots.
The output matrix is read from the last line. No bit cost for an address
is included in this measure.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Fm Build Upper.Routes

/-- All lines of the actual Hilbert proof, including arithmetic and
logical intermediate steps, are covered by a single valid table. -/
theorem linear_family :
    ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ (s : List Node) (p : Book), Covers s p ∧
      0 < p.L ∧ p.line (p.L-1) = exs (History.delta n) ∧ structural s p ≤ A*n :=
  build_table (l := lang records) Upper.verified_scripts

/-- The same ordered proof has linear graph cost and at least quadratic
unfolded tree length. All witnesses exceed the required threshold. -/
theorem linear_upper :
    ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ (g : Graph) (p : Book),
      g.Reads p ∧ 0 < p.L ∧ p.line (p.L-1) = exs (History.delta n) ∧ g.cost ≤ A*n ∧
      (History.delta n).isB ∧ (∀ v, (History.delta n).occ v → v = 0) ∧
      (∃ z, sat (History.delta n) (scons z (fun _ => 0))) ∧
      (∀ z, sat (History.delta n) (scons z (fun _ => 0)) → Fe0 n < z) ∧
      (32 ≤ n → n*n < 128*p.len) := by
  obtain ⟨A,hA⟩ := linear_family
  refine ⟨A,fun n hn => ?_⟩
  obtain ⟨s,p,h,hp,hl,e⟩ := hA n hn
  obtain ⟨g,hg,hc⟩ := (graph_iff p _).mpr ⟨s,h,rfl⟩
  obtain ⟨hb,hv,he,hw,ht⟩ := Upper.explicit_family.2 n
  exact ⟨g,p,hg,hp,hl,hc.trans_le e,hb,hv,he,hw,fun h32 => ht h32 p hp hl⟩

/-- Competing descriptions may use any bounded matrix and PA proof. -/
def costs (n : ℕ) : Set ℕ := {k | ∃ (δ : Fm) (p : Book) (g : Graph),
    g.Reads p ∧ δ.isB ∧ (∀ v, δ.occ v → v = 0) ∧ 0 < p.L ∧
    p.line (p.L-1) = exs δ ∧ g.cost = k ∧
    ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z}

theorem graph_lower {n k : ℕ} (h : k ∈ costs n) : n < 2*k + 4 := by
  obtain ⟨δ,p,g,hg,hb,_,hp,hl,rfl,hw⟩ := h
  obtain ⟨s,hs,he⟩ := (graph_iff p _).mp ⟨g,hg,rfl⟩
  have := linear_lower hs δ hb hp hl n hw
  have := cost_le s p
  omega

theorem linear_budget :
    ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k, IsLeast (costs n) k ∧
      n < 2*k + 4 ∧ k ≤ A*n := by
  classical
  obtain ⟨A,hA⟩ := linear_upper
  refine ⟨A,fun n hn => ?_⟩
  obtain ⟨g,p,hg,hp,hl,hc,hb,hv,_,hw,_⟩ := hA n hn
  have hm : g.cost ∈ costs n :=
    ⟨_,p,g,hg,hb,hv,hp,hl,rfl,fun z hz => (hw z hz).le⟩
  have he : ∃ k, k ∈ costs n := ⟨_,hm⟩
  exact ⟨Nat.find he,⟨Nat.find_spec he,fun _ h => Nat.find_min' he h⟩,
    graph_lower (Nat.find_spec he),(Nat.find_min' he hm).trans hc⟩

/-- No affine rescaling of the minimum graph budget suffices in the tree
model, even when the tree description can choose a different sentence. -/
theorem tree_separation (c d : ℕ) :
    ∃ N, ∀ n : ℕ, N ≤ n → ∃ k m, IsLeast (costs n) k ∧
      IsLeast (Upper.costs n) m ∧ c*k + d < m := by
  obtain ⟨A,hA⟩ := linear_budget
  obtain ⟨_,ht⟩ := Upper.quadratic_budget
  refine ⟨128*(c*A+d)+32,fun n hn => ?_⟩
  obtain ⟨k,hk,_,ek⟩ := hA n (by omega)
  obtain ⟨m,hm,em,_⟩ := ht n (by omega)
  refine ⟨k,m,hk,hm,?_⟩
  have h : 128*(c*k + d) ≤ n*n := by
    calc
      _ ≤ 128*(c*(A*n) + d*n) := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ ek) (Nat.le_mul_of_pos_right _ (by omega)))
      _ = 128*(c*A+d)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
  omega

end MetaGrowth.Hardy.PA.Dag
