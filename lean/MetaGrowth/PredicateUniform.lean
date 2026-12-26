import MetaGrowth.PredicateTrim
import MetaGrowth.FragmentLibrary

/-! Uniform lower bounds with arithmetic bodies chosen separately for
every proof. No maximum arity of a library, size bound on its entries,
or charge for listing the bodies is assumed. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Fm

private theorem fourth_root {c : ℕ} (hc : 1 ≤ c) :
    ∃ m : ℕ, 1 ≤ m ∧ c ≤ m^4 ∧ m^4 ≤ 16*c := by
  have ex : ∃ t : ℕ, c ≤ t^4 := ⟨c,by
    simpa using Nat.pow_le_pow_right hc (show 1 ≤ 4 by decide)⟩
  let m := Nat.find ex
  have h : c ≤ m^4 := Nat.find_spec ex
  have pos : 1 ≤ m := by
    by_contra! u
    rw [show m = 0 by omega] at h
    simp at h
    omega
  refine ⟨m,pos,h,?_⟩
  by_cases e : m = 1
  · rw [e]; simp; omega
  have t : (m-1)^4 < c := Nat.lt_of_not_ge (Nat.find_min ex (show m-1 < m by omega))
  calc
    m^4 ≤ (2*(m-1))^4 := Nat.pow_le_pow_left (by omega) _
    _ = 16*(m-1)^4 := by rw [mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ t.le

/-- A tradeoff even for proofs with schematic replacement bodies,
provided a finite family closed under the needed lookups is given. -/
theorem support_lower {p : Lines} {rs : List Pred2} {δ : Fm} {n c : ℕ}
    (closed : Closed p rs) (hc : total p p.L ≤ c) (hw : weight rs ≤ 6*c)
    (hδ : δ.isB) (hL : 0 < p.L) (last : p.line (p.L-1) = Formula.embed (exs δ))
    (large : ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z) :
    n^4 < 1176^4*c^3 := by
  obtain ⟨m,hm,a,b⟩ := fourth_root (hL.trans_le ((count_le p).trans hc))
  have u : n < 147*m^3 := by
    by_contra! bad
    obtain ⟨z,hz,v⟩ := cover_witness closed δ hδ hL last hm (hc.trans a) (by omega) bad
    exact hz.not_ge (large _ v)
  calc
    n^4 < (147*m^3)^4 := Nat.pow_lt_pow_left u (by decide)
    _ = 147^4*(m^4)^3 := by ring
    _ ≤ 147^4*(16*c)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
    _ = _ := by ring

/-- The arithmetic library may depend on the proof and on the input. -/
def arithmeticCosts (n : ℕ) : Set ℕ := {c | ∃ bs, c ∈ libraryCosts bs n}

theorem uniform_lower {n c : ℕ} (v : c ∈ arithmeticCosts n) :
    n^4 < 1176^4*c^3 := by
  obtain ⟨_,δ,p,h,hb,_,hl,he,rfl,hw⟩ := v
  obtain ⟨rs,u,t⟩ := library_support h
  have := count_le p
  exact support_lower u le_rfl (by omega) hb hl he hw

theorem arithmetic_budget :
    ∃ A : ℕ, ∀ n : ℕ, 32 ≤ n → ∃ c, IsLeast (arithmeticCosts n) c ∧
      n^4 < 1176^4*c^3 ∧ c ≤ A*n*n := by
  classical
  obtain ⟨A,h⟩ := library_budget
  refine ⟨A,fun n hn => ?_⟩
  obtain ⟨d,v,_,w⟩ := h [] n hn
  have ex : ∃ c, c ∈ arithmeticCosts n := ⟨d,[],v.1⟩
  exact ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ e => Nat.find_min' ex e⟩,
    uniform_lower (Nat.find_spec ex),(Nat.find_min' ex (show d ∈ arithmeticCosts n from
      ⟨[],v.1⟩)).trans w⟩

end MetaGrowth.Hardy.PA.PredicateRule

namespace MetaGrowth.Hardy.PA.Fragment
open PredicateRule

def variablePrices (l k n : ℕ) : Set ℕ := {c | ∃ bs, c ∈ prices l bs k n}

theorem variable_lower {j n l c : ℕ} (hn : j ≤ n) (v : c ∈ variablePrices l (j+1) n) :
    j^4 < 1176^4*c^3 := by
  obtain ⟨bs,δ,q,g,hb,hs,hp,he,ec,hw⟩ := v
  exact uniform_lower ⟨bs,δ,q,g.library,hb,hs,hp,he,ec,fun z hz =>
    (diagonal_le hn).trans (hw z hz)⟩

theorem variable_budget :
    ∃ B A : ℕ, ∀ j n l : ℕ, 32 ≤ j → j ≤ n → n ≤ 2^(j+1) → B*j ≤ l →
      ∃ c, IsLeast (variablePrices l (j+1) n) c ∧
        j^4 < 1176^4*c^3 ∧ c ≤ A*j*j := by
  classical
  obtain ⟨B,A,h⟩ := regulated_budget
  refine ⟨B,A,fun j n l hj hn ht hl => ?_⟩
  obtain ⟨d,v,_,w⟩ := h [] j n l hj hn ht hl
  have u : d ∈ variablePrices l (j+1) n := ⟨[],v.1⟩
  have ex : ∃ c, c ∈ variablePrices l (j+1) n := ⟨d,u⟩
  exact ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ e => Nat.find_min' ex e⟩,
    variable_lower hn (Nat.find_spec ex),(Nat.find_min' ex u).trans w⟩

end MetaGrowth.Hardy.PA.Fragment
