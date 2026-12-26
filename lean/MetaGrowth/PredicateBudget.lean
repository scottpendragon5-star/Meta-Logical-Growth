import MetaGrowth.PredicateEmbed
import MetaGrowth.TowerControl
import MetaGrowth.QuadraticBudget

/-! Bounds on the unrestricted, iterated unary substitution rule.
The lower bound charges just syntax nodes, including all line roots.
The upper bound uses a plain PA proof. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Build Quadratic CE Fm

theorem small_witness (p : Lines) (δ : Fm) (hδ : δ.isB)
    (hL : 0 < p.L) (last : p.line (p.L-1) = Formula.embed (exs δ))
    {k n : ℕ} (hk : 2*total p p.L+6 ≤ k) (hn : total p p.L+5 ≤ n) :
    ∃ m < F (tower k) n, sat δ (scons m (fun _ => 0)) := by
  let B := total p p.L+2
  let x := 2*2^B+12
  have hs : Fits seed 2 := by constructor <;> decide
  have d := embedding p B (p.L-1) (by omega) seed 2 hs
    (by rw [show p.L-1+1 = p.L by omega]) x le_rfl
    (fun _ => 0) (fun _ => Nat.zero_le _)
  rw [last,Formula.realize_embed,show p.L-1+1 = p.L by omega] at d
  have hl := count_le p
  have hp : x < 2^(n+1) := by
    have w := Nat.pow_le_pow_right (show 0 < 2 by decide) (show B+4 ≤ n+1 by unfold B; omega)
    rw [pow_add] at w
    have := Nat.one_le_two_pow (n := B)
    unfold x
    omega
  have hx : p.L+4 ≤ x := by
    have := Nat.lt_two_pow_self (n := B)
    unfold x B at *
    omega
  exact extract_at hδ (by omega) hx (by unfold B; omega) hp d

def costs (k n : ℕ) : Set ℕ := {c | ∃ (δ : Fm) (p : Lines),
  δ.isB ∧ (∀ i, δ.occ i → i = 0) ∧ 0 < p.L ∧
  p.line (p.L-1) = Formula.embed (exs δ) ∧ total p p.L = c ∧
  ∀ z, sat δ (scons z (fun _ => 0)) → F (tower k) n ≤ z}

theorem lower {c k n : ℕ} (e : c ∈ costs k n) : k < 2*c+6 ∨ n < c+5 := by
  obtain ⟨δ,p,hb,_,hl,he,rfl,r⟩ := e
  by_contra! bad
  obtain ⟨m,u,v⟩ := small_witness p δ hb hl he bad.1 bad.2
  exact u.not_ge (r _ v)

theorem plain_cost (p : Book) : total (plain p) (plain p).L = p.len := by
  simp [total,plain,mass_embed,Proof.len]

theorem budget :
    ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ c, IsLeast (costs (n+1) n) c ∧
      n < 2*c+5 ∧ c ≤ A*n*n := by
  classical
  obtain ⟨A,h⟩ := Upper.quadratic_upper
  refine ⟨A,fun n hn => ?_⟩
  obtain ⟨δ,p,hb,hs,hl,he,hc,_,hw⟩ := h n hn
  have mem : p.len ∈ costs (n+1) n :=
    ⟨δ,plain p,hb,hs,hl,congrArg Formula.embed he,plain_cost p,hw⟩
  have w : ∃ c, c ∈ costs (n+1) n := ⟨_,mem⟩
  have v : p.len ≤ costOf p δ := (len_le p).trans (Nat.le_add_right _ _)
  refine ⟨Nat.find w,⟨Nat.find_spec w,fun _ h => Nat.find_min' w h⟩,?_,
    (Nat.find_min' w mem).trans (v.trans hc)⟩
  have := lower (Nat.find_spec w)
  omega

end MetaGrowth.Hardy.PA.PredicateRule
