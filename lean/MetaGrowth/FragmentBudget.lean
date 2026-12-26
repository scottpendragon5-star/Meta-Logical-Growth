import MetaGrowth.FragmentScale

/-! Two-sided estimates at finite tower targets with a uniform,
linearly growing supply of induction blocks. -/
namespace MetaGrowth.Hardy.PA.Fragment
open Fm Quadratic Build CE

theorem tree_family :
    ∃ B A : ℕ, ∀ j n l : ℕ, 1 ≤ j → n ≤ 2^(j+1) → B*j ≤ l →
      ∃ c ∈ treeCosts l (j+1) n, c ≤ A*j*j := by
  obtain ⟨A,h⟩ := Upper.quadratic_upper
  let K := 128*A+169
  refine ⟨2*K,16*A,fun j n l hj hn hl => ?_⟩
  obtain ⟨δ,p,hb,hs,hp,he,hc,_,hw⟩ := h (j+1) (Nat.succ_pos _)
  have size : p.len ≤ 4*A*j*j := by
    have u : p.len ≤ Upper.costOf p δ := (len_le p).trans (Nat.le_add_right _ _)
    refine (u.trans hc).trans ?_
    calc
      _ ≤ A*(2*j)*(2*j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by ring
  have sq : 32*p.len+168 < (K*j+1)*(K*j+1) := by
    have q : 1 ≤ j*j := Nat.mul_pos hj hj
    calc
      _ < K*j*j := by
        unfold K
        rw [Nat.add_mul,Nat.add_mul,show 128*A*j*j = 32*(4*A*j*j) by ring,
          show 169*j*j = 169*(j*j) by ring]
        omega
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (by
        have := Nat.le_mul_of_pos_left j (show 0 < K by unfold K; omega)
        omega)
  obtain ⟨q,θ,u,v,w,e,b,g⟩ := compress p δ hb hs hp he sq
    (show 2*(K*j) ≤ l by rw [← Nat.mul_assoc]; exact hl)
  refine ⟨q.len,⟨θ,q,⟨u,v,w,e⟩,rfl,fun z t =>
    (below_next hj hn).le.trans (hw z ((g _).mp t))⟩,?_⟩
  exact b.trans ((Nat.mul_le_mul_left 4 size).trans_eq (by ring))

theorem graph_family :
    ∃ B A : ℕ, ∀ j n l : ℕ, 1 ≤ j → n ≤ 2^(j+1) → B*j ≤ l →
      ∃ c ∈ graphCosts l (j+1) n, c ≤ A*j := by
  obtain ⟨A,h⟩ := Dag.linear_family
  refine ⟨8*A,2*A,fun j n l hj hn hl => ?_⟩
  obtain ⟨s,p,hs,hp,he,hc⟩ := h (j+1) (Nat.succ_pos _)
  have cost : Dag.structural s p ≤ 2*A*j :=
    hc.trans ((Nat.mul_le_mul_left A (show j+1 ≤ 2*j by omega)).trans_eq (by ring))
  have u := Dag.cost_le s p
  have v : s.length ≤ 2*A*j := (Nat.le_add_right _ _).trans (u.trans cost)
  have r (i : ℕ) (hi : i < p.L) : 2*rank (p.line i) ≤ l := by
    have := (Dag.line_bounds hs i hi).2
    rw [show 8*A*j = 4*(2*A*j) by ring] at hl
    omega
  let q := restrictBook p r
  obtain ⟨hb,hv,_,hw,_⟩ := Upper.explicit_family.2 (j+1)
  exact ⟨_,⟨_,q,s,⟨hb,hv,hp,he⟩,hs,rfl,fun z h =>
    ((below_next hj hn).trans (hw z h)).le⟩,cost⟩

theorem strip_budget :
    ∃ B A : ℕ, ∀ j n l : ℕ, 32 ≤ j → j ≤ n → n ≤ 2^(j+1) → B*j ≤ l →
      ∃ c d, IsLeast (treeCosts l (j+1) n) c ∧ IsLeast (graphCosts l (j+1) n) d ∧
        j*j < 128*c ∧ c ≤ A*j*j ∧ j < 2*d+4 ∧ d ≤ A*j := by
  classical
  obtain ⟨B,A,t⟩ := tree_family
  obtain ⟨D,C,g⟩ := graph_family
  refine ⟨max B D,max A C,fun j n l hj hn he hl => ?_⟩
  obtain ⟨u,v,w⟩ := t j n l (by omega) he
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hl)
  obtain ⟨x,y,z⟩ := g j n l (by omega) he
    ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hl)
  have a : ∃ c, c ∈ treeCosts l (j+1) n := ⟨_,v⟩
  have b : ∃ c, c ∈ graphCosts l (j+1) n := ⟨_,y⟩
  exact ⟨Nat.find a,Nat.find b,⟨Nat.find_spec a,fun _ h => Nat.find_min' a h⟩,
    ⟨Nat.find_spec b,fun _ h => Nat.find_min' b h⟩,tree_lower hj hn (Nat.find_spec a),
    (Nat.find_min' a v).trans (w.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (le_max_left _ _)))),graph_lower hn (Nat.find_spec b),
    (Nat.find_min' b y).trans (z.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))⟩

end MetaGrowth.Hardy.PA.Fragment
