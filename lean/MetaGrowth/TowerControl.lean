import MetaGrowth.Quadratic

/-! Keep the finite tower height and the numerical input independent. -/
namespace MetaGrowth.Hardy.PA.Quadratic
open CE Fm

theorem absorb_at {k n x r M : ℕ} (hn : 2 ≤ n) (hx : M + 4 ≤ x)
    (hr : r+2 ≤ k) (hp : x < 2^(n+1)) :
    H (iterOp r (omul3 M)) x < F (tower k) n := by
  have h1 : Reach x (omul3 M) (omul3 (x+1)) := reach_replicate_le x _ (by omega)
  have h2 : Reach x (omul3 (x+1)) (opow (fin 4)) := by
    have : P x (opow (fin 4)) = omul3 (x + 1) := by
      simp [opow, fin, omul3, P, List.replicate_succ, zero]
    rw [← this]; exact Reach.step _ _
  have h3 : Reach x (opow (fin 4)) (tower 2) := by
    exact reach_opow (fin_reach x (by omega) _ (by simp [tower, opow, IsFin, one, zero]))
  have hb := reach_iterOp (h1.trans (h2.trans h3)) r
  rw [iterOp_tower, Nat.add_comm 2 r] at hb
  have hw : Reach n W2 (tower 2) :=
    reach_opow (fin_reach n (by omega) _ (by simp [tower, opow, IsFin, one, zero]))
  have hm : x < H (tower (r+2)) n := by
    have h := H_W2 n
    have ht := H_reach (hw.trans (reach_tower_le n (show 2 ≤ r+2 by omega)))
    have := Nat.mul_le_mul_left (2^(n+1)) (show 2 ≤ n+1 by omega)
    omega
  refine lt_of_le_of_lt (H_reach hb) (lt_of_lt_of_le (H_strictMono _ hm) ?_)
  rw [← H_add, F_eq_H]
  change H _ n ≤ H (tower (k+1)) n
  exact H_reach ((reach_double hn (r+1)).trans (reach_tower_le n (by omega)))

theorem extract_at {k n x r M : ℕ} {δ : Fm} (hδ : δ.isB) (hn : 2 ≤ n)
    (hx : M+4 ≤ x) (hr : r+2 ≤ k) (hp : x < 2^(n+1))
    (d : Der (r+1) x (omul3 M) {tr (exs δ) (fun _ => 0)}) :
    ∃ m < F (tower k) n, sat δ (scons m (fun _ => 0)) := by
  rw [tr_exs] at d
  have cut := Der.elim_iter (show 2 ≤ x by omega) r d
  obtain ⟨A,hA,hB⟩ := cut.elim0.bound (by
    intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst A
    exact Or.inr ⟨_, rfl, fun i => qf_tr _ _ hδ⟩)
  rw [Set.mem_singleton_iff] at hA
  subst A
  obtain ⟨m,hm,ht⟩ := hB
  exact ⟨m,hm.trans_lt (absorb_at hn hx hr hp),(tr_true _ _).mp ht⟩

end MetaGrowth.Hardy.PA.Quadratic
