import MetaGrowth.PredicateControl

/-! Direct infinitary embedding. Only a dependency path is followed.
There is no linear-size assumption on a PA proof after substitution. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic CE Fm
open Upper.Schematic.Formula (realize realize_embed)

theorem initial {a : Fm} {x b r : ℕ} {ρ : ℕ → ℕ}
    (ax : PAax a ∨ LogAx a) (sz : a.size ≤ b)
    (hx : 2*b+12 ≤ x) (hρ : ∀ i, ρ i ≤ x) : Der (r+1) x W3 {tr a ρ} := by
  rcases ax with h|h
  · rcases PAax_ok _ h with ⟨k,ψ,e,v⟩|⟨ψ,e⟩
    · rw [e] at sz ⊢
      rw [size_alls] at sz
      exact finW3 (by omega) (ax_basic v k x ρ hρ)
    · rw [e] at sz ⊢
      exact ax_ind (by omega) ψ sz
  · cases h with
    | a1 φ ψ => exact finW3 (by omega) (ax_a1 φ ψ sz)
    | a2 φ ψ χ => exact finW3 (by omega) (ax_a2 φ ψ χ sz)
    | a3 φ ψ => exact finW3 (by omega) (ax_a3 φ ψ sz)
    | a4 φ t => exact ax_a4 (by omega) hρ φ t sz
    | a5 φ ψ => exact finW3 (by omega) (ax_a5 φ ψ sz)
    | e1 t => exact finW3 (by omega) (ax_e1 t)
    | e2 φ s t => exact finW3 (by omega) (ax_e2 φ s t sz)
    | b1 t φ => exact finW3 (by omega) (ax_b1 t φ sz)
    | b2 t φ => exact ax_b2 (by omega) hρ t φ sz

theorem embedding (p : Lines) (B j : ℕ) (hj : j < p.L)
    (r : Pred2) (d : ℕ) (fit : Fits r d) (pay : total p (j+1)+d ≤ B)
    (x : ℕ) (hx : 2*2^B+12 ≤ x) (ρ : ℕ → ℕ) (hρ : ∀ i, ρ i ≤ x) :
    Der (2*B+1) x (omul3 (j+1)) {tr (realize r (p.line j)) ρ} := by
  induction j using Nat.strong_induction_on generalizing r d x ρ with
  | h j ih =>
    rw [total_succ] at pay
    have earlier (a : ℕ) (ha : a < j) : total p (a+1)+d ≤ B := by
      have := total_mono p (show a+1 ≤ j from ha)
      omega
    rcases p.valid j hj with h | ⟨a,ha,b,hb,e⟩ | ⟨a,ha,e⟩ | ⟨a,ha,b,e⟩
    · have sz := (expand fit (p.line j)).1.trans
        (Nat.pow_le_pow_right (show 0 < 2 by decide) (show mass (p.line j)+d ≤ B by omega))
      exact (initial (r := 2*B) (start_ok h r) sz hx hρ).mono_height
        (reach_replicate x (fin 3) j)
    · have da := ih a ha (ha.trans hj) r d fit (earlier a ha) x hx ρ hρ
      have db := ih b hb (hb.trans hj) r d fit (earlier b hb) x hx ρ hρ
      rw [e,realize] at db
      let u := realize r (p.line a)
      let v := realize r (p.line j)
      have rankA : RkLe (tr u ρ) (2*B) := by
        apply (tr_rank _ _).mono
        have w := earlier a ha
        rw [total_succ] at w
        exact (rank_ht u).trans (Nat.mul_le_mul_left _
          ((expand fit (p.line a)).2.trans (by omega)))
      have db' := (Der.inv_or (A₀ := (tr u ρ).dual) (A₁ := tr v ρ) db).mono_set
        (Γ' := insert (tr u ρ).dual {tr v ρ}) (by
          intro y hy
          simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff] at hy ⊢
          rcases hy with h|h|⟨h,k⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h k)
      exact Der.cut (tr u ρ) (2*B) rankA (by omega) (lt_omul3 ha) (lt_omul3 hb)
        (da.mono_set (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) db'
    · rw [e,realize]
      exact Der.all (f := fun i => tr (realize r (p.line a)) (scons i ρ))
        (fun _ => omul3 (a+1)) (Set.mem_singleton _) (fun _ => lt_omul3 ha)
        (fun i => (ih a ha (ha.trans hj) r d fit (earlier a ha)
          (max x i) (by omega) (scons i ρ) (scons_le hρ)).mono_set
            (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    · have liftHeight : ∀ {Γ}, Der (2*B+1) x (omul3 (a+1)) Γ →
          Der (2*B+1) x (omul3 (j+1)) Γ :=
        fun u => u.mono_height (reach_replicate_le x (fin 3) (by omega))
      rw [e]
      rcases body_paid b (p.line a) with v|v
      · rw [v]
        exact liftHeight (ih a ha (ha.trans hj) r d fit (earlier a ha) x hx ρ hρ)
      · rw [replace_ok]
        rw [e] at pay
        have := total_mono p (show a+1 ≤ j from ha)
        exact liftHeight (ih a ha (ha.trans hj) _ _ (transfer fit b) (by omega) x hx ρ hρ)

end MetaGrowth.Hardy.PA.PredicateRule
