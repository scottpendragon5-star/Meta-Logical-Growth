import MetaGrowth.PredicateSupport

/-! Embed under a common trimming. Backward changes of interpretation
consume no cut rank, and the ordinal height still counts written lines. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic CE Fm
open Upper.Schematic.Formula (realize realize_embed)

private theorem trim_initial {S : List ℕ} (small : ∀ i ≤ 6, i ∈ S) {a : Fm}
    (v : visible S 4 a) (h : PAax a ∨ LogAx a) : PAax (trim S a) ∨ LogAx (trim S a) := by
  rcases h with (h|⟨b,e⟩)|h
  · have keep (b : Fm) (hb : ht b ≤ 6) : trim S b = b := by
      induction b with
      | eq | lt => rfl
      | neg a ih | all a ih | ball _ a ih | imp a b ih ih' =>
        rw [trim,wrap,ite_eq_left (small _ hb)]
        simp only [ht] at hb
        congr 1 <;> apply_assumption <;> omega
    have t : ∀ b ∈ PAbasic, ht b ≤ 6 := by decide
    rw [keep _ (t _ h)]
    exact .inl (.inl h)
  · rw [e] at v ⊢
    exact .inl (.inr ⟨_,induction_ok _ b v⟩)
  · exact .inr (logical _ h v)

private theorem weight_le {r : Pred2} {rs : List Pred2} (hr : r ∈ rs) :
    r.val.size ≤ weight rs := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    simp only [weight,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp hr with e|e
    · rw [e]; omega
    · have := ih e; omega

/-- A proof can use different interpretations on different lines.
A backward step must supply membership in the earlier family. -/
def LocalStep (p : Lines) (R : ℕ → Pred2 → Prop) (j : ℕ) (r : Pred2) : Prop :=
  Start (p.line j) ∨
  (∃ a < j, ∃ b < j, p.line b = Formula.imp (p.line a) (p.line j) ∧ R a r ∧ R b r) ∨
  (∃ a < j, p.line j = Formula.all (p.line a) ∧ R a r) ∨
  (∃ a < j, ∃ q, R a q ∧ realize r (p.line j) = realize q (p.line a))

theorem local_embedding {p : Lines} {R : ℕ → Pred2 → Prop}
    (step : ∀ j < p.L, ∀ r, R j r → LocalStep p R j r)
    {S : Finset ℕ} (small : ∀ i ≤ 6, i ∈ S.toList)
    (vis : ∀ j < p.L, ∀ r, R j r → visible S.toList 4 (realize r (p.line j)))
    {B : ℕ} (size : ∀ j < p.L, ∀ r, R j r → (realize r (p.line j)).size ≤ B)
    (j : ℕ) (hj : j < p.L) (r : Pred2) (hr : R j r)
    (x : ℕ) (hx : 2*(4*B)+12 ≤ x)
    (ρ : ℕ → ℕ) (hρ : ∀ i, ρ i ≤ x) :
    Der (2*S.card+1) x (omul3 (j+1)) {tr (trim S.toList (realize r (p.line j))) ρ} := by
  induction j using Nat.strong_induction_on generalizing r x ρ with
  | h j ih =>
    have v := vis j hj r hr
    rcases step j hj r hr with h|⟨a,ha,b,hb,e,hu,hv⟩|⟨a,ha,e,hu⟩|⟨a,ha,q,hq,e⟩
    · have sz := (trim_size S.toList (realize r (p.line j))).trans
        (Nat.mul_le_mul_left _ (size j hj r hr))
      exact (initial (r := 2*S.card) (trim_initial small v (start_ok h r)) sz hx hρ).mono_height
        (reach_replicate x (fin 3) j)
    · have da := ih a ha (ha.trans hj) r hu x hx ρ hρ
      have db := ih b hb (hb.trans hj) r hv x hx ρ hρ
      have vb := vis b (hb.trans hj) r hv
      rw [e,realize] at vb db
      rw [mp_ok _ _ _ vb] at db
      let u := trim S.toList (realize r (p.line a))
      let w := trim S.toList (realize r (p.line j))
      have rankA : RkLe (tr u ρ) (2*S.card) :=
        (tr_rank _ _).mono ((rank_ok _ _).trans (Nat.mul_le_mul_left _ (count_bound S _)))
      have db' := (Der.inv_or (A₀ := (tr u ρ).dual) (A₁ := tr w ρ) db).mono_set
        (Γ' := insert (tr u ρ).dual {tr w ρ}) (by
          intro y hy
          simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff] at hy ⊢
          rcases hy with h|h|⟨h,k⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h k)
      exact Der.cut (tr u ρ) (2*S.card) rankA (by omega) (lt_omul3 ha) (lt_omul3 hb)
        (da.mono_set (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))) db'
    · rw [e,realize] at v ⊢
      rw [gen_ok _ _ v]
      exact Der.all (f := fun i => tr (trim S.toList (realize r (p.line a))) (scons i ρ))
        (fun _ => omul3 (a+1)) (Set.mem_singleton _) (fun _ => lt_omul3 ha)
        (fun i => (ih a ha (ha.trans hj) r hu (max x i) (by omega)
          (scons i ρ) (scons_le hρ)).mono_set
            (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    · rw [e]
      exact (ih a ha (ha.trans hj) q hq x hx ρ hρ).mono_height
        (reach_replicate_le x (fin 3) (by omega))

theorem trim_embedding {p : Lines} {rs : List Pred2} (closed : Closed p rs)
    {S : Finset ℕ} (small : ∀ i ≤ 6, i ∈ S.toList)
    (vis : ∀ j < p.L, ∀ r ∈ rs, visible S.toList 4 (realize r (p.line j)))
    (j : ℕ) (hj : j < p.L) (r : Pred2) (hr : r ∈ rs)
    (x : ℕ) (hx : 2*(4*(total p p.L * weight rs))+12 ≤ x)
    (ρ : ℕ → ℕ) (hρ : ∀ i, ρ i ≤ x) :
    Der (2*S.card+1) x (omul3 (j+1)) {tr (trim S.toList (realize r (p.line j))) ρ} := by
  have step (i : ℕ) (hi : i < p.L) (q : Pred2) (hq : q ∈ rs) :
      LocalStep p (fun _ t => t ∈ rs) i q := by
    rcases closed.2 i hi with h|⟨a,ha,b,hb,e⟩|⟨a,ha,e⟩|⟨a,ha,f⟩
    · exact .inl h
    · exact .inr (.inl ⟨a,ha,b,hb,e,hq,hq⟩)
    · exact .inr (.inr (.inl ⟨a,ha,e,hq⟩))
    · exact .inr (.inr (.inr ⟨a,ha,f q hq⟩))
  refine local_embedding (R := fun _ t => t ∈ rs) step small vis
    (B := total p p.L * weight rs) ?_ j hj r hr x hx ρ hρ
  intro i hi q hq
  have fee := total_mono p (show i+1 ≤ p.L from hi)
  rw [total_succ] at fee
  exact (realize_size _ _).trans (Nat.mul_le_mul (by omega) (weight_le hq))

theorem cover_witness {p : Lines} {rs : List Pred2} (closed : Closed p rs)
    (δ : Fm) (hδ : δ.isB) (hL : 0 < p.L)
    (last : p.line (p.L-1) = Formula.embed (exs δ))
    {m n : ℕ} (hm : 1 ≤ m) (hc : total p p.L ≤ m^4) (hw : weight rs ≤ 6*m^4)
    (hn : 147*m^3 ≤ n) :
    ∃ z < Fe0 n, sat δ (scons z (fun _ => 0)) := by
  obtain ⟨S,s,b,v⟩ := common_cover hm hc hw
  let x := 48*m^8+12
  have hx : 2*(4*(total p p.L * weight rs))+12 ≤ x := by
    have t := Nat.mul_le_mul hc hw
    rw [show m^4*(6*m^4) = 6*m^8 by ring] at t
    unfold x
    omega
  have h3 := Nat.pow_le_pow_right hm (show 1 ≤ 3 by decide)
  rw [pow_one] at h3
  have hp : x < 2^(n+1) := by
    have a := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := m))) 8
    have u := Nat.pow_le_pow_right (show 0 < 2 by decide) (show m*8+6 ≤ n+1 by omega)
    rw [pow_add, pow_mul] at u
    have := Nat.one_le_pow 8 m hm
    unfold x
    omega
  have hl : p.L+4 ≤ x := by
    have := count_le p
    have := Nat.pow_le_pow_right hm (show 4 ≤ 8 by decide)
    unfold x
    omega
  have e := v (p.L-1) (by omega) seed closed.1
  have d := trim_embedding closed b v (p.L-1) (by omega) seed closed.1 x hx
    (fun _ => 0) (fun _ => Nat.zero_le _)
  rw [last,realize_embed] at e d
  obtain ⟨eq,hb,u⟩ := end_ok _ _ e hδ
  rw [eq,show p.L-1+1 = p.L by omega] at d
  obtain ⟨z,hz,g⟩ := extract_at (k := n+1) (n := n) hb (by omega) hl (by omega) hp d
  exact ⟨z,hz,(u _).mp g⟩

end MetaGrowth.Hardy.PA.PredicateRule
