import MetaGrowth.PredicateRoute

/-! Backward propagation under arbitrary iterations. Only the heights
of interpreted subformulas need a common finite cover. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic CE Fm
open Upper.Schematic.Formula (realize realize_embed)

theorem marked {S : List ℕ} {k : ℕ} {a : Fm} (h : visible S k a) :
    marks k a ⊆ S := by
  induction k generalizing a with
  | zero => simp [marks]
  | succ k ih =>
    cases a with
    | eq | lt => simp [marks]
    | all b | ball _ b | neg b =>
      simp only [visible] at h
      exact List.cons_subset.mpr ⟨h.1,ih h.2⟩
    | imp b c =>
      simp only [visible] at h
      refine List.cons_subset.mpr ⟨h.1,?_⟩
      intro i hi
      exact (List.mem_append.mp hi).elim (fun u => ih h.2.1 u) (fun u => ih h.2.2 u)

namespace Route
variable {p : Lines} {k s : ℕ} (w : Route p k s) {S : List ℕ}

def Covers (S : List ℕ) := ∀ y, Band (w.labels p.L) (k+2) s y → y ∈ S

theorem exposed (h : w.Covers S) {j : ℕ} (hj : j < p.L) {r : Pred2}
    (v : w.Allowed S j r) (a : Formula) (ha : tags 4 a ⊆ w.labels p.L) :
    visible S 4 (realize r a) := by
  have b := w.bounds j hj
  refine tags_visible v.2.1 le_rfl a ?_
  intro i hi
  exact ⟨h _ (Band.single (ha hi) (by omega)),h _ ((v.1.push (ha hi)).mono (by omega) b.2)⟩

theorem move (h : w.Covers S) {j a : ℕ} {r : Pred2} (hj : j < p.L) (ha : a < j)
    (v : w.Allowed S j r) (u : Charge w.d w.t j a (w.body j)) :
    w.Allowed S a (unary (realize r (w.body j))) := by
  obtain ⟨e,f,g⟩ := v.2.2
  refine ⟨?_,?_,_,transfer f (w.body j),?_⟩
  · simp only [unary,ht_sub]
    exact w.move_height hj v u
  · simp only [unary,marks_sub]
    exact marked (w.exposed h hj v _ (w.included hj).2)
  · have := total_mono p (show a+1 ≤ j from ha)
    have := (w.ok j hj).1
    rw [total_succ] at g
    omega

theorem local_step (h : w.Covers S) (j : ℕ) (hj : j < p.L) (r : Pred2)
    (v : w.Allowed S j r) : LocalStep p (w.Allowed S) j r := by
  rcases (w.ok j hj).2 with u|⟨a,ha,b,hb,e,ua,ub⟩|⟨a,ha,e,g⟩|⟨a,ha,e,g⟩|⟨a,ha,e,g⟩
  · exact .inl u
  · exact .inr (.inl ⟨a,ha,b,hb,e,w.prior ha v ua,w.prior hb v ub⟩)
  · exact .inr (.inr (.inl ⟨a,ha,e,w.prior ha v g⟩))
  · exact .inr (.inr (.inr ⟨a,ha,r,w.prior ha v g,by rw [e]⟩))
  · exact .inr (.inr (.inr ⟨a,ha,_,w.move h hj ha v g,by rw [e,replace_ok]⟩))

end Route

/-- Extraction from a line-indexed family under one finite height cover. -/
theorem local_witness {p : Lines} {R : ℕ → Pred2 → Prop} {A : Finset ℕ}
    (base : ∀ j < p.L, R j seed)
    (step : ∀ j < p.L, ∀ r, R j r → LocalStep p R j r)
    (vis : ∀ j < p.L, ∀ r, R j r →
      visible (A ∪ Finset.range 7).toList 4 (realize r (p.line j)))
    (size : ∀ j < p.L, ∀ r, R j r → (realize r (p.line j)).size ≤ 2^(total p p.L+2))
    {δ : Fm} (hb : δ.isB) (hl : 0 < p.L)
    (he : p.line (p.L-1) = Formula.embed (exs δ)) {n : ℕ}
    (rank : 2*A.card+16 ≤ n) (num : total p p.L + 7 ≤ 2^n) :
    ∃ z < Fe0 n, sat δ (scons z (fun _ => 0)) := by
  let U := A ∪ Finset.range 7
  have small : ∀ i ≤ 6, i ∈ U.toList := fun i hi =>
    Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega)))
  let N := total p p.L + 7
  let x := 2*(4*2^(total p p.L+2))+12
  have hx : x < 2^(N+1) := by
    unfold N x
    rw [pow_add 2 (total p p.L) 2,show total p p.L + 7 + 1 = total p p.L + 8 by omega,
      pow_add 2 (total p p.L) 8]
    have := Nat.one_le_two_pow (n := total p p.L)
    omega
  have hL : p.L+4 ≤ x := by
    have := Nat.lt_two_pow_self (n := total p p.L+2)
    have := count_le p
    unfold x
    omega
  have hU : 2*U.card+2 ≤ n := by
    have h := Finset.card_union_le A (Finset.range 7)
    rw [Finset.card_range] at h
    unfold U
    omega
  have hj : p.L-1 < p.L := by omega
  have v := vis _ hj _ (base _ hj)
  have d := local_embedding step small vis size _ hj _ (base _ hj) x le_rfl
    (fun _ => 0) (fun _ => Nat.zero_le _)
  rw [he,realize_embed] at v d
  obtain ⟨e,b,t⟩ := end_ok _ _ v hb
  rw [e,show p.L-1+1 = p.L by omega] at d
  obtain ⟨z,u,g⟩ := extract_at (k := n) (n := N) b (by unfold N; omega) hL hU hx d
  have lt : F (tower n) N < Fe0 n := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
      Fragment.below_next (j := n-1) (n := N) (by omega)
        (by rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]; exact num)
  exact ⟨z,u.trans lt,(t _).mp g⟩

namespace Route
variable {p : Lines} {k s : ℕ} (w : Route p k s)

/-- One extra level of the target tower absorbs the full exponential
size bound. In particular a term-only substitution has no depth charge. -/
theorem path_witness {A : Finset ℕ} (cap : ∀ y, Band (w.labels p.L) (k+2) s y → y ∈ A)
    {δ : Fm} (hb : δ.isB) (hl : 0 < p.L)
    (he : p.line (p.L-1) = Formula.embed (exs δ)) {n : ℕ}
    (rank : 2*A.card+16 ≤ n) (num : total p p.L + 7 ≤ 2^n) :
    ∃ z < Fe0 n, sat δ (scons z (fun _ => 0)) := by
  let U := A ∪ Finset.range 7
  have co : w.Covers U.toList := fun i h =>
    Finset.mem_toList.mpr (Finset.mem_union_left _ (cap i h))
  have vis (j : ℕ) (hj : j < p.L) (r : Pred2) (hr : w.Allowed U.toList j r) :
      visible U.toList 4 (realize r (p.line j)) := w.exposed co hj hr _ (w.included hj).1
  exact local_witness (w.start _) (w.local_step co) vis (fun _ _ _ hr => w.size hr)
    hb hl he rank num

end Route
end MetaGrowth.Hardy.PA.PredicateRule
