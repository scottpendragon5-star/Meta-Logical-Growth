import MetaGrowth.Trimming

/-!
# Paper III, Appendix C. Quadratic lower bound

For a bounded existential theorem, a PA proof of node count L with 128 L ≤ n²
and n ≥ 32 yields a witness strictly below F_{ε₀}(n). The argument uses the
two independent bounds in embed_of_rank and the controlled calculus of Appendix B.
-/

namespace MetaGrowth.Hardy.PA.Quadratic
open CE Fm

theorem reach_double {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    Reach n (add (tower (j+1)) (tower (j+1))) (tower (j+2)) := by
  have step : ∀ i, Lt n (tower i) (tower (i+1)) := by
    intro i
    induction i with
    | zero =>
      change Reach n (fin 2) (tower 1)
      exact fin_reach n (by omega) _ (by simp [tower,opow,IsFin,one,zero])
    | succ i ih => exact (lemma_h hn ih).2
  exact (lemma_h hn (step j)).1

/-- Absorb the numerical control into one extra level of the ordinal tower. -/
theorem absorb {n x r M : ℕ} (hn : 2 ≤ n) (hx : M + 4 ≤ x)
    (hr : r+1 ≤ n) (hp : x < 2^(n+1)) :
    H (iterOp r (omul3 M)) x < Fe0 n := by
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
  rw [← H_add, Fe0, F_eq_H]
  change H _ n ≤ H (tower (n+2)) n
  exact H_reach ((reach_double hn (r+1)).trans (reach_tower_le n (by omega)))

theorem tr_rank : ∀ (φ : Fm) (ρ : ℕ → ℕ), RkLe (tr φ ρ) (rank φ)
  | eq _ _, _ => .atom _ _
  | lt _ _, _ => .atom _ _
  | neg φ, ρ => (tr_rank φ ρ).dual
  | imp φ ψ, ρ => by
    simp only [tr,rank]
    exact .or (((tr_rank φ ρ).dual).mono (by omega)) ((tr_rank ψ ρ).mono (by omega))
  | all φ, ρ => .all (fun i => tr_rank φ (scons i ρ))
  | ball t φ, ρ => by
    simp only [tr,rank]
    split
    · exact .atom _ _
    · exact .all (fun i => .or (.atom _ _) (tr_rank φ (scons i ρ)))

theorem ren_size (a : Fm) (σ : ℕ → Tm) (h : ∀ i, (σ i).size = 1) :
    (a.subst σ).size = a.size := by
  have tm (t : Tm) (σ : ℕ → Tm) (h : ∀ i, (σ i).size = 1) :
      (t.subst σ).size = t.size := by
    induction t <;> simp_all [Tm.size,Tm.subst]
  have step (σ : ℕ → Tm) (h : ∀ i, (σ i).size = 1) : ∀ i, (lift σ i).size = 1 := by
    intro i; cases i <;> simp [lift,Tm.size,Tm.size_shift,h]
  induction a generalizing σ with
  | eq | lt => simp only [subst,size,tm _ σ h]
  | neg a ih => simp only [subst,size,ih σ h]
  | imp a b ia ib => simp only [subst,size,ia σ h,ib σ h]
  | all a ih => simp only [subst,size,ih _ (step σ h)]
  | ball t a ih => simp only [subst,size,tm _ σ h,ih _ (step σ h)]

theorem trim_size (S : List ℕ) (a : Fm) : (trim S a).size ≤ 4*a.size := by
  have hb (a : Fm) : (boxF a).size ≤ 4*a.size := by
    have := size_pos' a
    have sh : a.shift.size = a.size := ren_size _ _ (fun _ => rfl)
    unfold boxF; split <;> simp only [size,Tm.size,sh] <;> omega
  induction a with
  | eq | lt => simp only [trim]; omega
  | neg a ih | all a ih | ball _ a ih | imp a b ih ih' =>
    rw [trim,wrap]; split
    · simp only [size]; omega
    · exact hb _

/-- Include all depths of the fixed basic axioms, at a total extra weight of 21. -/
def depths (p : Proof PAax) := support ((List.range p.L).map p.line) ++ [1,2,3,4,5,6]

theorem basic_trim (p : Proof PAax) (a : Fm) (ha : a ∈ PAbasic) :
    trim (depths p) a = a := by
  have h : ∀ b ∈ PAbasic, ht b ≤ 6 := by decide
  have keep (b : Fm) (hb : ht b ≤ 6) : trim (depths p) b = b := by
    induction b with
    | eq | lt => rfl
    | neg a ih | all a ih | ball _ a ih | imp a b ih ih' =>
      rw [trim,wrap,ite_eq_left]
      · simp only [ht] at hb
        congr 1 <;> apply_assumption <;> omega
      · apply List.mem_append.mpr; right
        simp only [List.mem_cons,List.not_mem_nil,ht] at *; omega
  exact keep _ (h _ ha)

theorem vis (p : Proof PAax) (j : ℕ) (hj : j < p.L) :
    visible (depths p) 4 (p.line j) := by
  let l := (List.range p.L).map p.line
  have hl : p.line j ∈ l := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  apply marks_ok
  intro m hm
  apply List.mem_append.mpr; left
  change m ∈ support l
  generalize l = z at hl ⊢
  induction z with
  | nil => simp at hl
  | cons a z ih =>
    rw [support,List.mem_append]
    rcases List.mem_cons.mp hl with H | H
    · rw [← H]; exact .inl hm
    · exact .inr (ih H)

def trimmed (p : Proof PAax) : Proof PAax where
  L := p.L
  line j := trim (depths p) (p.line j)
  valid := by
    intro j hj
    have v := vis p j hj
    rcases p.valid j hj with (h|⟨a,h⟩) | h | ⟨a,ha,b,hb,H⟩ | ⟨a,ha,H⟩
    · exact .inl (.inl (by rw [basic_trim p _ h]; exact h))
    · rw [h] at v ⊢
      exact .inl (.inr ⟨_,induction_ok _ a v⟩)
    · exact .inr (.inl (logical _ h v))
    · have vb := vis p b (by omega)
      rw [H] at vb
      exact .inr (.inr (.inl ⟨a,ha,b,hb,by rw [H,mp_ok _ _ _ vb]⟩))
    · rw [H] at v ⊢
      exact .inr (.inr (.inr ⟨a,ha,gen_ok _ _ v⟩))

theorem len_trim (p : Proof PAax) : (trimmed p).len ≤ 4*p.len := by
  unfold Proof.len
  have four (k : ℕ) : ∑ j ∈ Finset.range k, 4 * (p.line j).size =
      4 * ∑ j ∈ Finset.range k, (p.line j).size := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,Nat.mul_add]
  rw [← four]
  exact Finset.sum_le_sum (fun j _ => trim_size (depths p) (p.line j))

theorem cost_depths (p : Proof PAax) : (depths p).sum ≤ 4*p.len + 21 := by
  have h : ∀ k, budget ((List.range k).map p.line) =
      ∑ i ∈ Finset.range k, (p.line i).size := by
    have ap : ∀ l a, budget (l ++ [a]) = budget l + a.size := by
      intro l a; induction l <;> simp_all [budget,Nat.add_assoc]
    intro k; induction k with
    | zero => simp [budget]
    | succ k ih => rw [List.range_succ,List.map_append,List.map_singleton,ap,ih,Finset.sum_range_succ]
  unfold depths Proof.len
  rw [List.sum_append]
  have t := support_cost ((List.range p.L).map p.line)
  rw [h] at t
  exact Nat.add_le_add_right t 21

theorem pow_bound (n : ℕ) (hn : 32 ≤ n) : n*n+12 < 2^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith

/-- A concrete lower bound for Paper III, node-count version. -/
theorem quadratic_lower (p : Proof PAax) (δ : Fm) (hδ : δ.isB) (hL : 0 < p.L)
    (last : p.line (p.L-1) = exs δ) (n : ℕ) (hn : 32 ≤ n) (cost : 128*p.len ≤ n*n) :
    ∃ m < Fe0 n, sat δ (scons m (fun _ => 0)) := by
  have hr : ∀ i < (trimmed p).L, ∀ ρ, RkLe (tr ((trimmed p).line i) ρ) (n-1) := by
    intro i _ ρ
    apply (tr_rank _ _).mono
    change rank (trim (depths p) (p.line i)) ≤ n-1
    have u := rank_square (depths p) (p.line i)
    have v := cost_depths p
    by_contra! h
    have t := Nat.mul_le_mul (show n ≤ rank (trim (depths p) (p.line i)) by omega)
      (show n ≤ rank (trim (depths p) (p.line i)) by omega)
    have := Nat.mul_le_mul hn hn
    omega
  let x := 2*(4*p.len)+12
  have v := vis p (p.L-1) (by omega)
  rw [last] at v
  obtain ⟨he,hb,hs⟩ := end_ok (depths p) δ v hδ
  have d := embed_of_rank PAax_ok (trimmed p) (len_trim p) hr (p.L-1)
    (show p.L-1 < p.L by omega) x le_rfl (fun _ => 0) (fun _ => Nat.zero_le _)
  change Der _ x _ {tr (trim (depths p) (p.line (p.L-1))) _} at d
  rw [last,he,tr_exs,show p.L-1+1 = p.L by omega] at d
  have cut := Der.elim_iter (show 2 ≤ x by unfold x; omega) (n-1) d
  obtain ⟨A,hA,hB⟩ := cut.elim0.bound (by
    intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst A
    exact Or.inr ⟨_, rfl, fun i => qf_tr _ _ hb⟩)
  rw [Set.mem_singleton_iff] at hA
  subst A
  obtain ⟨m,hm,ht⟩ := hB
  have htower := absorb (n:=n) (x:=x) (M:=p.L) (r:=n-1) (by omega)
    (by have := L_le_len p; unfold x; omega) (by omega)
    (by have := pow_bound n hn; unfold x; omega)
  exact ⟨m, lt_of_le_of_lt hm htower, (hs _).mp ((tr_true _ _).mp ht)⟩


end MetaGrowth.Hardy.PA.Quadratic
