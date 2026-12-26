import MetaGrowth.PredicateBudget

/-! Finite libraries of arithmetic predicates. The number of
applications of substitution is unrestricted. Each interpretation of
a previous line is computed once and may be cited arbitrarily often. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Build Fm
open Upper.Schematic.Formula (realize realize_embed)

def Library (bodies : List Fm) (p : Lines) : Prop :=
  ∀ j < p.L, Start (p.line j) ∨
    (∃ u < j, ∃ v < j, p.line v = Formula.imp (p.line u) (p.line j)) ∨
    (∃ u < j, p.line j = Formula.all (p.line u)) ∨
    (∃ u < j, ∃ b ∈ bodies, p.line j = replace (Formula.embed b) (p.line u))

def contexts (bodies : List Fm) := seed :: bodies.map unary

def weight (rs : List Pred2) := (rs.map (fun r => r.val.size)).sum

theorem push_len (p : Book) (a : Fm) (h : Ready p a) :
    (push p a h).len = p.len + a.size := by
  simp only [Proof.len,push,Finset.sum_range_succ,ite_eq_right (Nat.lt_irrefl _)]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.mp hi)]

theorem move_ready {p q : Book} {a : Fm} (k : Keeps p q) (h : Ready p a) : Ready q a := by
  cases h with
  | pa u => exact .pa u
  | logic u => exact .logic u
  | gen u => exact .gen (k u)
  | mp u v => exact .mp (k u) (k v)

private theorem emit (rs : List Pred2) (q : Book) (a : Formula)
    (v : ∀ r ∈ rs, Seen q (realize r a) ∨ Ready q (realize r a)) :
    ∃ z : Book, Keeps q z ∧ (∀ r ∈ rs, Seen z (realize r a)) ∧
      z.len ≤ q.len + mass a * weight rs := by
  induction rs with
  | nil => exact ⟨q,fun _ h => h,by simp,Nat.le_add_right _ _⟩
  | cons r rs ih =>
    obtain ⟨z,k,h,l⟩ := ih (fun t ht => v t (List.mem_cons_of_mem _ ht))
    have e : weight (r :: rs) = weight rs + r.val.size := by simp [weight,Nat.add_comm]
    rw [e,Nat.mul_add]
    rcases v r List.mem_cons_self with u | u
    · refine ⟨z,k,?_,by omega⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|w
      · exact k u
      · exact h t w
    · let b := move_ready k u
      refine ⟨push z _ b,fun _ w => push_keeps _ _ _ (k w),?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|w
        · exact push_seen _ _ _
        · exact push_keeps _ _ _ (h t w)
      · rw [push_len]
        have := realize_size r a
        omega

theorem compile_library {bodies : List Fm} {p : Lines} (h : Library bodies p)
    (j : ℕ) (hj : j ≤ p.L) :
    ∃ q : Book, (∀ i < j, ∀ r ∈ contexts bodies, Seen q (realize r (p.line i))) ∧
      q.len ≤ total p j * weight (contexts bodies) := by
  induction j with
  | zero => exact ⟨empty,by simp,by simp [empty,Proof.len]⟩
  | succ j ih =>
    obtain ⟨q,hq,w⟩ := ih (by omega)
    have v (r : Pred2) (hr : r ∈ contexts bodies) :
        Seen q (realize r (p.line j)) ∨ Ready q (realize r (p.line j)) := by
      rcases h j hj with u|⟨a,ha,b,hb,e⟩|⟨a,ha,e⟩|⟨a,ha,b,hb,e⟩
      · exact Or.inr ((start_ok u r).elim Ready.pa Ready.logic)
      · have t := hq b hb r hr
        rw [e,realize] at t
        exact Or.inr (.mp (hq a ha r hr) t)
      · rw [e,realize]
        exact Or.inr (.gen (hq a ha r hr))
      · rw [e,replace_ok,realize_embed]
        exact Or.inl (hq a ha _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hb,rfl⟩)))
    obtain ⟨z,k,g,l⟩ := emit _ q _ v
    refine ⟨z,?_,?_⟩
    · intro i hi r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with u|rfl
      · exact k (hq i u r hr)
      · exact g r hr
    · rw [total_succ,Nat.add_mul]
      omega

def libraryCosts (bodies : List Fm) (n : ℕ) : Set ℕ := {c | ∃ (δ : Fm) (p : Lines),
  Library bodies p ∧ δ.isB ∧ (∀ i, δ.occ i → i = 0) ∧ 0 < p.L ∧
  p.line (p.L-1) = Formula.embed (exs δ) ∧ total p p.L = c ∧
  ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z}

theorem library_lower {n c : ℕ} {bodies : List Fm} (hn : 32 ≤ n)
    (v : c ∈ libraryCosts bodies n) : n*n < 128*(c*weight (contexts bodies)) := by
  obtain ⟨δ,p,h,hb,_,hp,he,rfl,hw⟩ := v
  obtain ⟨q,hq,w⟩ := compile_library h p.L le_rfl
  have t := hq (p.L-1) (by omega) seed List.mem_cons_self
  rw [he,realize_embed] at t
  obtain ⟨i,hi,ei⟩ := t
  let z : Book := ⟨i+1,q.line,fun j hj => q.valid j (by omega)⟩
  have sz : z.len ≤ q.len := Finset.sum_le_sum_of_subset (Finset.range_mono hi)
  by_contra! bad
  obtain ⟨m,u,r⟩ := Quadratic.quadratic_lower z δ hb (Nat.succ_pos _) ei n hn (by omega)
  exact u.not_ge (hw m r)

theorem library_budget :
    ∃ A : ℕ, ∀ (bodies : List Fm) (n : ℕ), 32 ≤ n →
      ∃ c, IsLeast (libraryCosts bodies n) c ∧
        n*n < 128*(c*weight (contexts bodies)) ∧ c ≤ A*n*n := by
  classical
  obtain ⟨A,h⟩ := Upper.quadratic_upper
  refine ⟨A,fun bodies n hn => ?_⟩
  obtain ⟨δ,p,hb,hs,hl,he,hc,_,hw⟩ := h n (by omega)
  have g : Library bodies (plain p) := by
    intro j hj
    rcases p.valid j hj with e|e|⟨u,hu,v,hv,e⟩|⟨u,hu,e⟩
    · exact .inl (.arithmetic (.inl e))
    · exact .inl (.arithmetic (.inr e))
    · exact .inr (.inl ⟨u,hu,v,hv,congrArg Formula.embed e⟩)
    · exact .inr (.inr (.inl ⟨u,hu,congrArg Formula.embed e⟩))
  have mem : p.len ∈ libraryCosts bodies n :=
    ⟨δ,plain p,g,hb,hs,hl,congrArg Formula.embed he,plain_cost p,hw⟩
  have w : ∃ c, c ∈ libraryCosts bodies n := ⟨_,mem⟩
  have v : p.len ≤ costOf p δ := (len_le p).trans (Nat.le_add_right _ _)
  exact ⟨Nat.find w,⟨Nat.find_spec w,fun _ e => Nat.find_min' w e⟩,
    library_lower hn (Nat.find_spec w),(Nat.find_min' w mem).trans (v.trans hc)⟩

end MetaGrowth.Hardy.PA.PredicateRule
