import MetaGrowth.FragmentBudget

/-! Every fixed fragment has finite, unbounded minimum tree costs.
A binary numeral gives an explicit fallback using pure logic alone. -/
namespace MetaGrowth.Hardy.PA.Fragment
open Fm CE

private theorem numeral (b n : ℕ) (h : n < 2^b) :
    ∃ t : Tm, (∀ i, ¬ t.occ i) ∧ (∀ ρ, t.eval ρ = n) ∧ t.size ≤ 6*b+1 := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at h
    exact ⟨.zero,by simp [Tm.occ],by simp [Tm.eval,show n = 0 by omega],le_rfl⟩
  | succ b ih =>
    rw [pow_succ] at h
    obtain ⟨t,u,v,w⟩ := ih (n/2) (by omega)
    let r : Tm := if n%2 = 0 then .zero else .one
    refine ⟨.add (.mul (.add .one .one) t) r,?_,?_,?_⟩
    · intro i
      unfold r
      split <;> simp [Tm.occ,u]
    · intro ρ
      unfold r
      split <;> simp only [Tm.eval,v] <;> omega
    · unfold r
      split <;> simp only [Tm.size] <;> omega

private def matrix (t : Tm) := eq (.var 0) t

/-- Ordered propositional derivation of existence, with one universal
instantiation and one equality reflexivity axiom. Lines 0--4 prove
R, lines 5--16 prove double negation elimination for A, and lines
17--28 derive ¬A from A → ¬Q and Q. -/
private def line (t : Tm) : ℕ → Fm :=
  let Q := eq t t
  let A := all (neg (matrix t))
  let B := neg A
  let D := neg B
  let R := imp B B
  let Z := imp (imp B D) (imp R A)
  fun i => match i with
    | 0 => imp B (imp R B)
    | 1 => imp B R
    | 2 => imp (imp B (imp R B)) (imp (imp B R) R)
    | 3 => imp (imp B R) R
    | 4 => R
    | 5 => Z
    | 6 => imp Z (imp D Z)
    | 7 => imp D Z
    | 8 => imp D (imp B D)
    | 9 => imp (imp D Z) (imp (imp D (imp B D)) (imp D (imp R A)))
    | 10 => imp (imp D (imp B D)) (imp D (imp R A))
    | 11 => imp D (imp R A)
    | 12 => imp R (imp D R)
    | 13 => imp D R
    | 14 => imp (imp D (imp R A)) (imp (imp D R) (imp D A))
    | 15 => imp (imp D R) (imp D A)
    | 16 => imp D A
    | 17 => imp A (neg Q)
    | 18 => imp (imp A (neg Q)) (imp D (imp A (neg Q)))
    | 19 => imp D (imp A (neg Q))
    | 20 => imp (imp D (imp A (neg Q))) (imp (imp D A) (imp D (neg Q)))
    | 21 => imp (imp D A) (imp D (neg Q))
    | 22 => imp D (neg Q)
    | 23 => Q
    | 24 => imp Q (imp D Q)
    | 25 => imp D Q
    | 26 => imp (imp D (neg Q)) (imp (imp D Q) B)
    | 27 => imp (imp D Q) B
    | 28 => B
    | _ => B

private def proof (l : ℕ) (t : Tm) (ht : ∀ i, ¬ t.occ i) : Proof (ax l) where
  L := 29
  line := line t
  valid := by
    have fix : t.subst (tcons t Tm.var) = t := by
      have iden (s : Tm) : s.subst Tm.var = s := by induction s <;> simp_all [Tm.subst]
      exact (Tm.subst_congr (σ' := Tm.var) t (fun i hi => (ht i hi).elim)).trans (iden t)
    intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact .inr (.inl (.a1 _ _))
    · exact .inr (.inl (.a1 _ _))
    · exact .inr (.inl (.a2 _ _ _))
    · exact .inr (.inr (.inl ⟨0,by decide,2,by decide,rfl⟩))
    · exact .inr (.inr (.inl ⟨1,by decide,3,by decide,rfl⟩))
    · exact .inr (.inl (.a3 _ _))
    · exact .inr (.inl (.a1 _ _))
    · exact .inr (.inr (.inl ⟨5,by decide,6,by decide,rfl⟩))
    · exact .inr (.inl (.a1 _ _))
    · exact .inr (.inl (.a2 _ _ _))
    · exact .inr (.inr (.inl ⟨7,by decide,9,by decide,rfl⟩))
    · exact .inr (.inr (.inl ⟨8,by decide,10,by decide,rfl⟩))
    · exact .inr (.inl (.a1 _ _))
    · exact .inr (.inr (.inl ⟨4,by decide,12,by decide,rfl⟩))
    · exact .inr (.inl (.a2 _ _ _))
    · exact .inr (.inr (.inl ⟨11,by decide,14,by decide,rfl⟩))
    · exact .inr (.inr (.inl ⟨13,by decide,15,by decide,rfl⟩))
    · have h := LogAx.a4 (neg (matrix t)) t
      simp only [matrix,inst,subst,Tm.subst,tcons,fix] at h
      exact .inr (.inl h)
    · exact .inr (.inl (.a1 _ _))
    · exact .inr (.inr (.inl ⟨17,by decide,18,by decide,rfl⟩))
    · exact .inr (.inl (.a2 _ _ _))
    · exact .inr (.inr (.inl ⟨19,by decide,20,by decide,rfl⟩))
    · exact .inr (.inr (.inl ⟨16,by decide,21,by decide,rfl⟩))
    · exact .inr (.inl (.e1 _))
    · exact .inr (.inl (.a1 _ _))
    · exact .inr (.inr (.inl ⟨23,by decide,24,by decide,rfl⟩))
    · exact .inr (.inl (.a3 _ _))
    · exact .inr (.inr (.inl ⟨22,by decide,26,by decide,rfl⟩))
    · exact .inr (.inr (.inl ⟨25,by decide,27,by decide,rfl⟩))
    · omega

private theorem short (l : ℕ) (t : Tm) (ht : ∀ i, ¬ t.occ i) :
    (proof l t ht).len ≤ 29 * (128*(t.size+1)) := by
  have b (i : ℕ) : (line t i).size ≤ 128*(t.size+1) := by
    unfold line
    split <;> simp only [matrix,size,Tm.size] <;> omega
  calc
    _ ≤ ∑ _i ∈ Finset.range 29, 128*(t.size+1) :=
      Finset.sum_le_sum fun i _ => b i
    _ = _ := by simp

theorem fixed_budget (l k n : ℕ) :
    ∃ c, IsLeast (treeCosts l k n) c ∧
      c ≤ 29 * (128 * (6*((F (tower k) n).log2+1)+2)) ∧
      F (tower k) n ≤ Fe0 (2*c+12) := by
  classical
  let z := F (tower k) n
  obtain ⟨t,u,v,w⟩ := numeral (z.log2+1) z Nat.lt_log2_self
  let p := proof l t u
  have a : p.len ∈ treeCosts l k n := by
    refine ⟨matrix t,p,⟨rfl,?_,by change 0 < 29; decide,rfl⟩,rfl,?_⟩
    · intro i e
      simpa [matrix,occ,Tm.occ,u,eq_comm] using e
    · intro m e
      change m = t.eval _ at e
      exact (e.trans (v _)).symm.le
  have ex : ∃ c, c ∈ treeCosts l k n := ⟨_,a⟩
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩,
    (Nat.find_min' ex a).trans ((short l t u).trans ?_),?_⟩
  · unfold z at w
    omega
  · obtain ⟨δ,q,⟨hb,_,hp,he⟩,e,h⟩ := Nat.find_spec ex
    obtain ⟨m,r,s⟩ := PA_upper (forget q) e.le hp δ hb he
    exact (h _ s).trans r

theorem fixed_unbounded (l k C : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ c ∈ treeCosts l k n, C < c := by
  refine ⟨Fe0 (2*C+12)+1,fun n hn c h => ?_⟩
  by_contra! bad
  obtain ⟨δ,p,⟨hb,_,hp,he⟩,rfl,v⟩ := h
  obtain ⟨m,r,s⟩ := PA_upper (forget p) bad hp δ hb he
  have e : n ≤ F (tower k) n := by rw [F_eq_H]; exact H_ge _ _
  exact (Nat.not_lt_of_ge (e.trans ((v _ s).trans r))) hn

end MetaGrowth.Hardy.PA.Fragment
