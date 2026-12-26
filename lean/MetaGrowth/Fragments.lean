import MetaGrowth.TowerControl
import MetaGrowth.QuadraticBudget
import MetaGrowth.DagBudget

/-! Induction fragments of the Paper III Hilbert calculus.
We use a polarity-sensitive, bounded-quantifier-closed syntax for
the arithmetical hierarchy. Only induction instances are restricted. -/
namespace MetaGrowth.Hardy.PA.Fragment
open Fm Quadratic Build CE

/-- true requests a Sigma prefix and false a Pi prefix. A universal
quantifier continues a Pi block, or requires a new outer block in a
Sigma presentation. Antecedents and negations reverse polarity. -/
def blocks : Fm → Bool → ℕ
  | .eq _ _, _ | .lt _ _, _ => 0
  | .neg a, s => blocks a (!s)
  | .imp a b, s => max (blocks a (!s)) (blocks b s)
  | .ball _ a, s => blocks a s
  | .all a, s => max 1 (blocks a false) + s.toNat

def Sigma (k : ℕ) (a : Fm) := blocks a true ≤ k

theorem level_zero (a : Fm) (s : Bool) : blocks a s = 0 ↔ a.isB = true := by
  induction a generalizing s with
  | all a _ => simp [blocks,isB]
  | imp a b i j =>
    simp only [blocks,isB,Bool.and_eq_true,← i (!s),← j s]
    omega
  | neg a ih => exact ih (!s)
  | ball _ a ih => exact ih s
  | _ => simp [blocks,isB]

theorem bounded_iff (a : Fm) : Sigma 0 a ↔ a.isB = true := by
  simpa [Sigma] using level_zero a true

theorem blocks_sub (a : Fm) (σ : ℕ → Tm) (s : Bool) :
    blocks (a.subst σ) s = blocks a s := by
  induction a generalizing s σ <;> simp only [subst,blocks, *]

theorem blocks_rank (a : Fm) (s : Bool) : blocks a s ≤ 2*rank a := by
  induction a generalizing s with
  | eq | lt => exact Nat.zero_le _
  | neg a ih => exact ih _
  | imp a b h g =>
    have := h (!s)
    have := g s
    simp only [blocks,rank]; omega
  | all a h =>
    have := h false
    cases s <;> simp [blocks,rank] <;> omega
  | ball _ a h =>
    rw [blocks,rank]
    split
    · rw [(level_zero _ _).mpr (by assumption)]
    · have := h s; omega

def ax (k : ℕ) (a : Fm) :=
  a ∈ PAbasic ∨ ∃ b, Sigma k b ∧ a = ind b

theorem ax_mono {j k : ℕ} (h : j ≤ k) {a : Fm} (v : ax j a) : ax k a := by
  rcases v with e|⟨b,u,rfl⟩
  · exact .inl e
  · exact .inr ⟨b,Nat.le_trans u h,rfl⟩

theorem included {k : ℕ} {a : Fm} (h : ax k a) : PAax a := by
  rcases h with e|⟨b,_,rfl⟩
  · exact .inl e
  · exact .inr ⟨b,rfl⟩

def forget {k : ℕ} (p : Proof (ax k)) : Book where
  L := p.L
  line := p.line
  valid i hi := (p.valid i hi).imp_left included

def restrictBook {k : ℕ} (p : Book) (h : ∀ i < p.L, 2*rank (p.line i) ≤ k) :
    Proof (ax k) where
  L := p.L
  line := p.line
  valid := by
    intro i hi
    apply (p.valid i hi).imp_left
    rintro (e|⟨b,e⟩)
    · exact Or.inl e
    · refine Or.inr ⟨b,?_,e⟩
      have w := h i hi
      rw [e] at w
      simp only [ind,rank] at w
      exact (blocks_rank b true).trans (by omega)

/-- Trimming never introduces a new free variable. If it did, changing
just that slot to a larger term would contradict commutation with trim. -/
theorem trim_scope (S : List ℕ) (a : Fm) (v : ℕ) (hv : (trim S a).occ v) : a.occ v := by
  by_contra h
  let t := Upper.num (trim S a).size
  let σ := fun i => if i = v then t else Tm.var i
  have e : a.subst σ = a.subst Tm.var := by
    apply Fm.subst_congr
    intro i hi
    exact ite_eq_right (show i ≠ v from fun w => h (w ▸ hi))
  have u := Fm.size_subst_occ _ σ hv
  rw [ts,e,← ts,ren_size _ _ (fun _ => rfl)] at u
  have z (n : ℕ) : n < (Upper.num n).size := by
    induction n <;> simp only [Upper.num,Tm.size] <;> omega
  exact (z _).not_ge (by simpa only [σ,ite_true] using u)

/-- A quadratic size bound gives a linear induction level. -/
theorem trim_rank (p : Book) (r : ℕ) (h : 32*p.len+168 < (r+1)*(r+1)) (i : ℕ) :
    rank ((trimmed p).line i) ≤ r := by
  change rank (trim (depths p) (p.line i)) ≤ r
  have w := rank_square (depths p) (p.line i)
  have := cost_depths p
  by_contra! bad
  change r+1 ≤ _ at bad
  have := Nat.mul_le_mul bad bad
  omega

theorem compress (p : Book) (δ : Fm) (hb : δ.isB) (hs : ∀ i, δ.occ i → i = 0)
    (hl : 0 < p.L) (he : p.line (p.L-1) = exs δ)
    {r k : ℕ} (h : 32*p.len+168 < (r+1)*(r+1)) (hk : 2*r ≤ k) :
    ∃ (q : Proof (ax k)) (θ : Fm), θ.isB ∧ (∀ i, θ.occ i → i = 0) ∧
      0 < q.L ∧ q.line (q.L-1) = exs θ ∧ q.len ≤ 4*p.len ∧
      ∀ ρ, sat θ ρ ↔ sat δ ρ := by
  have v := vis p (p.L-1) (by omega)
  rw [he] at v
  obtain ⟨e,u,w⟩ := end_ok _ δ v hb
  let q := restrictBook (k := k) (trimmed p)
    (fun i _ => (Nat.mul_le_mul_left 2 (trim_rank p r h i)).trans hk)
  refine ⟨q,_,u,fun i a => hs i (trim_scope _ _ _ a),hl,?_,len_trim p,w⟩
  change trim (depths p) (p.line (p.L-1)) = _
  rw [he,e]

end MetaGrowth.Hardy.PA.Fragment
