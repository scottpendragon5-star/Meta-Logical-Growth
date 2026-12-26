import MetaGrowth.FragmentSubstitution

/-! A bounded library in a fixed induction fragment. The same choice of
justification at each line must satisfy both restrictions. -/
namespace MetaGrowth.Hardy.PA.Fragment
open Fm Upper Upper.Schematic PredicateRule
open Upper.Schematic.Formula (realize realize_embed)

def alternation : ℕ → Fm
  | 0 => eq (.var 0) (.var 0)
  | i+1 => all (neg (alternation i))

/-- Counting a predicate atom as bounded before arbitrary instantiation
does not bound the syntactic complexity of the resulting induction body. -/
theorem level_obstruction (k : ℕ) :
    ∃ b : Fm, let P := Formula.atom (.var 0)
              Sigma 0 (realize seed P) ∧
              ¬ Sigma k (realize seed (replace (Formula.embed b) P)) ∧
              realize seed (replace (Formula.embed b) P.inductionAx) =
                ind (realize seed (replace (Formula.embed b) P)) := by
  have v (i : ℕ) : i ≤ blocks (alternation i) true := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => simp [alternation,blocks]; omega
  refine ⟨alternation (k+1),show 0 ≤ (0:ℕ) from le_rfl,?_,?_⟩
  · simp only [Sigma,replace_ok,realize_embed,realize,apply_unary,blocks_sub]
    exact Nat.not_le_of_lt (v (k+1))
  · rw [replace_ok,replace_ok,Formula.realize_ind]

def Regulated (k : ℕ) (bodies : List Fm) (p : Lines) : Prop :=
  ∀ j < p.L, Initial k (p.line j) ∨
    (∃ u < j, ∃ v < j, p.line v = Formula.imp (p.line u) (p.line j)) ∨
    (∃ u < j, p.line j = Formula.all (p.line u)) ∨
    (∃ u < j, ∃ b ∈ bodies, b.isB ∧ p.line j = replace (Formula.embed b) (p.line u))

variable {l : ℕ} {bs : List Fm} {p : Lines}

theorem Regulated.guarded (h : Regulated l bs p) : Guarded l p := by
  intro j hj
  rcases h j hj with u|u|u|⟨i,hi,b,_,hb,e⟩
  · exact .inl u
  · exact .inr (.inl u)
  · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr ⟨i,hi,_,by rw [realize_embed]; exact hb,e⟩))

theorem Regulated.library (h : Regulated l bs p) : Library bs p := by
  intro j hj
  rcases h j hj with u|u|u|⟨i,hi,b,v,_,e⟩
  · left
    generalize p.line j = a at u ⊢
    cases u with
    | arithmetic h => exact .arithmetic (h.imp_left included)
    | inductionPA a _ => exact .inductionPA a
    | logical h => exact .logical h
  · exact .inr (.inl u)
  · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr ⟨i,hi,b,v,e⟩))

def prices (l : ℕ) (bs : List Fm) (k n : ℕ) : Set ℕ := {c | ∃ (δ : Fm) (p : Lines),
    Regulated l bs p ∧ δ.isB ∧ (∀ i, δ.occ i → i = 0) ∧ 0 < p.L ∧
    p.line (p.L-1) = Formula.embed (exs δ) ∧ total p p.L = c ∧ Large k n δ}

theorem ordinary_subset (l k n : ℕ) (bs : List Fm) : treeCosts l k n ⊆ prices l bs k n := by
  rintro c ⟨δ,q,⟨hb,hs,hp,he⟩,rfl,hw⟩
  refine ⟨δ,plain (forget q),?_,hb,hs,hp,congrArg Formula.embed he,plain_cost _,hw⟩
  intro j hj
  rcases q.valid j hj with e|e|⟨u,hu,v,hv,e⟩|⟨u,hu,e⟩
  · exact .inl (.arithmetic (.inl e))
  · exact .inl (.arithmetic (.inr e))
  · exact .inr (.inl ⟨u,hu,v,hv,congrArg Formula.embed e⟩)
  · exact .inr (.inr (.inl ⟨u,hu,congrArg Formula.embed e⟩))

theorem regulated_budget :
    ∃ B A : ℕ, ∀ (bs : List Fm) (j n l : ℕ), 32 ≤ j → j ≤ n → n ≤ 2^(j+1) → B*j ≤ l →
      ∃ c, IsLeast (prices l bs (j+1) n) c ∧
        j*j < 128*(c*weight (contexts bs)) ∧ c ≤ A*j*j := by
  classical
  obtain ⟨B,A,v⟩ := tree_family
  refine ⟨B,A,fun bs j n l hj hn h hl => ?_⟩
  obtain ⟨c,u,w⟩ := v j n l (by omega) h hl
  have ex : ∃ y, y ∈ prices l bs (j+1) n := ⟨c,ordinary_subset _ _ _ bs u⟩
  refine ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ e => Nat.find_min' ex e⟩,
    library_lower hj ?_,(Nat.find_min' ex (ordinary_subset _ _ _ _ u)).trans w⟩
  obtain ⟨δ,q,g,hb,hs,hp,he,ec,hw⟩ := Nat.find_spec ex
  exact ⟨δ,q,g.library,hb,hs,hp,he,ec,fun z hz => (diagonal_le hn).trans (hw z hz)⟩

end MetaGrowth.Hardy.PA.Fragment
