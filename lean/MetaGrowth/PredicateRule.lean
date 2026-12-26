import MetaGrowth.UpperReduction

/-! A Hilbert calculus with one unary predicate letter. Substitution may
refer to any earlier theorem, including one obtained by substitution.
A replacement may itself contain the letter. The cost counts the written
lines, without an extra charge for the replacement body. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Build Quadratic Compact
open Upper.Schematic.Formula

/-- Substitute the argument at slot 0, closing all auxiliary free slots
with zero. This allows every unary body, with no new parameters. -/
def args (t : Tm) := tcons t (tcons .zero (tcons .zero (fun _ => .zero)))

def replace (b : Formula) : Formula → Formula
  | .eq s t => .eq s t
  | .lt s t => .lt s t
  | .atom t => sub (args t) b
  | .neg a => .neg (replace b a)
  | .imp a c => .imp (replace b a) (replace b c)
  | .all a => .all (replace b a)
  | .ball t a => .ball t (replace b a)

def unary (a : Fm) : Pred2 :=
  ⟨a.subst (args (.var 0)),by
    intro v hv
    by_contra! bad
    refine occ_subst _ _ _ ?_ hv
    intro i
    match i with
    | 0 | 1 | 2 | _+3 => simp [args,tcons,Tm.occ,Ne.symm bad.1]⟩

theorem apply_unary (a : Fm) (t : Tm) : posAt (unary a) t = a.subst (args t) := by
  change (a.subst (args (.var 0))).subst (args t) = _
  rw [fc]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

theorem replace_ok (p : Pred2) (b a : Formula) :
    realize p (replace b a) = realize (unary (realize p b)) a := by
  induction a <;> simp only [replace,realize,realize_sub,apply_unary, *]

inductive Start : Formula → Prop
  | arithmetic {a : Fm} : PAax a ∨ LogAx a → Start (Formula.embed a)
  | inductionPA (a : Formula) : Start a.inductionAx
  | logical {a : Formula} : Logical a → Start a

theorem start_ok {a : Formula} (h : Start a) (p : Pred2) :
    PAax (realize p a) ∨ LogAx (realize p a) := by
  cases h with
  | arithmetic e => rwa [realize_embed]
  | inductionPA a => exact .inl (.inr ⟨_,realize_ind p a⟩)
  | logical e => exact .inr (logical_sub e p)

structure Lines where
  L : ℕ
  line : ℕ → Formula
  valid : ∀ j < L, Start (line j) ∨
    (∃ u < j, ∃ v < j, line v = imp (line u) (line j)) ∨
    (∃ u < j, line j = all (line u)) ∨
    (∃ u < j, ∃ b, line j = replace b (line u))

def plain (p : Book) : Lines where
  L := p.L
  line j := Formula.embed (p.line j)
  valid := by
    intro j hj
    rcases p.valid j hj with h | h | ⟨u,hu,v,hv,e⟩ | ⟨u,hu,e⟩
    · exact .inl (.arithmetic (.inl h))
    · exact .inl (.arithmetic (.inr h))
    · exact .inr (.inl ⟨u,hu,v,hv,by rw [e]; rfl⟩)
    · exact .inr (.inr (.inl ⟨u,hu,by rw [e]; rfl⟩))

/-- A syntactic simulation into ordered PA proofs, without a size claim. -/
theorem simulate (p : Lines) (j : ℕ) (hj : j < p.L) (r : Pred2) (q : Book) :
    ∃ z : Book, Keeps q z ∧ Seen z (realize r (p.line j)) := by
  induction j using Nat.strong_induction_on generalizing r q with
  | h j ih =>
    have emit {a : Fm} (w : Book) (k : Keeps q w) (v : Ready w a) :
        ∃ z : Book, Keeps q z ∧ Seen z a :=
      ⟨push w a v,fun _ h => push_keeps _ _ _ (k h),push_seen _ _ _⟩
    rcases p.valid j hj with h | ⟨u,hu,v,hv,e⟩ | ⟨u,hu,e⟩ | ⟨u,hu,b,e⟩
    · apply emit q (fun _ h => h)
      exact (start_ok h r).elim Ready.pa Ready.logic
    · obtain ⟨z,hz,w⟩ := ih u hu (hu.trans hj) r q
      obtain ⟨y,hy,k⟩ := ih v hv (hv.trans hj) r z
      rw [e,realize] at k
      exact emit y (fun _ h => hy (hz h)) (.mp (hy w) k)
    · rw [e,realize]
      obtain ⟨z,hz,w⟩ := ih u hu (hu.trans hj) r q
      exact emit z hz (.gen w)
    · rw [e,replace_ok]
      exact ih u hu (hu.trans hj) _ q

def seed : Pred2 := ⟨.eq .zero .zero,by simp [Slots,Fm.occ,Tm.occ]⟩

theorem conservative (a : Fm) :
    (∃ p : Lines, 0 < p.L ∧ p.line (p.L-1) = Formula.embed a) ↔ PAProves a := by
  constructor
  · rintro ⟨p,h,e⟩
    obtain ⟨z,_,w⟩ := simulate p (p.L-1) (by omega) seed empty
    rw [e,realize_embed] at w
    obtain ⟨q,l,k,_⟩ := finish w
    exact ⟨q,l,k⟩
  · rintro ⟨q,l,k⟩
    exact ⟨plain q,l,congrArg Formula.embed k⟩

def mass : Formula → ℕ
  | .eq s t | .lt s t => s.size + t.size + 1
  | .atom t => t.size + 1
  | .neg a | .all a => mass a + 1
  | .imp a b => mass a + mass b + 1
  | .ball t a => t.size + mass a + 2

theorem mass_embed (a : Fm) : mass (Formula.embed a) = a.size := by
  induction a <;> simp only [mass,Formula.embed,Fm.size, *]

theorem mass_pos (a : Formula) : 1 ≤ mass a := by
  cases a <;> simp [mass]

theorem mass_sub (a : Formula) (σ : ℕ → Tm) : mass a ≤ mass (sub σ a) := by
  induction a generalizing σ with
  | eq s t | lt s t =>
    have := Tm.size_subst_ge σ s
    have := Tm.size_subst_ge σ t
    simp only [mass,sub]; omega
  | atom t => exact Nat.succ_le_succ (Tm.size_subst_ge σ t)
  | neg a ih => exact Nat.succ_le_succ (ih _)
  | imp a b h k => exact Nat.succ_le_succ (Nat.add_le_add (h _) (k _))
  | all a ih => exact Nat.succ_le_succ (ih _)
  | ball t a ih => exact Nat.add_le_add_right (Nat.add_le_add (Tm.size_subst_ge _ t) (ih _)) _

/-- A vacuous substitution can be discarded. Otherwise the body is
paid for by at least one occurrence in the written conclusion. -/
theorem body_paid (b a : Formula) : replace b a = a ∨ mass b ≤ mass (replace b a) := by
  induction a with
  | eq | lt => exact .inl rfl
  | atom t => exact .inr (mass_sub b _)
  | neg a ih | all a ih | ball _ a ih =>
    rcases ih with h|h
    · left; simp only [replace,h]
    · right; simp only [replace,mass]; omega
  | imp a c h k =>
    rcases h with h|h <;> rcases k with k|k
    · left; simp only [replace,h,k]
    all_goals right; simp only [replace,mass]; omega

def total (p : Lines) (j : ℕ) := ∑ i ∈ Finset.range j, mass (p.line i)

theorem total_succ (p : Lines) (j : ℕ) :
    total p (j+1) = total p j + mass (p.line j) := Finset.sum_range_succ _ _

theorem total_mono (p : Lines) : Monotone (total p) := fun _ _ e =>
  Finset.sum_le_sum_of_subset (Finset.range_mono e)

theorem count_le (p : Lines) : p.L ≤ total p p.L := by
  simpa [total] using (Finset.sum_le_sum (s := Finset.range p.L)
    (fun i _ => mass_pos (p.line i)))

end MetaGrowth.Hardy.PA.PredicateRule
