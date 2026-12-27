import MetaGrowth.PredicateNesting

/-! Exact height propagation. Each possible interpretation height is
a single base label plus the displacement of one actual segment. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic Quadratic Fm
open Upper.Schematic.Formula (realize)

variable {p : Lines} {j : ℕ}

def Reason.body : Reason p j → Formula
  | .subst _ _ b .. => b
  | _ => p.line j

theorem Reason.paid (r : Reason p j) : mass r.body ≤ mass (p.line j) := by
  cases r <;> simp only [body] <;> first | exact le_rfl | assumption

theorem Reason.increment {a z : ℕ} {r : Reason p j} (e : r.Edge a z) (hz : z ≠ 0) :
    z = offset r.body - 1 := by
  cases r with
  | subst => exact e.2.2
  | ax => exact False.elim e
  | _ => simp only [Edge] at e; omega

namespace Plan
variable (w : Plan p)

def entry (i : ℕ) := if hi : i < p.L then (w i hi).body else p.line i
def shift (i : ℕ) := offset (w.entry i) - 1

def labels (n : ℕ) : List ℕ :=
  0 :: (List.range n).flatMap fun i => tags 4 (p.line i) ++ tags 4 (w.entry i)

theorem cost (n : ℕ) (hn : n ≤ p.L) : (w.labels n).sum ≤ 16*total p n := by
  induction n with
  | zero => simp [labels]
  | succ n ih =>
    have f := ih (by omega)
    have a := tags_cost 4 (p.line n)
    have b := tags_cost 4 (w.entry n)
    have u : mass (w.entry n) ≤ mass (p.line n) := by
      rw [entry,dite_eq_left (show n < p.L from hn)]; exact Reason.paid _
    simp only [labels,List.sum_cons,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.sum_append,total_succ] at *
    omega

theorem included (hj : j < p.L) :
    tags 4 (p.line j) ⊆ w.labels p.L ∧ tags 4 (w j hj).body ⊆ w.labels p.L := by
  have e : w.entry j = (w j hj).body := dite_eq_left hj
  rw [← e]
  exact ⟨fun {_} h => List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,List.mem_append.mpr (.inl h)⟩),
    fun {_} h => List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,List.mem_append.mpr (.inr h)⟩)⟩

def depth (_ z : ℕ) := z

def Reached (S : List ℕ) (i : ℕ) (r : Pred2) :=
  (∃ x ∈ w.labels p.L, ∃ y, w.Segment depth i y ∧ ht r.val = x+y) ∧
  marks 4 r.val ⊆ S ∧
  ∃ e, Fits r e ∧ total p (i+1) + e ≤ total p p.L + 2

def ExactCover (S : List ℕ) :=
  ∀ i y, w.Segment depth i y → ∀ x ∈ w.labels p.L, ∀ z ∈ w.labels p.L, x+z+y ∈ S

variable {S : List ℕ} {r : Pred2}

theorem visible_at (cap : w.ExactCover S) (hj : j < p.L) (v : w.Reached S j r)
    (a : Formula) (ha : tags 4 a ⊆ w.labels p.L) : visible S 4 (realize r a) := by
  obtain ⟨x,hx,y,u,e⟩ := v.1
  apply tags_visible v.2.1 le_rfl
  intro i hi
  refine ⟨?_,?_⟩
  · simpa using cap j 0 (.start _ hj) i (ha hi) 0 List.mem_cons_self
  · rw [e,← Nat.add_assoc]
    exact cap j y u i (ha hi) x hx

theorem follow (cap : w.ExactCover S) (hj : j < p.L) (v : w.Reached S j r) :
    LocalStep p (w.Reached S) j r := by
  obtain ⟨x,hx,y,u,h⟩ := v.1
  obtain ⟨e,fit,pay⟩ := v.2.2
  have advance (a z : ℕ) (g : (w j hj).Edge a z) :
      w.Segment depth a (y+z) := .step hj g u
  have go (a : ℕ) (ha : a < j) (g : (w j hj).Edge a 0) : w.Reached S a r :=
    ⟨⟨x,hx,y,advance a 0 g,h⟩,v.2.1,e,fit,
      (Nat.add_le_add_right (total_mono p (show a+1 ≤ j+1 by omega)) _).trans pay⟩
  have b := (w.included hj).2
  generalize w j hj = reason at advance go b
  cases reason with
  | ax t => exact .inl t
  | mp a c ha hc eq =>
    exact .inr (.inl ⟨a,ha,c,hc,eq,go _ ha ⟨.inl rfl,rfl⟩,go _ hc ⟨.inr rfl,rfl⟩⟩)
  | gen a ha eq => exact .inr (.inr (.inl ⟨a,ha,eq,go _ ha ⟨rfl,rfl⟩⟩))
  | copy a ha eq => exact .inr (.inr (.inr ⟨a,ha,r,go _ ha ⟨rfl,rfl⟩,by rw [eq]⟩))
  | subst a ha q eq cost =>
    refine .inr (.inr (.inr ⟨a,ha,unary (realize r q),?_,by rw [eq,replace_ok]⟩))
    change tags 4 q ⊆ w.labels p.L at b
    refine ⟨?_,?_,_,transfer fit q,?_⟩
    · simp only [unary,ht_sub]
      have base : fixed q ∈ w.labels p.L := b List.mem_cons_self
      by_cases g : ht (realize r q) = fixed q
      · exact ⟨_,base,0,.start _ (ha.trans hj),g⟩
      rw [height_formula] at g ⊢
      split at g
      · contradiction
      · rename_i ne
        rw [ite_eq_right ne]
        exact ⟨_,hx,_,advance a (offset q - 1) ⟨rfl,ne,rfl⟩,by omega⟩
    · simp only [unary,marks_sub]
      exact marked (w.visible_at cap hj v q b)
    · rw [total_succ] at pay
      have := total_mono p (show a+1 ≤ j from ha)
      omega

theorem exact_witness {A : Finset ℕ} (cap : w.ExactCover A.toList)
    {δ : Fm} (hb : δ.isB) (hl : 0 < p.L)
    (he : p.line (p.L-1) = Formula.embed (exs δ)) {n : ℕ}
    (rank : 2*A.card+16 ≤ n) (num : total p p.L + 7 ≤ 2^n) :
    ∃ z < Fe0 n, sat δ (scons z (fun _ => 0)) := by
  let S := (A ∪ Finset.range 7).toList
  have co : w.ExactCover S := fun i y u x hx z hz =>
    Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_toList.mp (cap i y u x hx z hz)))
  refine local_witness (R := w.Reached S) ?_ (fun _ hi _ v => w.follow co hi v)
    (fun i hi _ v => w.visible_at co hi v _ (w.included hi).1) ?_ hb hl he rank num
  · intro i hi
    exact ⟨⟨0,List.mem_cons_self,0,.start _ hi,rfl⟩,by simp [seed,marks],
      2,by constructor <;> decide,Nat.add_le_add_right (total_mono p (show i+1 ≤ p.L from hi)) _⟩
  · intro i hi t v
    obtain ⟨e,f,g⟩ := v.2.2
    rw [total_succ] at g
    exact (expand f _).1.trans (Nat.pow_le_pow_right (by decide) (by omega))

end Plan
end MetaGrowth.Hardy.PA.PredicateRule
