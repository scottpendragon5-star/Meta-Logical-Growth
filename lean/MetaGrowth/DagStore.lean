import MetaGrowth.DagSteps

/-!
# Materializing the residual cost in a reverse topological table

Each entry contributes one vertex plus the binary length of a variable
label, if any. The factor two allows a separate tag even for variable 0.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Node Fm Build

def label : Node → ℕ
  | term (.var i) => i.log2 + 1
  | _ => 0

def volume (s : List Node) := s.length + (s.map label).sum

def structural (s : List Node) (p : Book) := volume s + p.L

theorem cost_le (s : List Node) (p : Book) : cost s p ≤ structural s p := by
  unfold cost structural volume
  omega

theorem volume_cons (a : Node) (s : List Node) :
    volume (a :: s) = volume s + (label a + 1) := by
  simp only [volume,List.length_cons,List.map_cons,List.sum_cons]
  omega

theorem tree_term (s : List Node) (t : Tm) : tcst s t ≤ tw t := by
  induction t <;> rw [tcst,tw] <;> split <;> omega

theorem tree_formula (s : List Node) (a : Fm) : fcst s a ≤ wt a := by
  induction a with
  | eq t u | lt t u =>
    have := tree_term s t
    have := tree_term s u
    rw [fcst,wt]; split <;> omega
  | ball t a ih =>
    have := tree_term s t
    rw [fcst,wt]; split <;> omega
  | _ => rw [fcst,wt]; split <;> omega

/-- The same upper bound works after extending the initial table. -/
def Store (s : List Node) (a : Node) (k : ℕ) :=
  ∀ t : List Node, s ⊆ t → Valid t →
    ∃ u : List Node, t ⊆ u ∧ Valid u ∧ a ∈ u ∧ volume u ≤ volume t + 2*k

variable {s : List Node} {a b c : Node} {j k : ℕ}

theorem Store.hit (h : a ∈ s) : Store s a k :=
  fun t ht v => ⟨t,fun _ e => e,v,ht h,Nat.le_add_right _ _⟩

theorem Store.atom (h : ∀ t, HasChildren t a) (e : label a + 1 ≤ 2*k) :
    Store s a k := by
  intro t _ hv
  exact ⟨a :: t,List.subset_cons_of_subset a (by exact fun _ hi => hi),
    ⟨h _,hv⟩,List.mem_cons_self,by rw [volume_cons]; omega⟩

theorem Store.unary (ha : Store s a j) (h : ∀ t, a ∈ t → HasChildren t b)
    (e : label b = 0) : Store s b (j+1) := by
  intro t ht hv
  obtain ⟨u,hu,vu,au,eu⟩ := ha t ht hv
  exact ⟨b :: u,fun _ i => List.mem_cons_of_mem _ (hu i),
    ⟨h u au,vu⟩,List.mem_cons_self,by rw [volume_cons,e]; omega⟩

theorem Store.binary (ha : Store s a j) (hb : Store s b k)
    (h : ∀ t, a ∈ t → b ∈ t → HasChildren t c) (e : label c = 0)
    {n : ℕ} (hn : j+k+1 ≤ n) : Store s c n := by
  intro t ht hv
  obtain ⟨u,hu,vu,au,eu⟩ := ha t ht hv
  obtain ⟨v,hw,vw,bv,ev⟩ := hb u (fun _ i => hu (ht i)) vu
  exact ⟨c :: v,fun _ i => List.mem_cons_of_mem _ (hw (hu i)),
    ⟨h v (hw au) bv,vw⟩,List.mem_cons_self,by rw [volume_cons,e]; omega⟩

theorem store_term (s : List Node) (t : Tm) : Store s (term t) (tcst s t) := by
  induction t with
  | zero | one =>
    rw [tcst]; split
    · exact .hit (by assumption)
    · exact .atom (fun _ => trivial) (by decide)
  | var i =>
    rw [tcst]; split
    · exact .hit (by assumption)
    · exact .atom (fun _ => trivial) (by rw [label]; have := Nat.log2_le_self i; omega)
  | add t u a b | mul t u a b =>
    rw [tcst]; split
    · exact .hit (by assumption)
    · exact a.binary b (by intro _ x y; exact ⟨x,y⟩) (by rfl) le_rfl

theorem store_formula (s : List Node) (a : Fm) : Store s (formula a) (fcst s a) := by
  induction a with
  | eq t u | lt t u =>
    rw [fcst]; split
    · exact .hit (by assumption)
    · exact (store_term s t).binary (store_term s u) (by intro _ x y; exact ⟨x,y⟩) (by rfl) le_rfl
  | neg a h | all a h =>
    rw [fcst]; split
    · exact .hit (by assumption)
    · exact h.unary (fun _ x => x) rfl
  | imp a b h k =>
    rw [fcst]; split
    · exact .hit (by assumption)
    · exact h.binary k (by intro _ x y; exact ⟨x,y⟩) (by rfl) le_rfl
  | ball t a h =>
    rw [fcst]; split
    · exact .hit (by assumption)
    · exact (store_term s t).binary h (by intro _ x y; exact ⟨x,y⟩) (by rfl) (by omega)

noncomputable def charge (s : List Node) (p : Book) :=
  ∑ j ∈ Finset.range p.L, (fcst s (p.line j) + 1)

theorem materialize {s : List Node} (vs : Valid s) (p : Book) :
    ∃ u, Covers u p ∧ structural u p ≤ volume s + 2 * charge s p := by
  have aux (m : ℕ) : ∃ u, s ⊆ u ∧ Valid u ∧ (∀ j < m, formula (p.line j) ∈ u) ∧
      volume u + m ≤ volume s + 2 * ∑ j ∈ Finset.range m, (fcst s (p.line j) + 1) := by
    induction m with
    | zero => exact ⟨s,fun _ e => e,vs,by simp,by simp⟩
    | succ m ih =>
      obtain ⟨t,ht,vt,h,e⟩ := ih
      obtain ⟨u,hu,vu,hm,f⟩ := store_formula s (p.line m) t ht vt
      refine ⟨u,fun _ i => hu (ht i),vu,?_,?_⟩
      · intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj
        · exact hm
        · exact hu (h _ hj)
      · rw [Finset.sum_range_succ]; omega
  obtain ⟨u,_,v,h,e⟩ := aux p.L
  exact ⟨u,⟨v,h⟩,e⟩

end MetaGrowth.Hardy.PA.Dag
