import MetaGrowth.DagBudget

/-!
# Sharing across at most b proof lines

Membership in a view alone allows different copies of an equal operand.
Require one common choice for every line using a given parent. Vertices
are numbered from the tail as in Dag.view. Each batch of at most b lines
gets its own copy of the original table, preserving the PA proof verbatim.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Node Build
open scoped Classical

abbrev Usage := ℕ → ℕ → Bool

noncomputable def allowed (u : Usage) (i k : ℕ) : Bool :=
  decide (∀ j, u j i = true → u j k = true)

def Coherent (u : Usage) : List Node → Prop
  | [] => True
  | a :: s => HasChildren (view (allowed u s.length) s) a ∧ Coherent u s

def Shared (s : List Node) (p : Book) (b : ℕ) : Prop :=
  Covers s p ∧ ∃ u, BoundedUse s p b u ∧ Coherent u s

theorem children_mono {s t : List Node} (h : s ⊆ t) {a : Node}
    (e : HasChildren s a) : HasChildren t a := by
  cases a with
  | term t =>
    cases t with
    | zero | one | var => trivial
    | add | mul => exact ⟨h e.1,h e.2⟩
  | formula f =>
    cases f with
    | neg | all => exact h e
    | _ => exact ⟨h e.1,h e.2⟩

theorem valid_append {s t : List Node} (h : Valid s) (k : Valid t) : Valid (s ++ t) := by
  induction s with
  | nil => exact k
  | cons a s ih =>
    exact ⟨children_mono (fun _ m => List.mem_append_left t m) h.1,ih h.2⟩

theorem uniform_view (s t : List Node) (f : ℕ → Bool) (q : Bool)
    (h : ∀ i, t.length ≤ i → i < t.length + s.length → f i = q) :
    view f (s ++ t) = if q then s ++ view f t else view f t := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.length_cons] at h
    have e := ih (fun i l r => h i l (by omega))
    rw [List.cons_append,view,List.length_append,h _ (by omega) (by omega),e]
    cases q <;> simp

theorem coherent_append {s t : List Node} {u : Usage} (v : Valid s) (h : Coherent u t)
    (same : ∀ i k, t.length ≤ i → i < t.length + s.length →
      t.length ≤ k → k < t.length + s.length → ∀ j, u j i = u j k) :
    Coherent u (s ++ t) := by
  induction s with
  | nil => exact h
  | cons a s ih =>
    simp only [List.length_cons] at same
    refine ⟨children_mono ?_ v.1,ih v.2 (fun i k l r m n =>
      same i k l (by omega) m (by omega))⟩
    have e : ∀ k, t.length ≤ k → k < t.length+s.length →
        allowed u (s ++ t).length k = true := by
      intro k l r
      rw [allowed,decide_eq_true_eq,List.length_append]
      intro j hj
      exact (same _ k (by omega) (by omega) l (by omega) j).symm.trans hj
    change s ⊆ view (allowed u (s ++ t).length) (s ++ t)
    rw [uniform_view s t _ true e]
    exact fun _ m => List.mem_append_left _ m

def copies (s : List Node) : ℕ → List Node
  | 0 => []
  | n+1 => s ++ copies s n

theorem copies_length (s : List Node) (n : ℕ) : (copies s n).length = n*s.length := by
  induction n <;> simp [copies, *,Nat.succ_mul,Nat.add_comm]

theorem copies_volume (s : List Node) (n : ℕ) : volume (copies s n) = n*volume s := by
  induction n with
  | zero => simp [copies,volume]
  | succ n ih =>
    rw [copies,Nat.succ_mul,← ih]
    simp only [volume,List.length_append,List.map_append,List.sum_append]
    omega

def batches (b w : ℕ) : Usage := fun j i => decide (j/b = i/w)


theorem batch_index {s : List Node} {i n : ℕ}
    (l : (copies s n).length ≤ i) (r : i < (copies s n).length + s.length) :
    i / s.length = n := by
  rw [copies_length] at l r
  exact Nat.div_eq_of_lt_le l (by rw [Nat.succ_mul]; exact r)

theorem copies_ok {s : List Node} (v : Valid s) (b n : ℕ) :
    Valid (copies s n) ∧ Coherent (batches b s.length) (copies s n) := by
  induction n with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    refine ⟨valid_append v ih.1,coherent_append v ih.2 ?_⟩
    intro i k l r m p j
    rw [batches,batches,batch_index l r,batch_index m p]

theorem batch_view (s : List Node) (b n j : ℕ) :
    view (batches b s.length j) (copies s n) = if j/b < n then s else [] := by
  induction n with
  | zero => simp [copies,view]
  | succ n ih =>
    rw [copies,uniform_view _ _ _ (decide (j/b = n)) (by
      intro i l r
      rw [batches,batch_index l r]),ih]
    simp only [decide_eq_true_eq]
    split_ifs <;> simp_all only [List.append_nil] <;> omega

theorem batch_count (b w L i : ℕ) (hb : 1 ≤ b) :
    (∑ j ∈ Finset.range L, if batches b w j i then 1 else 0 : ℕ) ≤ b := by
  suffices (∑ j ∈ Finset.range L, if batches b w j i then 1 else 0 : ℕ) ≤
      min b (L - (i/w)*b) by omega
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    split
    · rename_i e
      have h : L / b = i / w := of_decide_eq_true e
      have lo := Nat.div_mul_le_self L b
      have hi := Nat.lt_mul_div_succ L hb
      rw [h] at lo
      rw [Nat.mul_comm, h, Nat.succ_mul] at hi
      omega
    · omega

theorem batch_shared {s : List Node} {p : Book} (h : Covers s p)
    (b : ℕ) (hb : 1 ≤ b) :
    Shared (copies s (p.L/b+1)) p b := by
  let t := copies s (p.L/b+1)
  let u := batches b s.length
  have m (j : ℕ) (hj : j < p.L) : view (u j) t = s := by
    rw [batch_view,ite_eq_left (Nat.lt_succ_of_le (Nat.div_le_div_right hj.le))]
  have ok := copies_ok h.1 b (p.L/b+1)
  refine ⟨⟨ok.1,?_⟩,u,⟨?_,fun i _ => batch_count b _ _ i hb⟩,ok.2⟩
  · intro j hj
    rw [copies]
    exact List.mem_append_left _ (h.2 j hj)
  · intro j hj
    rw [m j hj]
    exact ⟨h.1,h.2 j hj⟩

end MetaGrowth.Hardy.PA.Dag
