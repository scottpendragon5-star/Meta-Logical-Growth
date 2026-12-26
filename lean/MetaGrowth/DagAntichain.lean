import MetaGrowth.DagOrder

/-!
# Incomparable growth envelopes and antichains

The countable example has executable caps. The larger family is indexed
by all binary sequences and can use the sequence as an oracle. The
non-comparisons persist for arbitrarily large budgets in either direction.
-/
namespace MetaGrowth.Hardy.PA.Dag.Inclusion
open Spectrum (Compare)

def Incomparable (F H : ℕ → ℕ) := ¬ Compare F H ∧ ¬ Compare H F

/-- A computable column, repeated at arbitrarily large indices. -/
def column (i : ℕ) : Code := repeatBits (fun j => decide (j = i))

def columnCap (i : ℕ) := limit (column i)

theorem column_rule (i : ℕ) : General.Rule (columnCap i) := rule _

theorem column_le (i j : ℕ) : Almost (column i) (column j) ↔ i = j := by
  rw [column,column,repeat_iff]
  simp

/-- One countable family works for every format, even with different
formats on the two sides. -/
theorem infinite_antichain (s t : Format) {i j : ℕ} (h : i ≠ j) :
    Incomparable (curve s (column i)) (curve t (column j)) := by
  rw [Incomparable,comparison,comparison,column_le,column_le]
  exact ⟨fun e => h e.1,fun e => h e.1.symm⟩

theorem incomparable_pair (s t : Format) :
    Incomparable (curve s (column 0)) (curve t (column 1)) :=
  infinite_antichain s t (by decide)

theorem structural_pair :
    Incomparable (General.G (columnCap 0)) (General.G (columnCap 1)) :=
  incomparable_pair .structural .structural

/-- Repeat the graph of a binary sequence. Inclusion between graphs
of total functions implies equality. -/
def graph (a : Code) : Code := repeatBits (fun i =>
  decide ((Nat.unpair i).2 = (a (Nat.unpair i).1).toNat))

theorem graph_le (a b : Code) : Almost (graph a) (graph b) ↔ a = b := by
  constructor
  · intro e
    rw [graph,graph,repeat_iff] at e
    funext i
    have u := e (Nat.pair i (a i).toNat)
    simp only [Nat.unpair_pair,decide_eq_true_eq] at u
    have r := u trivial
    cases h : a i <;> cases k : b i <;> simp [h,k] at r ⊢
  · rintro rfl; exact Almost.refl _

theorem continuum_antichain (s t : Format) {a b : Code} (h : a ≠ b) :
    Incomparable (curve s (graph a)) (curve t (graph b)) := by
  rw [Incomparable,comparison,comparison,graph_le,graph_le]
  exact ⟨fun e => h e.1,fun e => h e.1.symm⟩

/-- Package an indexed antichain in the quotient by affine equivalence. -/
theorem antichain_of {I : Type*} (F : I → ℕ → ℕ)
    (h : ∀ i j, i ≠ j → Incomparable (F i) (F j)) :
    Function.Injective (fun i => degree (F i)) ∧
    IsAntichain (· ≤ ·) (Set.range (fun i => degree (F i))) := by
  constructor
  · intro i j e
    by_contra ne
    exact (h i j ne).1 (degree_le.mp (le_of_eq e))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact fun e => (h i j (fun eq => ne (by rw [eq]))).1 (degree_le.mp e)

theorem countable_degrees (s : Format) :
    let F := fun i => degree (curve s (column i))
    Function.Injective F ∧ (Set.range F).Infinite ∧ IsAntichain (· ≤ ·) (Set.range F) := by
  obtain ⟨u,v⟩ := antichain_of (fun i => curve s (column i))
    (fun _ _ h => infinite_antichain s s h)
  exact ⟨u,Set.infinite_range_of_injective u,v⟩

theorem continuum_degrees (s : Format) :
    let F := fun a => degree (curve s (graph a))
    Function.Injective F ∧ IsAntichain (· ≤ ·) (Set.range F) :=
  antichain_of (fun a => curve s (graph a)) (fun _ _ h => continuum_antichain s s h)

theorem curve_mono (s : Format) (a : Code) : Monotone (curve s a) := by
  have mono (m : Bits.Mode) : Monotone (Bits.Adaptive.G m (rule a)) := by
    intro L M e
    have h := (Bits.Adaptive.limits_iff (m := m) (L := M) (rule a)).mp le_rfl
    exact (Bits.Adaptive.limits_iff (rule a)).mpr
      ⟨h.1,fun δ p t v u k => h.2 δ p t v u (k.trans e)⟩
  cases s with
  | structural => exact General.monotone _
  | relative => exact mono .relative
  | fixed => exact mono .fixed

theorem curve_unbounded (s : Format) (a : Code) (n : ℕ) : ∃ L, n ≤ curve s a L := by
  obtain ⟨c,d,h⟩ := (bridge s a).2
  obtain ⟨A,u⟩ := Bits.Adaptive.sufficient
  have v := u (mode s) (rule a) (Nat.succ_pos n) le_rfl
  have w : n+1 ≤ Fe0 (n+1) := by
    rw [Fe0,F_eq_H]; exact H_ge _ _
  exact ⟨_,(Nat.le_succ n).trans (w.trans (v.le.trans (h _)))⟩

theorem late_failure {s t : Format} {a b : Code}
    (h : ¬ Compare (curve s a) (curve t b)) (c d N : ℕ) :
    ∃ L ≥ N, curve t b (c*L+d) < curve s a L := by
  obtain ⟨z,hz⟩ := curve_unbounded t b (curve s a N)
  by_contra! bad
  apply h
  refine ⟨c,d+z,fun L => ?_⟩
  rcases le_total N L with e|e
  · exact (bad L e).trans (curve_mono _ _ (by omega))
  · exact ((curve_mono s a e).trans hz).trans (curve_mono _ _ (by omega))

theorem pair_crossings (s t : Format) (c d N : ℕ) :
    (∃ L ≥ N, curve t (column 1) (c*L+d) < curve s (column 0) L) ∧
    (∃ L ≥ N, curve s (column 0) (c*L+d) < curve t (column 1) L) :=
  ⟨late_failure (incomparable_pair s t).1 c d N,
   late_failure (incomparable_pair s t).2 c d N⟩

end MetaGrowth.Hardy.PA.Dag.Inclusion
