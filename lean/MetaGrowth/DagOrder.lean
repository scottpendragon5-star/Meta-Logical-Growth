import MetaGrowth.DagInclusion

/-! Actual order embeddings of the quotient by finite differences.
The target identifies functions under mutual affine domination. -/
namespace MetaGrowth.Hardy.PA.Dag.Inclusion
open Spectrum (Compare)
noncomputable section

def characteristic (s : Set ℕ) : Code := by
  classical
  exact fun i => decide (i ∈ s)

@[simp] theorem characteristic_true {s : Set ℕ} {i : ℕ} :
    characteristic s i = true ↔ i ∈ s := by
  classical
  simp [characteristic]

theorem finite_difference (s t : Set ℕ) :
    Almost (characteristic s) (characteristic t) ↔ (s \ t).Finite := by
  classical
  constructor
  · rintro ⟨N,v⟩
    apply (Finset.range N).finite_toSet.subset
    intro i hi
    apply Finset.mem_range.mpr
    exact lt_of_not_ge fun e => hi.2 (characteristic_true.mp
      (v i e (characteristic_true.mpr hi.1)))
  · intro h
    refine ⟨h.toFinset.sup id + 1,fun i hi e => characteristic_true.mpr ?_⟩
    by_contra bad
    have u : i ∈ h.toFinset := h.mem_toFinset.mpr ⟨characteristic_true.mp e,bad⟩
    exact (Nat.not_lt_of_ge (Finset.le_sup (f := id) u)) hi

/-- Representatives before passing to P(ℕ)/Fin. -/
structure SubsetRep where
  points : Set ℕ

instance : Preorder SubsetRep where
  le a b := (a.points \ b.points).Finite
  le_refl a := (finite_difference _ _).mp (Almost.refl _)
  le_trans a b c h g := (finite_difference _ _).mp
    (((finite_difference _ _).mpr h).trans ((finite_difference _ _).mpr g))

structure GrowthRep where
  fn : ℕ → ℕ

instance : Preorder GrowthRep where
  le a b := Compare a.fn b.fn
  le_refl a := compare_refl _
  le_trans a b c h g := Compare.trans h g

abbrev ModFin := Antisymmetrization SubsetRep (· ≤ ·)
abbrev Degree := Antisymmetrization GrowthRep (· ≤ ·)

def setClass (s : Set ℕ) : ModFin := toAntisymmetrization (· ≤ ·) ⟨s⟩
def degree (f : ℕ → ℕ) : Degree := toAntisymmetrization (· ≤ ·) ⟨f⟩

theorem class_le {s t : Set ℕ} : setClass s ≤ setClass t ↔ (s \ t).Finite := Iff.rfl

theorem class_eq {s t : Set ℕ} :
    setClass s = setClass t ↔ (s \ t).Finite ∧ (t \ s).Finite := by
  rw [le_antisymm_iff,class_le,class_le]

theorem degree_le {f g : ℕ → ℕ} : degree f ≤ degree g ↔ Compare f g := Iff.rfl

theorem degree_eq {f g : ℕ → ℕ} :
    degree f = degree g ↔ Compare f g ∧ Compare g f := by
  rw [le_antisymm_iff,degree_le,degree_le]

def codeOf (x : ModFin) := characteristic (ofAntisymmetrization (· ≤ ·) x).points

theorem code_le (x y : ModFin) : Almost (codeOf x) (codeOf y) ↔ x ≤ y := by
  unfold codeOf
  rw [finite_difference]
  exact ofAntisymmetrization_le_ofAntisymmetrization_iff (a := x) (b := y)

def realization (s : Format) (x : ModFin) := degree (curve s (codeOf x))

theorem realization_le (s t : Format) (x y : ModFin) :
    realization s x ≤ realization t y ↔ x ≤ y ∧ rankMode (mode s) ≤ rankMode (mode t) := by
  rw [realization,realization,degree_le,comparison,code_le]

/-- The representative chosen by the quotient does not affect the growth degree. -/
theorem realization_class (s : Format) (A : Set ℕ) :
    realization s (setClass A) = degree (curve s (characteristic A)) := by
  have h : setClass (ofAntisymmetrization (· ≤ ·) (setClass A)).points = setClass A :=
    toAntisymmetrization_ofAntisymmetrization _ _
  obtain ⟨u,v⟩ := class_eq.mp h
  rw [realization,degree_eq,inclusion_iff,inclusion_iff]
  exact ⟨(finite_difference _ _).mpr u,(finite_difference _ _).mpr v⟩

/-- Each of the three actual envelope models realizes the full quotient order. -/
def modFinEmbedding (s : Format) : ModFin ↪o Degree :=
  OrderEmbedding.ofMapLEIff (realization s) fun x y => by
    rw [realization_le,and_iff_left le_rfl]

def side (x : Bool) := if x then Format.relative else Format.fixed

@[simp] theorem side_rank (x : Bool) : rankMode (mode (side x)) = x := by
  cases x <;> rfl

/-- Both layers at once, ordered by the product order. Here false is
fixed width and true is relative (equivalently structural). -/
def productEmbedding : (ModFin × Bool) ↪o Degree :=
  OrderEmbedding.ofMapLEIff (fun x => realization (side x.2) x.1) fun x y => by
    rw [realization_le,side_rank,side_rank,Prod.le_def]

theorem product_class (s : Set ℕ) (u : Bool) :
    productEmbedding (setClass s,u) = degree (curve (side u) (characteristic s)) :=
  realization_class _ _

/-- Repeat a bit on an infinite column. Almost inclusion of repeated
sets is ordinary inclusion of the original sets. -/
def repeatBits (a : Code) : Code := fun i => a (Nat.unpair i).1

theorem repeat_iff (a b : Code) :
    Almost (repeatBits a) (repeatBits b) ↔ ∀ i, a i = true → b i = true := by
  constructor
  · rintro ⟨N,h⟩ i
    simpa only [repeatBits,Nat.unpair_pair] using h _ (Nat.right_le_pair i N)
  · exact fun h => ⟨0,fun i _ => h (Nat.unpair i).1⟩

theorem repeated_comparison (s : Format) (A B : Set ℕ) :
    Compare (curve s (repeatBits (characteristic A))) (curve s (repeatBits (characteristic B))) ↔
      A ⊆ B := by
  rw [inclusion_iff,repeat_iff]
  simp only [characteristic_true,Set.subset_def]

def powersetEmbedding (s : Format) : Set ℕ ↪o Degree :=
  OrderEmbedding.ofMapLEIff (fun A => degree (curve s (repeatBits (characteristic A))))
    (fun A B => (repeated_comparison s A B))

/-- Encode the principal lower set. This uses no effectiveness assumption. -/
def downSet {P : Type*} [PartialOrder P] (label : P → ℕ) (x : P) : Set ℕ :=
  {i | ∃ y, y ≤ x ∧ label y = i}

theorem downSet_le {P : Type*} [PartialOrder P] {label : P → ℕ}
    (h : Function.Injective label) (x y : P) : downSet label x ⊆ downSet label y ↔ x ≤ y := by
  constructor
  · intro e
    obtain ⟨z,hz,eq⟩ := e (show label x ∈ downSet label x from ⟨_,le_rfl,rfl⟩)
    exact h eq ▸ hz
  · rintro e _ ⟨z,hz,rfl⟩
    exact ⟨z,hz.trans e,rfl⟩

/-- A single choice of sharing rules realizes a given countable order
simultaneously for structural cost and both bit encodings. -/
theorem countable_universality (P : Type*) [PartialOrder P] [Countable P] :
    ∃ a : P → Code, ∀ (s : Format) (x y : P),
      Compare (curve s (a x)) (curve s (a y)) ↔ x ≤ y := by
  obtain ⟨label,h⟩ := Countable.exists_injective_nat P
  exact ⟨fun x => repeatBits (characteristic (downSet label x)),
    fun s x y => (repeated_comparison s _ _).trans (downSet_le h x y)⟩

def countableEmbedding (P : Type*) [PartialOrder P] [Countable P] (s : Format) : P ↪o Degree :=
  OrderEmbedding.ofMapLEIff
    (fun x => degree (curve s ((countable_universality P).choose x)))
    ((countable_universality P).choose_spec s)

end
end MetaGrowth.Hardy.PA.Dag.Inclusion
