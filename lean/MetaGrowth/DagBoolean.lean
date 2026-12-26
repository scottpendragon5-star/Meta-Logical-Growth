import MetaGrowth.DagLattice

/-! The staircase construction preserves finite unions and intersections.
Its image is a Boolean lattice with its own endpoints inside the larger,
non-complemented, distributive lattice of envelope degrees. -/
namespace MetaGrowth.Hardy.PA.Dag.Algebra
open Inclusion
noncomputable section

def stairs (A : Set ℕ) : Cap := ⟨limit (characteristic A),rule _⟩

theorem enabled_union (A B : Set ℕ) (i : ℕ) :
    enabled (characteristic (A ∪ B)) i = true ↔
    enabled (characteristic A) i = true ∨ enabled (characteristic B) i = true := by
  unfold enabled
  split <;> simp

theorem enabled_inter (A B : Set ℕ) (i : ℕ) :
    enabled (characteristic (A ∩ B)) i = true ↔
    enabled (characteristic A) i = true ∧ enabled (characteristic B) i = true := by
  unfold enabled
  split <;> simp

theorem stairs_union (A B : Set ℕ) : stairs (A ∪ B) = joinCap (stairs A) (stairs B) := by
  apply Subtype.ext
  funext d
  change limit _ d = max (limit (characteristic A) d) (limit (characteristic B) d)
  apply le_antisymm
  · refine limit_le.mpr ⟨(limit_le.mp le_rfl).1.trans (le_max_left _ _),fun i e v => ?_⟩
    rcases (enabled_union _ _ _).mp v with h|h
    · exact (active _ e h).trans (le_max_left _ _)
    · exact (active _ e h).trans (le_max_right _ _)
  · exact max_le
      (limit_le.mpr ⟨(limit_le.mp le_rfl).1,fun i e h =>
        active _ e ((enabled_union _ _ _).mpr (Or.inl h))⟩)
      (limit_le.mpr ⟨(limit_le.mp le_rfl).1,fun i e h =>
        active _ e ((enabled_union _ _ _).mpr (Or.inr h))⟩)

/-- At most one optional stage can be above the last shared even jump. -/
theorem unique_above (a : Code) {i j d : ℕ} (hi : jump i ≤ d) (hj : jump j ≤ d)
    (u : limit a d < jump i) (v : limit a d < jump j) : i = j := by
  have oddStage (k : ℕ) (e : jump k ≤ d) (w : limit a d < jump k) : k%2 = 1 := by
    by_contra bad
    exact w.not_ge (active _ e (by simp [enabled,show k%2 = 0 by omega]))
  have h := oddStage i hi u
  have g := oddStage j hj v
  rcases lt_trichotomy i j with l|l|l
  · exact (u.not_ge ((jump_strict.monotone (Nat.le_succ i)).trans
      (active a ((jump_strict.monotone l).trans hj)
        (by simp [enabled,show (i+1)%2 = 0 by omega])))).elim
  · exact l
  · exact (v.not_ge ((jump_strict.monotone (Nat.le_succ j)).trans
      (active a ((jump_strict.monotone l).trans hi)
        (by simp [enabled,show (j+1)%2 = 0 by omega])))).elim

theorem stairs_inter (A B : Set ℕ) : stairs (A ∩ B) = meetCap (stairs A) (stairs B) := by
  apply Subtype.ext
  funext d
  change limit _ d = min (limit (characteristic A) d) (limit (characteristic B) d)
  apply le_antisymm
  · exact le_min
      (limit_le.mpr ⟨(limit_le.mp le_rfl).1,fun i e h =>
        active _ e (((enabled_inter _ _ _).mp h).1)⟩)
      (limit_le.mpr ⟨(limit_le.mp le_rfl).1,fun i e h =>
        active _ e (((enabled_inter _ _ _).mp h).2)⟩)
  · rw [min_le_iff,limit_le,limit_le]
    by_contra! bad
    have p : 1 ≤ limit (characteristic (A ∩ B)) d := (limit_le.mp le_rfl).1
    obtain ⟨i,hi,ei,u⟩ := bad.1 p
    obtain ⟨j,hj,ej,v⟩ := bad.2 p
    obtain rfl := unique_above _ hi hj u v
    exact u.not_ge (active _ hi ((enabled_inter _ _ _).mpr ⟨ei,ej⟩))

def points (x : ModFin) := (ofAntisymmetrization (· ≤ ·) x).points

theorem points_class (x : ModFin) : setClass (points x) = x :=
  toAntisymmetrization_ofAntisymmetrization _ _

def embed (s : Format) (x : ModFin) := project s (stairs (points x))

theorem embed_val (s : Format) (x : ModFin) : (embed s x).val = realization s x := by
  cases s <;> rfl

theorem embed_le (s : Format) {x y : ModFin} : embed s x ≤ embed s y ↔ x ≤ y := by
  change (embed s x).val ≤ (embed s y).val ↔ _
  rw [embed_val,embed_val,realization_le,and_iff_left le_rfl]

theorem embed_injective (s : Format) : Function.Injective (embed s) := fun _ _ h =>
  le_antisymm ((embed_le _).mp h.le) ((embed_le _).mp h.ge)

theorem embed_set (s : Format) (A : Set ℕ) : embed s (setClass A) = project s (stairs A) := by
  apply Subtype.ext
  rw [embed_val,realization_class]
  cases s <;> rfl

instance : Max ModFin := ⟨fun x y => setClass (points x ∪ points y)⟩
instance : Min ModFin := ⟨fun x y => setClass (points x ∩ points y)⟩

theorem embed_sup (s : Format) (x y : ModFin) : embed s (x ⊔ y) = embed s x ⊔ embed s y := by
  change embed s (setClass (points x ∪ points y)) = _
  rw [embed_set,stairs_union,project_join]
  rfl

theorem embed_inf (s : Format) (x y : ModFin) : embed s (x ⊓ y) = embed s x ⊓ embed s y := by
  change embed s (setClass (points x ∩ points y)) = _
  rw [embed_set,stairs_inter,project_meet]
  rfl

instance : DistribLattice ModFin :=
  Function.Injective.distribLattice (embed .structural) (embed_injective _)
    (embed_le _) (by intros; rw [lt_iff_le_not_ge,lt_iff_le_not_ge,embed_le,embed_le])
    (embed_sup _) (embed_inf _)

theorem class_union (A B : Set ℕ) : setClass (A ∪ B) = setClass A ⊔ setClass B := by
  apply embed_injective .structural
  rw [embed_sup,embed_set,embed_set,embed_set,stairs_union,project_join]

theorem class_inter (A B : Set ℕ) : setClass (A ∩ B) = setClass A ⊓ setClass B := by
  apply embed_injective .structural
  rw [embed_inf,embed_set,embed_set,embed_set,stairs_inter,project_meet]

instance : BooleanAlgebra ModFin where
  top := setClass Set.univ
  bot := setClass ∅
  compl x := setClass (points x)ᶜ
  le_top x := by rw [← points_class x,class_le]; simp
  bot_le x := by rw [← points_class x,class_le]; simp
  inf_compl_le_bot x := by
    change x ⊓ setClass (points x)ᶜ ≤ setClass ∅
    exact le_of_eq (by
      have h := class_inter (points x) (points x)ᶜ
      rw [Set.inter_compl_self,points_class] at h
      exact h.symm)
  top_le_sup_compl x := by
    change setClass Set.univ ≤ x ⊔ setClass (points x)ᶜ
    exact le_of_eq (by
      have h := class_union (points x) (points x)ᶜ
      rw [Set.union_compl_self,points_class] at h
      exact h)

def latticeEmbedding (s : Format) : LatticeHom ModFin (Level s) where
  toFun := embed s
  map_sup' := embed_sup s
  map_inf' := embed_inf s

theorem faithful (s : Format) : Function.Injective (latticeEmbedding s) := embed_injective s

open Bits Bits.Adaptive

theorem stairs_ne_bot (s : Format) (A : Set ℕ) : project s (stairs A) ≠ ⊥ := by
  intro e
  obtain ⟨K,h⟩ := (bottom_iff s _).mp e
  have u := (active (characteristic A) le_rfl (even _ K)).trans (h (jump (2*K)))
  have := jump_bound (2*K)
  omega

theorem stairs_ne_top (s : Format) (A : Set ℕ) : project s (stairs A) ≠ ⊤ := by
  intro e
  obtain ⟨C,_,h⟩ := (top_iff s _).mp e
  let i := 3*C
  let t := jump i
  let n := t^2
  let w := rate (mode s) (n+1)
  have ht : 3*C < t := by unfold t i; have := jump_bound (3*C); omega
  have hp : 1 ≤ t := by omega
  have hn : 1 ≤ n := Nat.one_le_pow 2 t hp
  have hw : w ≤ 3*t := by
    unfold w
    cases mode s with
    | relative => change 1 ≤ 3*t; omega
    | fixed =>
      change width (n+1) ≤ 3*t
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      refine (log_power (show 1 ≤ 2 by decide) hn le_rfl).trans_eq ?_
      change (2+1)^2*t^2 = (3*t)^2
      ring
  have gap : C*(n*w) < jump (i+1) := by
    calc
      _ ≤ C*(n*(3*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)
      _ = 3*C*t^3 := by unfold n; ring
      _ < t*t^3 := Nat.mul_lt_mul_of_pos_right ht (Nat.one_le_pow _ _ hp)
      _ = jump (i+1) := by change t*t^3 = t^4; ring
  have small : limit (characteristic A) (C*(n*w)) ≤ t := by
    apply limit_le.mpr
    exact ⟨hp,fun j u _ => jump_strict.monotone
      (Nat.le_of_lt_succ (jump_strict.lt_iff_lt.mp (u.trans_lt gap)))⟩
  have bad : n ≤ C*t := (h n).trans (Nat.mul_le_mul_left _ small)
  exact (Nat.mul_lt_mul_of_pos_right (show C < t by omega) hp).not_ge
    (by simpa only [n,pow_two] using bad)

/-- Even the Boolean endpoints are strictly internal. -/
theorem interior (s : Format) (x : ModFin) : ⊥ < embed s x ∧ embed s x < ⊤ :=
  ⟨bot_lt_iff_ne_bot.mpr (stairs_ne_bot s _),lt_top_iff_ne_top.mpr (stairs_ne_top s _)⟩

theorem not_complemented (s : Format) : ¬ ComplementedLattice (Level s) := by
  intro h
  have e := (complemented_iff (embed s ⊥)).mp (h.exists_isCompl _)
  exact e.elim (stairs_ne_bot s _) (stairs_ne_top s _)

end
end MetaGrowth.Hardy.PA.Dag.Algebra
