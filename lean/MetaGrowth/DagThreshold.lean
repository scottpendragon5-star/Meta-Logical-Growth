import MetaGrowth.DagBounded

/-!
# Witness thresholds for a general DAG sharing rule

The envelope is the least positive strict bound on the least standard
witnesses of all affordable PA descriptions. This also handles an empty
budget. Existence follows from the uniform DAG witness theorem.
-/
namespace MetaGrowth.Hardy.PA.Dag.Spectrum
open Build Fm

theorem fe_strict : StrictMono Fe0 := by
  intro i j e
  rw [Fe0,Fe0,F_eq_H,F_eq_H]
  exact (H_strictMono _ e).trans_le
    (H_reach (reach_tower_le j (show i+2 ≤ j+2 by omega)))

theorem fe_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ Fe0 n := by
  rw [Fe0,F_eq_H]
  exact h.trans (H_ge _ _)

/-- The same affine preorder as the natural-valued case of MetaGrowth.LinLe. -/
def Compare (f g : ℕ → ℕ) := ∃ c d : ℕ, ∀ L : ℕ, f L ≤ g (c*L+d)

theorem Compare.trans {f g h : ℕ → ℕ} (x : Compare f g) (y : Compare g h) :
    Compare f h := by
  obtain ⟨c,d,hc⟩ := x
  obtain ⟨u,v,hu⟩ := y
  refine ⟨u*c,u*d+v,fun i => (hc i).trans ((hu _).trans ?_)⟩
  exact le_of_eq (congrArg h (by ring))

end MetaGrowth.Hardy.PA.Dag.Spectrum

namespace MetaGrowth.Hardy.PA.Dag.General
open Build Fm Spectrum

def Limits (a : ℕ → ℕ) (L v : ℕ) :=
  1 ≤ v ∧ ∀ (δ : Fm) (p : Book) (s : List Node), Eligible δ p →
    Shared s p (a (cost s p)) → structural s p ≤ L →
    ∃ z < v, sat δ (scons z (fun _ => 0))

theorem finite (a : ℕ → ℕ) (L : ℕ) : ∃ v, Limits a L v := by
  refine ⟨Fe0 (2*L+4),fe_pos (by omega),?_⟩
  rintro δ p s ⟨hb,_,hp,hl⟩ hs e
  have := cost_le s p
  exact witness_bound hs.1 δ hb hp hl _ (by omega)

noncomputable def G (a : ℕ → ℕ) (L : ℕ) : ℕ := by
  classical
  exact Nat.find (finite a L)

theorem limits_iff {a : ℕ → ℕ} {L v : ℕ} : G a L ≤ v ↔ Limits a L v := by
  classical
  refine ⟨fun h => ?_,Nat.find_min' (finite a L)⟩
  have f : Limits a L (G a L) := Nat.find_spec (finite a L)
  refine ⟨f.1.trans h,fun δ p s e m c => ?_⟩
  obtain ⟨z,hz,r⟩ := f.2 δ p s e m c
  exact ⟨z,hz.trans_le h,r⟩

theorem monotone (a : ℕ → ℕ) : Monotone (G a) := by
  intro L M h
  have f : Limits a M (G a M) := limits_iff.mp le_rfl
  exact limits_iff.mpr ⟨f.1,fun δ p s e m c => f.2 δ p s e m (c.trans h)⟩

/-- Exact inverse relationship, including the strict threshold convention. -/
theorem crossing {a : ℕ → ℕ} {L n : ℕ} (hn : 1 ≤ n) :
    Fe0 n < G a L ↔ ∃ k ∈ priced a n, k ≤ L := by
  constructor
  · intro h
    by_contra bad
    apply (Nat.not_le_of_lt h)
    refine limits_iff.mpr ⟨fe_pos hn,fun δ p s e m c => ?_⟩
    by_contra! hs
    apply bad
    refine ⟨_,⟨δ,p,s,e,m,rfl,?_⟩,c⟩
    intro z hz
    exact le_of_not_gt fun lt => hs z lt hz
  · rintro ⟨k,⟨δ,p,s,e,m,rfl,hr⟩,c⟩
    apply lt_of_not_ge
    intro h
    obtain ⟨z,hz,r⟩ := (limits_iff.mp h).2 δ p s e m c
    exact (Nat.not_le_of_lt hz) (hr z r)

end MetaGrowth.Hardy.PA.Dag.General
