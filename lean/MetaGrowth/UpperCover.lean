import MetaGrowth.UpperSegments

/-!
# The two arithmetic inputs to the quadratic upper bound

There are two fixed PA formulas to derive. The second uses free
variables as parameters. Neither contains an extra predicate
symbol, a proof parameter, or a size hypothesis. UpperRouteCover
supplies the second proof for certificate-based guards.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Build Compact Fm Peak

namespace Segments
variable {Γ : Ctx} {Δ : List F}

def baseCase (l : Language) (y b : ℕ) :=
  (L l y b).either ((D l b).both (fixed (eq (v b) (v y))))

def cover (l : Language) (w : Fm) :=
  (D l 2).arr ((R l 0 1 2).arr ((reject l w 0 1 2).arr (baseCase l 0 1)))

/-- The arithmetic coverage condition has parameters y,b,a at 0,1,2.
All its atoms are built from the guards, equality and the segment
formula w. The following lemma verifies independence of the predicate. -/
def coverage (l : Language) (w : Fm) := (cover l w).val (origin l)

theorem coverage_independent (l : Language) (w : Fm) (p : Pred2) :
    (cover l w).val p = coverage l w := rfl

def refs (l : Language) (p : Pred2) (a : Fm) := a = prog l p

theorem base_case (l : Language) (b y : ℕ)
    (old : ND (refs l) Δ (seg l b)) (h : ND (refs l) Δ (baseCase l y b)) :
    ND (refs l) Δ (Q y) := by
  have pr : ND (refs l) [] (progBody l).univ := .prior (.ref (fun _ => rfl))
  have atB : ND (refs l) [] ((D l b).arr ((seg l b).arr (Q b))) := by
    apply pr.spec (fun _ => v b)
    intro x
    simp [progBody,dom,segment,ltAt,D,seg,L,Q,V,pos,posAt,fixed,Form.arr,Form.univ,
      inst,subst,plug_sub,Tm.subst,lift,tcons,Tm.shift,v]
  apply h.switch
  · exact (seg_at l b y old).more.mp ND.here
  · let E := fixed (eq (v b) (v y))
    have k : ND (refs l) (((D l b).both E)::Δ) ((D l b).both E) := ND.here
    have qb := (atB.closed.mp k.left).mp old.more
    apply qb.substitute k.right (fun p => posAt p (v 0)) (fun _ => v b) (fun _ => v y)
      (fun _ => rfl) <;> intro x <;> segment_simp

theorem finish_jump (l : Language) (w : Fm) (cov : PAProves (coverage l w))
    (da : ND (refs l) Δ (D l 2)) (sm : ND (refs l) Δ (smaller l 2))
    (r : ND (refs l) Δ (R l 0 1 2)) (old : ND (refs l) Δ (seg l 1)) :
    ND (refs l) Δ (Q 0) := by
  have hc : ND (refs l) Δ (cover l w) := .prior (fixed_script Rise.hw cov)
  have f := (hc.mp da).mp r
  have g := ((reject_of_failure l w 0 1 2).closed.mp sm).mp old
  have q : ND (refs l) ((Q 0).not :: Δ) (Q 0) :=
    base_case l 1 0 old.more (f.more.mp (g.more.mp ND.here))
  exact ND.byContra q ND.here

/-- The Gentzen progressiveness step is now derived by arithmetic
induction on stages. No PA(P) derivation has to be supplied. -/
theorem gentzen_of_cover (l : Language) (w : Fm) (cov : PAProves (coverage l w)) :
    Rise.GentzenProof l := by
  have h : ND (refs l) [] ((D l 0).arr ((smaller l 0).arr (jump l 0))).univ := by
    apply ND.gen
    apply ND.introH
    apply ND.introH
    apply ND.gen
    apply ND.gen
    apply ND.introH
    apply ND.introH
    let B := [seg l 1,R l 0 1 2,(smaller l 0).up.up,(D l 0).up.up]
    have da : ND (refs l) B (D l 2) := by unfold B; local_at 3
    have sm : ND (refs l) B (smaller l 2) := by unfold B; local_at 2
    exact finish_jump l w cov da sm ND.here.more ND.here
  exact h.exportScript

end Segments

/-- Both hypotheses below are fixed proofs in ordinary PA. -/
theorem four_scripts {l : Language} {w : Fm}
    (base : PAProves (baseProgress (guarded l)))
    (cov : PAProves (Segments.coverage (guarded l) w)) :
    Templates (guarded l) where
  initial := initial_script (base_script base)
  rise := Rise.compact_step _ (Segments.gentzen_of_cover _ w cov)
  peak := peak_script (withTower l)
  fall := fall_script l

/-- The minimum over all descriptions, conditional on the two arithmetic
proofs. No result of this file asserts their existence. -/
theorem minimum_of_cover {d t r w : Fm}
    (base : PAProves (baseProgress (system d t r)))
    (cov : PAProves (Segments.coverage (system d t r) w)) :
    ∃ A : ℕ, ∀ n : ℕ, 32 ≤ n → ∃ k, IsLeast (costs n) k ∧
      n*n < 128*k ∧ k ≤ A*n*n := by
  let l := system d t r
  exact minimum_of_scripts (domain := l.domain) (left := l.left) (right := l.right)
    (four_scripts (l := History.language d t r) base cov)

theorem upper_of_cover {d t r w : Fm}
    (base : PAProves (baseProgress (system d t r)))
    (cov : PAProves (Segments.coverage (system d t r) w)) :
    UpperBound := by
  let l := system d t r
  exact (quadratic_upper_of_scripts (domain := l.domain) (left := l.left) (right := l.right)
    (four_scripts (l := History.language d t r) base cov)).1

end MetaGrowth.Hardy.PA.Upper
