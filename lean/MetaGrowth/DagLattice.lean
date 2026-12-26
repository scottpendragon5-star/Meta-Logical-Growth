import MetaGrowth.DagSigma

/-! The bounded distributive lattice of all realized growth degrees
in one format. Representatives need not be computable. -/
namespace MetaGrowth.Hardy.PA.Dag.Algebra
open Inclusion Bits Bits.Adaptive
noncomputable section

abbrev Cap := {f : ℕ → ℕ // General.Rule f}

def joinCap (a b : Cap) : Cap :=
  ⟨a.val ⊔ b.val,⟨a.property.mono.sup b.property.mono,
    a.property.positive.trans (le_max_left _ _)⟩⟩

def meetCap (a b : Cap) : Cap :=
  ⟨a.val ⊓ b.val,⟨a.property.mono.inf b.property.mono,
    le_min a.property.positive b.property.positive⟩⟩

def low : Cap := ⟨fun _ => 1,⟨monotone_const,le_rfl⟩⟩
def high : Cap := ⟨id,⟨monotone_id,le_rfl⟩⟩

def value (s : Format) (a : Cap) := degree (Smoothing.envelope s a.property)
abbrev Level (s : Format) := ↥(Set.range (value s))

def project (s : Format) (a : Cap) : Level s := ⟨_,a,rfl⟩
def rep {s : Format} (x : Level s) : Cap := x.property.choose

variable {s : Format}

theorem section_eq (x : Level s) : project s (rep x) = x :=
  Subtype.ext x.property.choose_spec

theorem test (s : Format) (a b : Cap) :
    project s a ≤ project s b ↔
    ∃ C : ℕ, ∀ n d, Fits (mode s) a.val d n → Fits (mode s) b.val (C*d) n :=
  Effective.compare_test _ _ _ _

theorem mono (s : Format) {a b : Cap} (e : a.val ≤ b.val) : project s a ≤ project s b := by
  apply (test _ _ _).mpr
  refine ⟨1,fun n d v => ?_⟩
  rw [one_mul]
  exact ⟨v.1,v.2.trans (Nat.mul_le_mul_left d (e d))⟩

theorem enlarge {m : Mode} {a : Cap} {n d k : ℕ} (v : Fits m a.val d n)
    (e : d ≤ k) : Fits m a.val k n :=
  ⟨v.1.trans e,v.2.trans (Nat.mul_le_mul e (a.property.mono e))⟩

theorem join_le (s : Format) (a b c : Cap) :
    project s (joinCap a b) ≤ project s c ↔ project s a ≤ project s c ∧ project s b ≤ project s c := by
  constructor
  · exact fun h => ⟨(mono s (a := a) (b := joinCap a b) le_sup_left).trans h,
      (mono s (a := b) (b := joinCap a b) le_sup_right).trans h⟩
  · rintro ⟨u,v⟩
    obtain ⟨A,h⟩ := (test _ _ _).mp u
    obtain ⟨B,k⟩ := (test _ _ _).mp v
    apply (test _ _ _).mpr
    refine ⟨max A B,fun n d p => ?_⟩
    change n*rate _ _ ≤ d ∧ n*n*rate _ _ ≤ d*max (a.val d) (b.val d) at p
    rcases le_total (a.val d) (b.val d) with e|e
    · rw [max_eq_right e] at p
      exact enlarge (k n d p) (Nat.mul_le_mul_right _ (le_max_right _ _))
    · rw [max_eq_left e] at p
      exact enlarge (h n d p) (Nat.mul_le_mul_right _ (le_max_left _ _))

theorem le_meet (s : Format) (a b c : Cap) :
    project s a ≤ project s (meetCap b c) ↔ project s a ≤ project s b ∧ project s a ≤ project s c := by
  constructor
  · exact fun h => ⟨h.trans (mono s (a := meetCap b c) (b := b) inf_le_left),
      h.trans (mono s (a := meetCap b c) (b := c) inf_le_right)⟩
  · rintro ⟨u,v⟩
    obtain ⟨A,h⟩ := (test _ _ _).mp u
    obtain ⟨B,k⟩ := (test _ _ _).mp v
    apply (test _ _ _).mpr
    refine ⟨max A B,fun n d p => ?_⟩
    let t := max A B*d
    have x : Fits (mode s) b.val t n :=
      enlarge (h n d p) (Nat.mul_le_mul_right d (le_max_left _ _))
    have y : Fits (mode s) c.val t n :=
      enlarge (k n d p) (Nat.mul_le_mul_right d (le_max_right _ _))
    refine ⟨x.1,?_⟩
    change _ ≤ t*min (b.val t) (c.val t)
    rcases le_total (b.val t) (c.val t) with e|e
    · rw [min_eq_left e]; exact x.2
    · rw [min_eq_right e]; exact y.2

def join (x y : Level s) := project s (joinCap (rep x) (rep y))
def meet (x y : Level s) := project s (meetCap (rep x) (rep y))

theorem join_spec (x y z : Level s) : join x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  simpa only [section_eq,join] using join_le s (rep x) (rep y) (rep z)

theorem meet_spec (x y z : Level s) : x ≤ meet y z ↔ x ≤ y ∧ x ≤ z := by
  simpa only [section_eq,meet] using le_meet s (rep x) (rep y) (rep z)

instance (s : Format) : Lattice (Level s) where
  sup := join
  inf := meet
  le_sup_left x y := ((join_spec x y _).mp le_rfl).1
  le_sup_right x y := ((join_spec x y _).mp le_rfl).2
  sup_le x y z a b := (join_spec x y z).mpr ⟨a,b⟩
  inf_le_left x y := ((meet_spec _ x y).mp le_rfl).1
  inf_le_right x y := ((meet_spec _ x y).mp le_rfl).2
  le_inf x y z a b := (meet_spec x y z).mpr ⟨a,b⟩

theorem project_join (s : Format) (a b : Cap) :
    project s (joinCap a b) = project s a ⊔ project s b := by
  apply le_antisymm
  · rw [← section_eq (project s a ⊔ project s b),join_le,section_eq]
    exact ⟨le_sup_left,le_sup_right⟩
  · exact sup_le_iff.mpr ((join_le _ _ _ _).mp le_rfl)

theorem project_meet (s : Format) (a b : Cap) :
    project s (meetCap a b) = project s a ⊓ project s b := by
  apply le_antisymm
  · exact le_inf_iff.mpr ((le_meet _ _ _ _).mp le_rfl)
  · rw [← section_eq (project s a ⊓ project s b),le_meet,section_eq]
    exact ⟨inf_le_left,inf_le_right⟩

instance (s : Format) : DistribLattice (Level s) where
  le_sup_inf x y z := by
    rw [← section_eq x,← section_eq y,← section_eq z]
    simp only [← project_join,← project_meet]
    exact mono s (show (rep x).val ⊔ (rep y).val ⊓ (rep z).val ≥
      ((rep x).val ⊔ (rep y).val) ⊓ ((rep x).val ⊔ (rep z).val) from le_sup_inf)

instance (s : Format) : BoundedOrder (Level s) where
  bot := project s low
  top := project s high
  bot_le x := by
    rw [← section_eq x,test]
    refine ⟨1,fun n d p => ?_⟩
    rw [one_mul]
    by_cases e : d = 0
    · exact ⟨p.1,p.2.trans (by simp [e])⟩
    exact ⟨p.1,p.2.trans (Nat.mul_le_mul_left _ ((rep x).property.pos (by omega)))⟩
  le_top x := by
    rw [← section_eq x,test]
    refine ⟨1,fun n d p => ?_⟩
    rw [one_mul]
    exact ⟨p.1,Smoothing.square_bound _ p.1⟩

/-- Bounded sharing is precisely the bottom degree, even for fixed-width bits. -/
theorem bottom_iff (s : Format) (a : Cap) :
    project s a = ⊥ ↔ ∃ K, ∀ d, a.val d ≤ K := by
  rw [eq_bot_iff]
  change project s a ≤ project s low ↔ _
  rw [test]
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,fun i => ?_⟩
    by_contra! bad
    let t := i+1
    let n := (C+1)*t
    let r := rate (mode s) (n+1)
    let d := t*(n*r)
    have ht : 0 < t := Nat.succ_pos _
    have hn : 0 < n := Nat.mul_pos (Nat.succ_pos _) ht
    have hr : 0 < r := positive _ _
    have hd : t ≤ d := Nat.le_mul_of_pos_right _ (Nat.mul_pos hn hr)
    have v : n*n*r = d*(C+1) := by unfold d; unfold n; ring
    have fit : Fits (mode s) a.val d n := by
      refine ⟨Nat.le_mul_of_pos_left _ ht,?_⟩
      change n*n*r ≤ _
      rw [v]
      exact Nat.mul_le_mul_left _ (bad.trans_le (a.property.mono (le_trans (Nat.le_succ i) hd)))
    have e : n*n*r ≤ C*d*1 := (h n d fit).2
    rw [v,mul_one,Nat.mul_comm C] at e
    exact Nat.not_succ_le_self C (Nat.le_of_mul_le_mul_left e (ht.trans_le hd))
  · rintro ⟨K,h⟩
    refine ⟨K+1,fun n d v => ⟨v.1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),?_⟩⟩
    apply v.2.trans
    change d*a.val d ≤ (K+1)*d*1
    rw [mul_one,Nat.mul_comm (K+1)]
    exact Nat.mul_le_mul_left _ ((h d).trans (Nat.le_succ _))

/-- The top test includes the width inside the argument of the cap. -/
theorem top_iff (s : Format) (a : Cap) :
    project s a = ⊤ ↔ ∃ C : ℕ, 1 ≤ C ∧ ∀ n,
      n ≤ C * a.val (C * (n * rate (mode s) (n+1))) := by
  rw [eq_top_iff]
  change project s high ≤ project s a ↔ _
  rw [test]
  constructor
  · rintro ⟨C,h⟩
    have u (n : ℕ) := h n (n*rate (mode s) (n+1)) ⟨le_rfl,Smoothing.square_bound _ le_rfl⟩
    have hc := (u 1).1
    refine ⟨C,?_,fun n => ?_⟩
    · have := positive (mode s) (1+1)
      by_contra! bad
      rw [show C = 0 by omega,zero_mul] at hc
      omega
    by_cases e : n = 0
    · simp [e]
    have v := (u n).2
    rw [Nat.mul_assoc,Nat.mul_right_comm C] at v
    exact Nat.le_of_mul_le_mul_right v (Nat.mul_pos (by omega) (positive _ _))
  · rintro ⟨C,hc,w⟩
    refine ⟨C,fun n d e => ⟨e.1.trans (Nat.le_mul_of_pos_left _ hc),?_⟩⟩
    rw [Nat.mul_assoc,Nat.mul_right_comm C]
    exact Nat.mul_le_mul ((w n).trans (Nat.mul_le_mul_left C
      (a.property.mono (Nat.mul_le_mul_left C e.1)))) e.1

theorem meet_bottom (x y : Level s) : x ⊓ y = ⊥ ↔ x = ⊥ ∨ y = ⊥ := by
  rw [← section_eq x,← section_eq y,← project_meet,bottom_iff,bottom_iff,bottom_iff]
  constructor
  · rintro ⟨K,h⟩
    by_cases b : ∀ d, (rep x).val d ≤ K
    · exact Or.inl ⟨K,b⟩
    push Not at b
    obtain ⟨d,u⟩ := b
    refine Or.inr ⟨K,fun i => ?_⟩
    have v : min ((rep x).val (max d i)) ((rep y).val (max d i)) ≤ K := h _
    have := (rep x).property.mono (le_max_left d i)
    have := (rep y).property.mono (le_max_right d i)
    omega
  · rintro (⟨K,h⟩|⟨K,h⟩)
    · exact ⟨K,fun i => (min_le_left _ _).trans (h i)⟩
    · exact ⟨K,fun i => (min_le_right _ _).trans (h i)⟩

theorem complemented_iff (x : Level s) : (∃ y, IsCompl x y) ↔ x = ⊥ ∨ x = ⊤ := by
  constructor
  · rintro ⟨y,h⟩
    rcases (meet_bottom x y).mp h.inf_eq_bot with e|e
    · exact Or.inl e
    · exact Or.inr (by simpa [e] using h.sup_eq_top)
  · rintro (rfl|rfl)
    · exact ⟨⊤,by rw [isCompl_iff,disjoint_iff,codisjoint_iff]; simp⟩
    · exact ⟨⊥,by rw [isCompl_iff,disjoint_iff,codisjoint_iff]; simp⟩

def EffectiveLevel (x : Level s) := ∃ a : Cap, Computable a.val ∧ project s a = x

theorem effective_closed {x y : Level s} (u : EffectiveLevel x) (v : EffectiveLevel y) :
    EffectiveLevel (x ⊔ y) ∧ EffectiveLevel (x ⊓ y) := by
  obtain ⟨a,ha,rfl⟩ := u
  obtain ⟨b,hb,rfl⟩ := v
  exact ⟨⟨joinCap a b,Primrec.nat_max.to_comp.comp ha hb,project_join s a b⟩,
    ⟨meetCap a b,Primrec.nat_min.to_comp.comp ha hb,project_meet s a b⟩⟩

end
end MetaGrowth.Hardy.PA.Dag.Algebra
