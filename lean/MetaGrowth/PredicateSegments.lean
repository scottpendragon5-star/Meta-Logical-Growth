import MetaGrowth.PredicateTradeoff

/-! Read the routing bounds directly from dependency segments of an
arbitrary proof. Justifications are fixed before any rows are exempted. -/
namespace MetaGrowth.Hardy.PA.PredicateRule
open Upper Upper.Schematic

inductive Reason (p : Lines) (j : ℕ) where
  | ax (h : Start (p.line j))
  | mp (a u : ℕ) (ha : a < j) (hu : u < j)
      (e : p.line u = Formula.imp (p.line a) (p.line j))
  | gen (a : ℕ) (ha : a < j) (e : p.line j = Formula.all (p.line a))
  | copy (a : ℕ) (ha : a < j) (e : p.line j = p.line a)
  | subst (a : ℕ) (ha : a < j) (b : Formula) (e : p.line j = replace b (p.line a))
      (paid : mass b ≤ mass (p.line j))

/-- A choice of reasons for the written proof. -/
abbrev Plan (p : Lines) := ∀ j, j < p.L → Reason p j

theorem has_plan (p : Lines) : Nonempty (Plan p) := by
  have h (j : ℕ) (hj : j < p.L) : Nonempty (Reason p j) := by
    rcases p.valid j hj with u|⟨a,ha,v,hv,e⟩|⟨a,ha,e⟩|⟨a,ha,b,e⟩
    · exact ⟨.ax u⟩
    · exact ⟨.mp a v ha hv e⟩
    · exact ⟨.gen a ha e⟩
    rcases body_paid b (p.line a) with v|v
    · exact ⟨.copy a ha (e.trans v)⟩
    · exact ⟨.subst a ha b e (by rwa [e])⟩
  exact ⟨fun j hj => Classical.choice (h j hj)⟩

variable {p : Lines} {j : ℕ}

/-- A backward edge and its logical depth increment. Arithmetic
substitution ends a segment. Either MP premise may be followed. -/
def Reason.Edge : Reason p j → ℕ → ℕ → Prop
  | .ax _, _, _ => False
  | .mp a u .., i, z => (i = a ∨ i = u) ∧ z = 0
  | .gen a .., i, z | .copy a .., i, z => i = a ∧ z = 0
  | .subst a _ b .., i, z => i = a ∧ offset b ≠ 0 ∧ z = offset b - 1

theorem Reason.edge_bound {a z : ℕ} {r : Reason p j} (e : r.Edge a z) :
    a < j ∧ z ≤ mass (p.line j) := by
  cases r with
  | subst i hi b eq pay =>
    have h := offset_bound b
    simp only [Edge] at e
    omega
  | ax _ => exact False.elim e
  | _ => simp only [Edge] at e; omega

namespace Plan
variable (w : Plan p)

/-- Score a single contiguous segment, beginning anywhere and
stopping at any earlier line. The function sees source index and depth. -/
inductive Segment (w : Plan p) (f : ℕ → ℕ → ℕ) : ℕ → ℕ → Prop
  | start (j : ℕ) (hj : j < p.L) : Segment w f j 0
  | step {j a x z : ℕ} (hj : j < p.L) (e : (w j hj).Edge a z)
      (h : Segment w f j x) : Segment w f a (x + f j z)

variable {f : ℕ → ℕ → ℕ}

theorem segment_cost (hf : ∀ i z, f i z ≤ z) {i x : ℕ} (h : w.Segment f i x) :
    total p (i+1) + x ≤ total p p.L := by
  induction h with
  | start j hj => exact total_mono p (show j+1 ≤ p.L from hj)
  | @step j a y z hj e _ ih =>
    have b := Reason.edge_bound e
    have := total_mono p (show a+1 ≤ j from b.1)
    have := hf j z
    rw [total_succ] at ih
    omega

/-- A longest score at each line gives local inequalities, without
enumerating the proof tree. -/
theorem potential {m : ℕ} (cap : ∀ i x, w.Segment f i x → x ≤ m) :
    ∃ d : ℕ → ℕ, (∀ i, d i ≤ m) ∧
      ∀ j (hj : j < p.L) a z, (w j hj).Edge a z → d j + f j z ≤ d a := by
  classical
  let d (j : ℕ) := Nat.findGreatest (w.Segment f j) m
  refine ⟨d,fun i => Nat.findGreatest_le _,?_⟩
  intro j hj a z e
  have h : w.Segment f j (d j) := Nat.findGreatest_spec (Nat.zero_le _) (.start j hj)
  have u := Segment.step hj e h
  exact Nat.le_findGreatest (cap _ _ u) u

/-- Allocate a slot or pay the depth on every non-reset edge. -/
theorem route_of_edges {k s : ℕ} {d t : ℕ → ℕ} (bd : ∀ i, d i ≤ k) (bt : ∀ i, t i ≤ s)
    (step : ∀ j (hj : j < p.L) a z, (w j hj).Edge a z →
      (d j + 1 ≤ d a ∧ t j ≤ t a) ∨ (d j ≤ d a ∧ t j + z ≤ t a)) :
    Nonempty (Route p k s) := by
  have h (j : ℕ) : ∃ b, j < p.L → Routed p d t j b := by
    by_cases hj : j < p.L
    · have u := step j hj
      generalize w j hj = r at u
      cases r with
      | ax e => exact ⟨p.line j,fun _ => ⟨le_rfl,.inl e⟩⟩
      | mp a v ha hv e =>
        have i := u a 0 ⟨.inl rfl,rfl⟩
        have l := u v 0 ⟨.inr rfl,rfl⟩
        exact ⟨p.line j,fun _ => ⟨le_rfl,.inr (.inl ⟨a,ha,v,hv,e,by unfold Pass; omega,
          by unfold Pass; omega⟩)⟩⟩
      | gen a ha e =>
        have := u a 0 ⟨rfl,rfl⟩
        exact ⟨p.line j,fun _ => ⟨le_rfl,.inr (.inr (.inl ⟨a,ha,e,by unfold Pass; omega⟩))⟩⟩
      | copy a ha e =>
        have := u a 0 ⟨rfl,rfl⟩
        exact ⟨p.line j,fun _ => ⟨le_rfl,.inr (.inr (.inr (.inl ⟨a,ha,e,by unfold Pass; omega⟩)))⟩⟩
      | subst a ha b e pay =>
        have g : Charge d t j a b := by
          by_cases v : offset b = 0
          · exact .inl v
          · exact .inr (u _ _ ⟨rfl,v,rfl⟩)
        exact ⟨b,fun _ => ⟨pay,.inr (.inr (.inr (.inr ⟨a,ha,e,g⟩)))⟩⟩
    · exact ⟨p.line j,fun v => absurd v hj⟩
  choose b h using h
  exact ⟨d,t,b,fun i _ => ⟨bd i,bt i⟩,h⟩

end Plan
end MetaGrowth.Hardy.PA.PredicateRule
