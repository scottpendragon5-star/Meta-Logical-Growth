import MetaGrowth.DagEnvelope
import MetaGrowth.DagWiring

/-!
# Strict separation of growth rates

Two rates are separated when some rational upper bound of the first
lies strictly below a rational lower bound of the second. This is the
strict order on the infima, expressed entirely by integer inequalities.
-/
namespace MetaGrowth.Hardy.PA.Dag.Spectrum

def Gap (a b : Rate) :=
  ∃ p q r s : ℕ, a.upper p q ∧ 1 ≤ s ∧ p*s < r*q ∧
    ∀ u v, b.upper u v → r*v ≤ u*s

variable {a b : Rate}

theorem gap_rational {p q r s : ℕ} (hq : 1 ≤ q) (hp : p ≤ q) (hs : 1 ≤ s)
    (hr : r ≤ s) (h : p*s < r*q) :
    Gap (rational p q hq hp) (rational r s hs hr) :=
  ⟨p,q,r,s,⟨hq,hp,le_rfl⟩,hs,h,fun _ _ g => g.2.2⟩

theorem cap_order (h : Gap a b) {d : ℕ} (hd : 1 ≤ d) : cap a d ≤ cap b d := by
  obtain ⟨p,q,r,s,hp,hs,lt,hb⟩ := h
  have h1 := le_cap.mp (le_refl (cap a d)) p q hp
  have h2 : cap a d ^ s ≤ d ^ r := change_power hd (a.valid hp).1 lt.le h1
  exact le_cap.mpr (fun u v g => change_power hd hs (hb u v g) h2)

theorem envelope_order (h : Gap a b) (L : ℕ) : G a L ≤ G b L := by
  have f : Limits b L (G b L) := limits_iff.mp le_rfl
  refine limits_iff.mpr ⟨f.1,fun δ p s e m c => ?_⟩
  have hd : 1 ≤ cost s p := Nat.le_trans e.2.2.1 (Nat.le_add_left _ _)
  exact f.2 δ p s e (m.mono (cap_order h hd)) c

/-- At L = t^(2qs), multiplying L by C moves the first height by
at most a factor C. This avoids taking real logarithms. -/
theorem height_upper {p q : ℕ} (h : a.upper p q) (s t C M : ℕ)
    (hc : 1 ≤ C) (hm : M ≤ C*t^(2*q*s)) :
    height a M ≤ C*t^(s*(q+p)) := by
  obtain ⟨hq,hp⟩ := a.valid h
  apply (Nat.pow_le_pow_iff_left (by omega : 2*q ≠ 0)).mp
  rw [pow_mul (height a M),pow_two]
  have bound := le_height.mp (le_refl (height a M)) p q h
  refine bound.trans ((Nat.pow_le_pow_left hm (q+p)).trans ?_)
  rw [mul_pow,mul_pow C _ (2*q),← pow_mul,← pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hc (by omega))
    (by rw [show 2*q*s*(q+p) = s*(q+p)*(2*q) by ring])

theorem height_lower {r s : ℕ} (hs : 1 ≤ s)
    (h : ∀ u v, b.upper u v → r*v ≤ u*s) (q t : ℕ) (ht : 1 ≤ t) :
    t^(q*(s+r)) ≤ height b (t^(2*q*s)) := by
  apply le_height.mpr
  intro u v g
  have h1 : (t^(q*(s+r))*t^(q*(s+r)))^s ≤ (t^(2*q*s))^(s+r) := by
    rw [← pow_two,← pow_mul,← pow_mul,← pow_mul]
    exact le_of_eq (congrArg (fun i : ℕ => t^i) (by ring))
  apply change_power (Nat.one_le_pow _ _ ht) hs _ h1
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm s v]
  exact Nat.add_le_add_left (h u v g) _

theorem power_gap (h : Gap a b) (c d : ℕ) :
    ∃ L, calibrated a (c*L+d) < calibrated b L := by
  obtain ⟨p,q,r,s,hp,hs,lt,hb⟩ := h
  let t := c+d+2
  let L := t^(2*q*s)
  have ht : 1 ≤ t := by unfold t; omega
  have hl : 1 ≤ L := Nat.one_le_pow _ _ ht
  have hm : c*L+d ≤ (c+d+1)*L := by
    have := Nat.le_mul_of_pos_right d hl
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  refine ⟨L, fe_strict ?_⟩
  refine (height_upper hp s t (c+d+1) _ (by omega) hm).trans_lt ?_
  refine lt_of_lt_of_le ?_ (height_lower hs hb q t ht)
  have ex : s*(q+p)+1 ≤ q*(s+r) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm s q,Nat.mul_comm s p,Nat.mul_comm q r]
    omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right ht ex)
  rw [pow_succ,Nat.mul_comm _ t]
  exact Nat.mul_lt_mul_of_pos_right (show c+d+1 < t by unfold t; omega)
    (Nat.one_le_pow _ _ ht)

theorem Compare.trans {f g h : ℕ → ℕ} (x : Compare f g) (y : Compare g h) :
    Compare f h := by
  obtain ⟨c,d,hc⟩ := x
  obtain ⟨u,v,hu⟩ := y
  refine ⟨u*c,u*d+v,fun i => (hc i).trans ((hu _).trans ?_)⟩
  exact le_of_eq (congrArg h (by ring))

theorem strict_spectrum (h : Gap a b) :
    Compare (G a) (G b) ∧ ¬ Compare (G b) (G a) := by
  refine ⟨⟨1,0,fun L => by simpa using envelope_order h L⟩,?_⟩
  intro e
  obtain ⟨c,d,he⟩ := ((growth_spectrum b).2.trans e).trans (growth_spectrum a).1
  obtain ⟨L,hl⟩ := power_gap h c d
  exact (Nat.not_le_of_lt hl) (he L)

/-- All rational exponents α in [0,1], with an exact strict ordering. -/
theorem rational_separation {p q r s : ℕ} (hq : 1 ≤ q) (hp : p ≤ q)
    (hs : 1 ≤ s) (hr : r ≤ s) (h : p*s < r*q) :
    Compare (G (rational p q hq hp)) (G (rational r s hs hr)) ∧
    ¬ Compare (G (rational r s hs hr)) (G (rational p q hq hp)) :=
  strict_spectrum (gap_rational hq hp hs hr h)

/-- A concrete infinite chain with αᵢ = i/(i+1). -/
def chain (i : ℕ) := rational i (i+1) (by omega) (by omega)

theorem infinite_chain {i j : ℕ} (e : i < j) :
    Compare (G (chain i)) (G (chain j)) ∧ ¬ Compare (G (chain j)) (G (chain i)) := by
  apply rational_separation
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_comm j i]
  omega

def full := rational 1 1 le_rfl le_rfl

theorem unit_cap {d : ℕ} (hd : 1 ≤ d) : cap (chain 0) d = 1 := by
  refine le_antisymm ?_ (cap_pos _ hd)
  have e := (rational_cap (p := 0) (q := 1) le_rfl (by decide) hd
    (b := cap (chain 0) d)).mp le_rfl
  simpa using e

theorem full_cap {d : ℕ} (hd : 1 ≤ d) : cap full d = d := by
  have e (b : ℕ) : b ≤ cap full d ↔ b ≤ d := by
    simpa [full] using (rational_cap (p := 1) (q := 1) le_rfl le_rfl hd (b := b))
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

theorem unit_height (L n : ℕ) : n ≤ height (chain 0) L ↔ n*n ≤ L := by
  rw [le_height]
  constructor
  · intro h
    have e := h 0 1 ⟨le_rfl,by decide,by decide⟩
    simpa using e
  · exact fits_square _

theorem full_height (L : ℕ) : height full L = L := by
  refine le_antisymm (fits_size (le_height.mp le_rfl)) (le_height.mpr ?_)
  by_cases h : L = 0
  · subst L; exact fits_square _ le_rfl
  · exact (rational_fits le_rfl le_rfl (by omega : 1 ≤ L)).mpr (by simp [pow_two])

theorem full_costs (n : ℕ) : priced (cap full) n = Dag.costs n := by
  ext k
  constructor
  · intro hk
    obtain ⟨δ,p,g,⟨hb,hv,hp,hl⟩,h,e,r⟩ := (priced_iff _ _ _).mp hk
    exact ⟨δ,p,g,h.reads,hb,hv,hp,hl,e,r⟩
  · rintro ⟨δ,p,g,hg,hb,hv,hp,hl,rfl,r⟩
    obtain ⟨s,hs,e⟩ := (graph_iff p _).mp ⟨g,hg,rfl⟩
    have l : p.L ≤ cost s p := Nat.le_add_left _ _
    rw [show g.cost = structural s p from e.symm]
    refine ⟨δ,p,s,⟨hb,hv,hp,hl⟩,⟨hs,fun _ _ => true,⟨?_,?_⟩,?_⟩,rfl,r⟩
    · have v (t : List Node) : view (fun _ => true) t = t := by
        induction t <;> simp [view, *]
      intro j hj
      rw [v]
      exact ⟨hs.1,hs.2 _ hj⟩
    · intro i _
      rw [full_cap (by omega : 1 ≤ cost s p)]
      simpa using l
    · have h : Coherent (fun _ _ => true) (s ++ []) :=
        coherent_append hs.1 (by trivial) (fun _ _ _ _ _ _ _ => rfl)
      simpa using h

end MetaGrowth.Hardy.PA.Dag.Spectrum
