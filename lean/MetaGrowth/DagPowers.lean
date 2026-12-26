import MetaGrowth.DagBounded

/-!
# Exact integer powers for the sharing spectrum

An exponent in [0,1] is represented by rational upper bounds p/q in
that interval, including 1. Only their infimum matters. For example
the complete set of rational upper bounds of a real exponent works,
without requiring any computability of that real. All comparisons use
natural powers. The rational specialization is proved separately.
-/
namespace MetaGrowth.Hardy.PA.Dag.Spectrum

structure Rate where
  upper : ℕ → ℕ → Prop
  top : upper 1 1
  valid : ∀ {p q}, upper p q → 1 ≤ q ∧ p ≤ q

variable (a : Rate)

/-- The exact test b ≤ d^α. -/
def Allows (d b : ℕ) := ∀ p q, a.upper p q → b^q ≤ d^p

/-- The exact test n² ≤ d^(1+α). -/
def Fits (d n : ℕ) := ∀ p q, a.upper p q → (n*n)^q ≤ d^(q+p)

theorem fits_mono {a : Rate} {d t n : ℕ} (h : Fits a d n) (e : d ≤ t) : Fits a t n :=
  fun p q r => (h p q r).trans (Nat.pow_le_pow_left e _)

theorem fits_size {a : Rate} {d n : ℕ} (h : Fits a d n) : n ≤ d := by
  have hh := h 1 1 a.top
  rw [pow_one,show 1+1 = 2 from rfl, pow_two] at hh
  exact (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp (by simpa only [pow_two] using hh)

theorem fits_square {d n : ℕ} (e : n*n ≤ d) : Fits a d n := by
  intro p q r
  by_cases h : 0 < d
  · exact (Nat.pow_le_pow_left e q).trans (Nat.pow_le_pow_right h (by omega))
  · have := (a.valid r).1
    have dz : d = 0 := by omega
    rw [show n*n = 0 by omega,dz,zero_pow (by omega : q ≠ 0)]
    exact Nat.zero_le _

/-- Greatest natural satisfying a downward closed, bounded predicate. -/
private theorem last_exists (P : ℕ → Prop) (z : P 0)
    (lo : ∀ i j, i ≤ j → P j → P i) (h : ∃ n, ¬ P n) :
    ∃ k, P k ∧ ¬ P (k+1) ∧ ∀ n, P n → n ≤ k := by
  classical
  let m := Nat.find h
  have bad : ¬P m := Nat.find_spec h
  have pos : 0 < m := Nat.pos_of_ne_zero (fun e => bad (e.symm ▸ z))
  refine ⟨m-1,?_,by rw [Nat.sub_add_cancel pos]; exact bad,?_⟩
  · exact of_not_not (Nat.find_min h (show m-1 < m by omega))
  · intro n hn
    by_contra! e
    exact bad (lo m n (by omega) hn)

theorem cap_exists (d : ℕ) : ∃ k, Allows a d k ∧ ¬ Allows a d (k+1) ∧
    ∀ b, Allows a d b → b ≤ k := by
  apply last_exists
  · intro p q r
    rw [zero_pow (by have := (a.valid r).1; omega : q ≠ 0)]
    exact Nat.zero_le _
  · intro i j e h p q r
    exact (Nat.pow_le_pow_left e q).trans (h p q r)
  · refine ⟨d+1,fun h => ?_⟩
    have := h 1 1 a.top
    simp at this

theorem height_exists (d : ℕ) : ∃ k, Fits a d k ∧ ¬ Fits a d (k+1) ∧
    ∀ n, Fits a d n → n ≤ k := by
  apply last_exists
  · exact fits_square a (by simp)
  · intro i j e h p q r
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul e e) q).trans (h p q r)
  · exact ⟨d+1,fun h => Nat.not_succ_le_self _ (fits_size h)⟩

/-- floor(d^α). The argument d is the graph record count, excluding labels. -/
noncomputable def cap (d : ℕ) := (cap_exists a d).choose

/-- floor(L^((1+α)/2)). -/
noncomputable def height (L : ℕ) := (height_exists a L).choose

/-- ceil(n^(2/(1+α))). -/
noncomputable def target (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ t, Fits a t n from ⟨n*n,fits_square a le_rfl⟩)

theorem target_fits (n : ℕ) : Fits a (target a n) n := by
  classical
  exact Nat.find_spec (show ∃ t, Fits a t n from ⟨n*n,fits_square a le_rfl⟩)

theorem target_le {a : Rate} {n d : ℕ} : target a n ≤ d ↔ Fits a d n := by
  classical
  exact ⟨fits_mono (target_fits a n),fun h =>
    Nat.find_min' (show ∃ t, Fits a t n from ⟨n*n,fits_square a le_rfl⟩) h⟩

theorem le_cap {a : Rate} {b d : ℕ} : b ≤ cap a d ↔ Allows a d b :=
  ⟨fun h p q r => (Nat.pow_le_pow_left h q).trans ((cap_exists a d).choose_spec.1 p q r),
   (cap_exists a d).choose_spec.2.2 b⟩

theorem cap_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ cap a d := by
  apply le_cap.mpr
  intro p q _
  rw [one_pow]
  exact Nat.one_le_pow _ _ hd

theorem cap_mono : Monotone (cap a) := by
  intro d t e
  apply le_cap.mpr
  intro p q r
  exact ((cap_exists a d).choose_spec.1 p q r).trans (Nat.pow_le_pow_left e _)

theorem le_height {a : Rate} {n d : ℕ} : n ≤ height a d ↔ Fits a d n :=
  ⟨fun h p q r => (Nat.pow_le_pow_left (Nat.mul_le_mul h h) q).trans
    ((height_exists a d).choose_spec.1 p q r), (height_exists a d).choose_spec.2.2 n⟩

theorem height_mono : Monotone (height a) := by
  intro d t e
  exact le_height.mpr (fits_mono ((height_exists a d).choose_spec.1) e)

/-- A rational rate uses the entire upper interval. -/
def rational (p q : ℕ) (_hq : 1 ≤ q) (hp : p ≤ q) : Rate where
  upper u v := 1 ≤ v ∧ u ≤ v ∧ p*v ≤ u*q
  top := ⟨le_rfl,le_rfl,by simpa using hp⟩
  valid h := ⟨h.1,h.2.1⟩

theorem change_power {x d p q u v : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (e : p*v ≤ u*q) (h : x^q ≤ d^p) : x^v ≤ d^u := by
  apply (Nat.pow_le_pow_iff_left (by omega : q ≠ 0)).mp
  rw [← pow_mul x,Nat.mul_comm v q,pow_mul x,← pow_mul d]
  exact (Nat.pow_le_pow_left h v).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right hd e)

theorem rational_cap {p q : ℕ} (hq : 1 ≤ q) (hp : p ≤ q) {d b : ℕ} (hd : 1 ≤ d) :
    b ≤ cap (rational p q hq hp) d ↔ b^q ≤ d^p := by
  rw [le_cap]
  exact ⟨fun h => h p q ⟨hq,hp,le_rfl⟩,fun h _ _ r => change_power hd hq r.2.2 h⟩

theorem rational_fits {p q : ℕ} (hq : 1 ≤ q) (hp : p ≤ q) {d n : ℕ} (hd : 1 ≤ d) :
    Fits (rational p q hq hp) d n ↔ (n*n)^q ≤ d^(q+p) := by
  refine ⟨fun h => h p q ⟨hq,hp,le_rfl⟩,?_⟩
  intro h u v r
  apply change_power hd hq _ h
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm q v]
  exact Nat.add_le_add_left r.2.2 _

end MetaGrowth.Hardy.PA.Dag.Spectrum
