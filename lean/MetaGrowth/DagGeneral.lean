import MetaGrowth.DagThreshold
import MetaGrowth.DagWiring
import Mathlib.Data.Nat.Sqrt

/-!
# The general sharing function theorem

For a positive nondecreasing cap f, the minimum structural price is
uniformly comparable with the least d ≥ n satisfying n² ≤ d f(d).
The cap sees the record count, not the cost of binary variable labels.
A construction at index 32n handles even abrupt jumps in f.
-/
namespace MetaGrowth.Hardy.PA.Dag.General
open Build Spectrum

structure Rule (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  positive : 1 ≤ f 1

variable {f : ℕ → ℕ} {n d k : ℕ}

theorem Rule.pos (h : Rule f) (hd : 1 ≤ d) : 1 ≤ f d :=
  h.positive.trans (h.mono hd)

def Fits (f : ℕ → ℕ) (d n : ℕ) := n ≤ d ∧ n*n ≤ d*f d

theorem square_fits (h : Rule f) (n : ℕ) : Fits f (n*n) n := by
  by_cases e : n = 0
  · simp [Fits,e]
  have p : 1 ≤ n := by omega
  have l := Nat.le_mul_of_pos_right n p
  exact ⟨l,Nat.le_mul_of_pos_right _ (h.pos (p.trans l))⟩

theorem exists_fit (h : Rule f) (n : ℕ) : ∃ t, Fits f t n :=
  ⟨n*n,square_fits h n⟩

noncomputable def scale (h : Rule f) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_fit h n)

theorem scale_least (h : Rule f) (n : ℕ) :
    IsLeast {t | Fits f t n} (scale h n) := by
  classical
  exact ⟨Nat.find_spec (exists_fit h n),fun _ e => Nat.find_min' (exists_fit h n) e⟩

theorem scale_le (h : Rule f) : scale h n ≤ d ↔ Fits f d n := by
  refine ⟨fun e => ?_,fun r => (scale_least h n).2 r⟩
  obtain ⟨hn,hp⟩ := (scale_least h n).1
  exact ⟨hn.trans e,hp.trans (Nat.mul_le_mul e (h.mono e))⟩

/-- Even without charging variable labels, the record count must be
at least a 1/256 fraction of the inverse scale. -/
theorem record_lower (h : Rule f) {δ : Fm} {p : Book} {s : List Node}
    (e : Eligible δ p) (m : Shared s p (f (cost s p))) (r : Reaches δ n) :
    scale h n ≤ 256 * cost s p := by
  let d := cost s p
  have hd : 1 ≤ d := Nat.le_trans e.2.2.1 (Nat.le_add_left _ _)
  have lin : n < 2*d+4 := linear_lower m.1 δ e.1 e.2.2.1 e.2.2.2 n r
  by_cases hn : 32 ≤ n
  · have q : n*n < 256*(f d*d) := (m.lower (h.pos hd) hn e r).2
    apply (scale_le h).mpr
    refine ⟨by change n ≤ 256*d; omega, q.le.trans ?_⟩
    rw [Nat.mul_comm (f d),← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (h.mono (show d ≤ 256*d by omega))
  · have z := Nat.mul_le_mul_right n (show n ≤ 32 by omega)
    exact ((scale_le h).mpr (square_fits h n)).trans (show n*n ≤ 256*d by omega)

theorem lower (h : Rule f) (e : k ∈ priced f n) : scale h n ≤ 256*k := by
  obtain ⟨δ,p,s,w,m,rfl,r⟩ := e
  exact (record_lower h w m r).trans (Nat.mul_le_mul_left _ (cost_le _ _))

/-- Restrict the finite-cap construction to the amount of sharing
needed at t. Using f(t) directly could overshoot by an arbitrary factor. -/
theorem choose_batch (h : Rule f) (hn : 1 ≤ n) :
    ∃ b, 1 ≤ b ∧ b ≤ f (scale h n) ∧
      b*scale h n ≤ n*n ∧ n*n ≤ 2*(b*scale h n) := by
  let t := scale h n
  have fit : Fits f t n := (scale_least h n).1
  have ht : 1 ≤ t := hn.trans fit.1
  have ts : t ≤ n*n := (scale_le h).mpr (square_fits h n)
  let b := n*n/t
  have hb : 1 ≤ b := (Nat.le_div_iff_mul_le ht).mpr (by simpa using ts)
  have lo : b*t ≤ n*n := Nat.div_mul_le_self _ _
  have hi := Nat.lt_mul_div_succ (n*n) ht
  rw [Nat.mul_comm t, Nat.succ_mul] at hi
  have bt : t ≤ b*t := Nat.le_mul_of_pos_left _ hb
  exact ⟨b,hb,Nat.le_of_mul_le_mul_right (lo.trans
    (fit.2.trans_eq (Nat.mul_comm _ _))) ht,lo,by
      change n*n < b*t+t at hi
      change n*n ≤ 2*(b*t)
      omega⟩

/-- Construct a real proof for the larger threshold. The finite-cap
lower bound forces its own record count above t, so it qualifies under
f without adding any padding. The larger threshold also reaches n. -/
theorem general_family :
    ∃ A : ℕ, ∀ {f : ℕ → ℕ} (h : Rule f) (n : ℕ), 1 ≤ n →
      ∃ (s : List Node) (p : Book), Eligible (History.delta (32*n)) p ∧
        Reaches (History.delta (32*n)) n ∧ Shared s p (f (cost s p)) ∧
        scale h n < cost s p ∧ structural s p ≤ A * scale h n := by
  obtain ⟨C,hC⟩ := bounded_family
  refine ⟨C*2080,fun {f} h n hn => ?_⟩
  let t := scale h n
  have nt : n ≤ t := (scale_least h n).1.1
  obtain ⟨b,hb,hf,lo,hi⟩ := choose_batch h hn
  obtain ⟨s,p,e,r,m,v⟩ := hC b (32*n) hb (by omega)
  have enough : t < cost s p := by
    have q := (m.lower hb (by omega : 32 ≤ 32*n) e r).2
    rw [show 32*n*(32*n) = 1024*(n*n) by ring] at q
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    exact lt_of_le_of_lt lo (by omega)
  refine ⟨s,p,e,fun z hz => (fe_strict.monotone (by omega : n ≤ 32*n)).trans (r z hz),
    m.mono (hf.trans (h.mono enough.le)),enough,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hb
  refine v.trans ?_
  calc
    _ = C*(32*(b*n)+1024*(n*n)) := by ring
    _ ≤ C*(32*(b*t)+1024*(2*(b*t))) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b nt)) (Nat.mul_le_mul_left _ hi))
    _ = b*(C*2080*t) := by ring

/-- The constants and the starting index are independent of f. -/
theorem general_budget :
    ∃ A : ℕ, ∀ {f : ℕ → ℕ} (h : Rule f) (n : ℕ), 1 ≤ n →
      ∃ k, IsLeast (priced f n) k ∧ scale h n ≤ 256*k ∧ k ≤ A*scale h n := by
  classical
  obtain ⟨A,hA⟩ := general_family
  refine ⟨A,fun {f} h n hn => ?_⟩
  obtain ⟨s,p,e,r,m,_,v⟩ := hA h n hn
  have hm : structural s p ∈ priced f n := ⟨_,p,s,e,m,rfl,r⟩
  have ex : ∃ k, k ∈ priced f n := ⟨_,hm⟩
  exact ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ g => Nat.find_min' ex g⟩,
    lower h (Nat.find_spec ex),(Nat.find_min' ex hm).trans v⟩

/-- The inverse parameter is capped at L even if f(L) is much larger. -/
def height (f : ℕ → ℕ) (L : ℕ) := min L (Nat.sqrt (L*f L))

theorem le_height : n ≤ height f d ↔ Fits f d n := by
  rw [height,le_min_iff,Nat.le_sqrt,Fits]

theorem inverse (h : Rule f) : scale h n ≤ d ↔ n ≤ height f d :=
  (scale_le h).trans le_height.symm

theorem height_mono (h : Rule f) : Monotone (height f) :=
  fun _ _ e => (inverse h).mp (((inverse h).mpr le_rfl).trans e)

theorem height_pos (h : Rule f) (hd : 1 ≤ d) : 1 ≤ height f d :=
  (inverse h).mp (((scale_le h).mpr (square_fits h 1)).trans hd)

theorem height_double (h : Rule f) (L : ℕ) : 2*height f L ≤ height f (4*L) := by
  have u : Fits f L (height f L) := le_height.mp le_rfl
  apply le_height.mpr
  refine ⟨by have := u.1; omega,?_⟩
  calc
    _ = 4*(height f L * height f L) := by ring
    _ ≤ 4*(L*f L) := Nat.mul_le_mul_left _ u.2
    _ ≤ 4*L*f (4*L) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (h.mono (by omega))

def calibration (f : ℕ → ℕ) (L : ℕ) := Fe0 (height f L)

/-- Uniform inverse bounds, including L = 0. -/
theorem general_growth_bounds :
    ∃ A : ℕ, ∀ {f : ℕ → ℕ}, Rule f → ∀ L : ℕ,
      calibration f L < G f (A*L + A) ∧ G f L ≤ calibration f (1024*L+1) := by
  obtain ⟨A,hA⟩ := general_budget
  refine ⟨A,fun {f} h L => ⟨?_,?_⟩⟩
  · let n := height f (L+1)
    have hn : 1 ≤ n := height_pos h (by omega)
    obtain ⟨k,hk,_,e⟩ := hA h n hn
    refine (fe_strict.monotone (height_mono h (Nat.le_succ L))).trans_lt ?_
    apply (crossing hn).mpr
    rw [← Nat.mul_succ]
    exact ⟨k,hk.1,e.trans (Nat.mul_le_mul_left _ ((inverse h).mpr le_rfl))⟩
  · let n := height f (1024*L+1)
    have hn : 1 ≤ n := height_pos h (by omega)
    have big : 2*height f (256*L) ≤ n :=
      (height_double h (256*L)).trans (height_mono h (by omega))
    apply le_of_not_gt
    intro bad
    obtain ⟨k,hk,e⟩ := (crossing (a := f) hn).mp bad
    have small : n ≤ height f (256*L) :=
      (inverse h).mp ((lower h hk).trans (Nat.mul_le_mul_left _ e))
    omega

theorem general_growth (h : Rule f) :
    Compare (G f) (calibration f) ∧ Compare (calibration f) (G f) := by
  obtain ⟨A,hA⟩ := general_growth_bounds
  exact ⟨⟨1024,1,fun L => (hA h L).2⟩,⟨A,A,fun L => (hA h L).1.le⟩⟩

/-- Compare two envelopes by comparing integer heights alone. -/
theorem compare_height {g : ℕ → ℕ} (hf : Rule f) (hg : Rule g) :
    Compare (G f) (G g) ↔ Compare (height f) (height g) := by
  obtain ⟨uf,lf⟩ := general_growth hf
  obtain ⟨ug,lg⟩ := general_growth hg
  constructor
  · intro e
    obtain ⟨c,d,h⟩ := (lf.trans e).trans ug
    refine ⟨c,d,fun L => le_of_not_gt fun bad => ?_⟩
    exact (Nat.not_le_of_lt (fe_strict bad)) (h L)
  · rintro ⟨c,d,h⟩
    exact uf.trans (Compare.trans (g := calibration g)
      ⟨c,d,fun L => fe_strict.monotone (h L)⟩ lg)

/-- Rescaling the input budget corresponds to an affine bound on
the values of the inverse scales, with the target n held fixed. -/
theorem compare_scale {g : ℕ → ℕ} (hf : Rule f) (hg : Rule g) :
    Compare (G f) (G g) ↔ ∃ c d : ℕ, ∀ n, scale hg n ≤ c*scale hf n+d := by
  rw [compare_height hf hg]
  constructor
  · rintro ⟨c,d,h⟩
    exact ⟨c,d,fun n => (inverse hg).mpr (((inverse hf).mp le_rfl).trans (h _))⟩
  · rintro ⟨c,d,h⟩
    refine ⟨c,d,fun L => (inverse hg).mp ((h _).trans ?_)⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((inverse hf).mpr le_rfl)) _

/-- Example: sharing switches from within-line to unrestricted at a
fixed record count. The inverse scale has an exact plateau at T. -/
def switchAt (T d : ℕ) := if d < T then 1 else d

theorem switch_rule (T : ℕ) : Rule (switchAt T) := by
  constructor
  · intro d e h
    unfold switchAt
    split_ifs <;> omega
  · simp [switchAt]

theorem switch_scale (T n : ℕ) :
    scale (switch_rule T) n = min (n*n) (max n T) := by
  apply le_antisymm
  · apply le_min
    · exact (scale_le (switch_rule T)).mpr (square_fits (switch_rule T) n)
    · apply (scale_le (switch_rule T)).mpr
      rw [Fits,switchAt,ite_eq_right (not_lt.mpr (le_max_right _ _))]
      exact ⟨le_max_left _ _,Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)⟩
  · have e : Fits (switchAt T) (scale (switch_rule T) n) n := (scale_least (switch_rule T) n).1
    obtain ⟨hn,h⟩ := e
    unfold switchAt at h
    split at h
    · rw [Nat.mul_one] at h
      exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (max_le hn (le_of_not_gt (by assumption)))

end MetaGrowth.Hardy.PA.Dag.General
