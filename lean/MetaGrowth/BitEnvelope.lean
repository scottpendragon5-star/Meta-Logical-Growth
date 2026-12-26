import MetaGrowth.BitGeneral

/-! Bit envelopes and comparison at a common witness threshold. -/
namespace MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
open Build Spectrum Fm
noncomputable section

variable {m u : Mode} {f g : ℕ → ℕ} {n d k L : ℕ}

def Limits (m : Mode) (f : ℕ → ℕ) (L v : ℕ) :=
  1 ≤ v ∧ ∀ (δ : Fm) (p : Book) (t : Table), Eligible δ p →
    Reads t p (f t.d) → bits t m p ≤ L → ∃ z < v, sat δ (scons z (fun _ => 0))

theorem finite (m : Mode) (h : General.Rule f) (L : ℕ) :
    ∃ v, Limits m f L v := by
  let n := 2860*L+1
  refine ⟨Fe0 n,fe_pos (Nat.succ_pos _),fun δ p t e w a => ?_⟩
  by_contra! bad
  have r : Reaches δ n := fun z hz => le_of_not_gt fun lt => bad z lt hz
  have k := lower_all h (show bits t m p ∈ costs m f n from ⟨_,_,_,e,r,w,rfl⟩)
  have := index_le m h n
  unfold n at *
  omega

def G (m : Mode) (h : General.Rule f) (L : ℕ) := by
  classical
  exact Nat.find (finite m h L)

theorem limits_iff (h : General.Rule f) : G m h L ≤ k ↔ Limits m f L k := by
  classical
  refine ⟨fun a => ?_,Nat.find_min' (finite m h L)⟩
  have v : Limits m f L (G m h L) := Nat.find_spec (finite m h L)
  refine ⟨v.1.trans a,fun δ p t e w b => ?_⟩
  obtain ⟨z,hz,r⟩ := v.2 δ p t e w b
  exact ⟨z,hz.trans_le a,r⟩

theorem crossing (h : General.Rule f) (hn : 1 ≤ n) :
    Fe0 n < G m h L ↔ ∃ k ∈ costs m f n, k ≤ L := by
  constructor
  · intro a
    by_contra bad
    apply a.not_ge
    refine (limits_iff h).mpr ⟨fe_pos hn,fun δ p t e w b => ?_⟩
    by_contra! v
    exact bad ⟨_,⟨_,_,_,e,fun z hz => le_of_not_gt fun lt => v z lt hz,w,rfl⟩,b⟩
  · rintro ⟨k,⟨δ,p,t,e,r,w,rfl⟩,b⟩
    apply lt_of_not_ge
    intro a
    obtain ⟨z,hz,v⟩ := ((limits_iff h).mp a).2 δ p t e w b
    exact hz.not_ge (r z v)

theorem necessary (h : General.Rule f) (hn : 1 ≤ n) (v : Fe0 n < G m h L) :
    scale m h n ≤ 2860*L := by
  obtain ⟨k,hk,b⟩ := (crossing h hn).mp v
  exact (lower_all h hk).trans (Nat.mul_le_mul_left _ b)

theorem sufficient :
    ∃ A : ℕ, ∀ (m : Mode) {f : ℕ → ℕ} (h : General.Rule f) {n L : ℕ},
      1 ≤ n → A*scale m h n ≤ L → Fe0 n < G m h L := by
  obtain ⟨A,v⟩ := family
  refine ⟨A,fun m {f} h {n L} hn e => (crossing h hn).mpr ?_⟩
  obtain ⟨k,hk,b⟩ := v m h n hn
  exact ⟨k,hk,b.trans e⟩

theorem width_factor (m : Mode) {x y k : ℕ} (e : x ≤ 2^k*y) :
    rate m x ≤ k+rate m y := by
  cases m with
  | relative => exact Nat.le_add_left _ _
  | fixed =>
    by_cases hx : x = 0
    · simp [rate,width,hx]; omega
    change x.log2+1 ≤ k+(y.log2+1)
    apply (Nat.log2_lt hx).mpr
    rw [pow_add]
    exact e.trans_lt (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.one_le_two_pow))

theorem ratio (m : Mode) (hd : 1 ≤ d) (e : d ≤ L) :
    d*rate m (256*L) ≤ 12*L*rate m d := by
  have a : L ≤ 2^(L/d)*d := by
    have b := Nat.lt_mul_div_succ L hd
    rw [Nat.mul_comm d] at b
    exact b.le.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := L/d)))
  have b := width_factor m (show 256*L ≤ 2^(8+L/d)*d by
    rw [pow_add,Nat.mul_assoc]; exact Nat.mul_le_mul_left 256 a)
  have u := Nat.le_mul_of_pos_right L (positive m d)
  refine (Nat.mul_le_mul_left d b).trans ?_
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm d 8,Nat.mul_assoc 12]
  have := Nat.mul_div_le L d
  have := Nat.mul_le_mul_right (rate m d) e
  omega

/-- Fixed mode divides the usable field count by the width. The
sharing rule still sees the full table size. -/
def height (m : Mode) (f : ℕ → ℕ) (L : ℕ) :=
  min (L/rate m L) (Nat.sqrt (L*f L/rate m L))

theorem le_height : n ≤ height m f L ↔
    n*rate m L ≤ L ∧ n*n*rate m L ≤ L*f L := by
  rw [height,le_min_iff,Nat.le_sqrt,Nat.le_div_iff_mul_le (positive m L),
    Nat.le_div_iff_mul_le (positive m L)]

theorem height_scale (m : Mode) (h : General.Rule f) (L : ℕ) :
    scale m h (height m f L) ≤ 2*L := by
  let n := height m f L
  obtain ⟨a,b⟩ := le_height.mp (le_refl n)
  have c : n ≤ L := (Nat.le_mul_of_pos_right _ (positive m L)).trans a
  by_cases e : L = 0
  · have z : n = 0 := by omega
    apply (scale_le h).mpr
    change Fits m f (2*L) n
    simp [Fits,z]
  have w := width_factor m (show n+1 ≤ 2^1*L by omega)
  have v : rate m (n+1) ≤ 2*rate m L := by have := positive m L; omega
  apply (scale_le h).mpr
  constructor
  · exact (Nat.mul_le_mul_left n v).trans (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 2 a)
  · refine (Nat.mul_le_mul_left (n*n) v).trans ?_
    rw [Nat.mul_left_comm, Nat.mul_assoc 2 L]
    exact Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ (h.mono (by omega))))

theorem scale_height (h : General.Rule f) (hn : 1 ≤ n) (e : scale m h n ≤ L) :
    2*n ≤ height m f (256*L) := by
  let d := scale m h n
  let r := rate m (n+1)
  let w := rate m (256*L)
  have hd : 1 ≤ d := hn.trans (index_le _ _ _)
  have a : d*w ≤ 36*L*r := by
    refine (ratio m hd e).trans ((Nat.mul_le_mul_left _ (rate_scale m h n)).trans_eq ?_)
    unfold r; ring
  obtain ⟨b,c⟩ := fits m h n
  have hr : 1 ≤ r := positive _ _
  have v := h.mono (show d ≤ 256*L from e.trans (by omega))
  apply le_height.mpr
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ = 2*(n*r*w) := by unfold w; ring
      _ ≤ 2*(36*L*r) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ b).trans a)
      _ ≤ _ := by rw [Nat.mul_assoc 36,Nat.mul_assoc 256]; omega
  · apply Nat.le_of_mul_le_mul_right _ hr
    calc
      _ = 4*(n*n*r*w) := by unfold w; ring
      _ ≤ 4*(d*f d*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ c)
      _ = 4*(d*w*f d) := by ring
      _ ≤ 4*(36*L*r*f (256*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a v)
      _ = 144*(L*f (256*L)*r) := by ring
      _ ≤ _ := by rw [← Nat.mul_assoc 144,← Nat.mul_assoc 144]
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

def calibrated (m : Mode) (f : ℕ → ℕ) (L : ℕ) := Fe0 (height m f L)

theorem growth (m : Mode) (h : General.Rule f) :
    Compare (G m h) (calibrated m f) ∧ Compare (calibrated m f) (G m h) := by
  obtain ⟨A,v⟩ := sufficient
  constructor
  · refine ⟨256*2860,512,fun L => ?_⟩
    let n := height m f (256*2860*L+512)
    have hn : 1 ≤ n := by
      have a := (scale_le h).mpr (fits_big m h 1)
      have := rate_small m 1
      have b : scale m h 1 ≤ 2860*L+2 := by omega
      have c := scale_height h le_rfl b
      rw [show 256*(2860*L+2) = 256*2860*L+512 by ring] at c
      exact (by omega : 1 ≤ 2*1).trans c
    apply le_of_not_gt
    intro bad
    have a : scale m h n ≤ 2860*L := necessary h hn bad
    have z := scale_height h hn (a.trans (show 2860*L ≤ 2860*L+2 by omega))
    rw [show 256*(2860*L+2) = 256*2860*L+512 by ring] at z
    change 2*n ≤ n at z
    omega
  · refine ⟨A*2,A*2,fun L => ?_⟩
    let n := max 1 (height m f L)
    refine (fe_strict.monotone (le_max_right 1 (height m f L))).trans
      (v m h (le_max_left _ _) ?_).le
    rw [Nat.mul_assoc,← Nat.mul_add]
    apply Nat.mul_le_mul_left
    rcases le_total 1 (height m f L) with e|e
    · rw [max_eq_right e]; exact (height_scale m h L).trans (by omega)
    · rw [max_eq_left e]
      have := rate_small m 1
      exact ((scale_le h).mpr (fits_big m h 1)).trans (by omega)


/-- A common witness index compares arbitrary sharing functions and
even different reference formats. The additive shift is absorbed by
the positive minimum scale. -/
theorem compare_scale (h : General.Rule f) (g' : General.Rule g) :
    Compare (G m h) (G u g') ↔ ∃ C : ℕ, ∀ n, 1 ≤ n → scale u g' n ≤ C*scale m h n := by
  obtain ⟨A,v⟩ := sufficient
  constructor
  · rintro ⟨c,d,e⟩
    refine ⟨2860*(c*A+d),fun n hn => ?_⟩
    have b := necessary g' hn ((v m h hn le_rfl).trans_le (e _))
    refine b.trans ?_
    rw [Nat.mul_assoc 2860, Nat.add_mul,Nat.mul_assoc c]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right d
      (hn.trans (index_le _ _ _))) _)
  · rintro ⟨C,e⟩
    refine (growth m h).1.trans ⟨A*C*2,A*C*2,fun L => ?_⟩
    refine (fe_strict.monotone (le_max_right 1 (height m f L))).trans
      (v u g' (le_max_left _ _) ?_).le
    refine (Nat.mul_le_mul_left A (e _ (le_max_left _ _))).trans ?_
    rw [Nat.mul_assoc (A*C),← Nat.mul_add,← Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rcases le_total 1 (height m f L) with a|a
    · rw [max_eq_right a]; exact (height_scale m h L).trans (by omega)
    · rw [max_eq_left a]
      have := rate_small m 1
      exact ((scale_le h).mpr (fits_big m h 1)).trans (by omega)

end
end MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
