import MetaGrowth.DagBits
import MetaGrowth.DagGeneral

/-!
# Bit budgets with a cap determined by the physical table size

A spare zero record costs four bits and has no reference fields. It counts
toward the cap, so the table size and number of paid references must be
optimized separately. The target scale charges a width factor on the
left of each feasibility inequality, before applying the inverse.
-/
namespace MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
open Build Finset
noncomputable section

variable {m : Mode} {f : ℕ → ℕ} {n d k b : ℕ} {p : Book} {t : Table}

def Fits (m : Mode) (f : ℕ → ℕ) (d n : ℕ) :=
  n*rate m (n+1) ≤ d ∧ n*n*rate m (n+1) ≤ d*f d

theorem fits_big (m : Mode) (h : General.Rule f) (n : ℕ) :
    Fits m f (n*n*rate m (n+1)) n := by
  by_cases u : n = 0
  · simp [Fits,u]
  have a := Nat.le_mul_of_pos_right n (show 0 < n by omega)
  have v := Nat.le_mul_of_pos_right (n*n) (positive m (n+1))
  exact ⟨Nat.mul_le_mul_right _ a,Nat.le_mul_of_pos_right _ (h.pos (by omega))⟩

def scale (m : Mode) (h : General.Rule f) (n : ℕ) := by
  classical
  exact Nat.find (show ∃ d, Fits m f d n from ⟨_,fits_big m h n⟩)

theorem fits (m : Mode) (h : General.Rule f) (n : ℕ) : Fits m f (scale m h n) n := by
  classical
  exact Nat.find_spec (show ∃ d, Fits m f d n from ⟨_,fits_big m h n⟩)

theorem scale_le (h : General.Rule f) : scale m h n ≤ d ↔ Fits m f d n := by
  classical
  obtain ⟨a,c⟩ := fits m h n
  exact ⟨fun e => ⟨a.trans e,c.trans (Nat.mul_le_mul e (h.mono e))⟩,
    fun v => Nat.find_min' (show ∃ d, Fits m f d n from ⟨_,fits_big m h n⟩) v⟩

theorem index_le (m : Mode) (h : General.Rule f) (n : ℕ) : n ≤ scale m h n :=
  (Nat.le_mul_of_pos_right _ (positive _ _)).trans (fits m h n).1

theorem relative_scale (h : General.Rule f) (n : ℕ) :
    scale .relative h n = General.scale h n := by
  apply le_antisymm
  · rw [scale_le]; simpa [Fits,rate,General.Fits] using (General.scale_least h n).1
  · rw [General.scale_le]; simpa [Fits,rate,General.Fits] using fits .relative h n

theorem rate_mono (m : Mode) : Monotone (rate m) := by
  intro x y e
  cases m with
  | relative => exact le_rfl
  | fixed =>
    by_cases hx : x = 0
    · simp [rate,width,hx]
    exact Nat.succ_le_succ (Nat.le_of_lt_succ ((Nat.log2_lt hx).mpr
      (e.trans_lt Nat.lt_log2_self)))

theorem rate_small (m : Mode) (n : ℕ) : rate m (n+1) ≤ n+1 := by
  cases m with
  | relative => exact Nat.succ_pos _
  | fixed =>
    exact (Nat.log2_lt (Nat.succ_ne_zero n)).mpr Nat.lt_two_pow_self

theorem rate_scale (m : Mode) (h : General.Rule f) (n : ℕ) :
    rate m (scale m h n) ≤ 3*rate m (n+1) := by
  have v := (scale_le h).mpr (fits_big m h n)
  cases m with
  | relative => simp [rate]
  | fixed =>
    let d := scale .fixed h n
    by_cases e : d = 0
    · change width d ≤ 3*width (n+1)
      simp [width,e]; omega
    have a : n+1 < 2^width (n+1) := Nat.lt_log2_self
    have b : d ≤ (n+1)^3 := v.trans (by
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (rate_small _ _))
    change d.log2+1 ≤ 3*width (n+1)
    apply (Nat.log2_lt e).mpr
    rw [Nat.mul_comm, pow_mul]
    exact b.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mpr a)

def costs (m : Mode) (f : ℕ → ℕ) (n : ℕ) : Set ℕ := {k |
  ∃ (δ : Fm) (p : Book) (t : Table), Eligible δ p ∧ Reaches δ n ∧
    Reads t p (f t.d) ∧ bits t m p = k}

def streams (m : Mode) (f : ℕ → ℕ) (n : ℕ) : Set Codec.Word := {z |
  ∃ (δ : Fm) (p : Book) (t : Table) (a : ℕ → Codec.Record),
    Eligible δ p ∧ Reaches δ n ∧ Reads t p (f t.d) ∧ Codec.Physical t p a ∧
      Codec.encode m t.d (t.line 0) a = z}

theorem lengths (m : Mode) (f : ℕ → ℕ) (n : ℕ) :
    List.length '' streams m f n = costs m f n := by
  ext k
  constructor
  · rintro ⟨_,⟨δ,p,t,a,e,r,h,g,rfl⟩,rfl⟩
    exact ⟨δ,p,t,e,r,h,(Codec.exact_length m h g).symm⟩
  · rintro ⟨δ,p,t,e,r,h,rfl⟩
    obtain ⟨a,g⟩ := Codec.physical h
    exact ⟨_,⟨δ,p,t,a,e,r,h,g,rfl⟩,Codec.exact_length m h g⟩

theorem slots_le (t : Table) (m : Mode) (p : Book) : t.d ≤ bits t m p := by
  unfold bits; omega

theorem lower (h : General.Rule f) (hn : 32 ≤ n) (v : k ∈ costs m f n) :
    scale m h n ≤ 2860*k := by
  obtain ⟨δ,p,t,e,r,u,rfl⟩ := v
  have hd : 1 ≤ t.d := e.2.2.1.trans_le u.capacity.2
  have hb := h.pos hd
  have w := Bits.lower m hb hn (show bits t m p ∈ budgets m (f t.d) n from ⟨_,p,t,e,r,u,rfl⟩)
  have a := slots_le t m p
  have g := h.mono (show t.d ≤ 2860*bits t m p by omega)
  apply (scale_le h).mpr
  refine ⟨(Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans w,?_⟩
  calc
    _ ≤ (n+n*n/f t.d)*f t.d*rate m (n+1) := Nat.mul_le_mul_right _ (by
      have y := Nat.lt_mul_div_succ (n*n) hb
      rw [Nat.mul_comm (f t.d)] at y
      exact y.le.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = (n+n*n/f t.d)*rate m (n+1)*f t.d := by ring
    _ ≤ _ := Nat.mul_le_mul w g

def grow (t : Table) (d : ℕ) : Table := {t with d := max t.d d}

theorem grow_reads (u : Reads t p (f d)) (h : General.Rule f) :
    Reads (grow t d) p (f (grow t d).d) :=
  ⟨fun i hi => (u.slots i hi).trans_le (le_max_left _ _),u.unique,
   fun j hj => (u.lines j hj).trans_le (le_max_left _ _),u.distinct,
   u.separate,u.expand,u.closed,u.roots,
   fun i hi => (u.cap i hi).trans (h.mono (le_max_right _ _))⟩

private theorem mul_sum {α : Type} (s : Finset α) (F : α → ℕ) (c : ℕ) :
    c*(∑ i ∈ s, F i) = ∑ i ∈ s, c*F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Nat.mul_add,ih]

/-- Increasing d adds zero records. Relative offsets are unchanged.
Only the header and the width of existing absolute fields can increase. -/
theorem grow_cost (t : Table) (p : Book) (m : Mode) (d : ℕ)
    (h : rate m d ≤ 33*rate m t.d) :
    bits (grow t d) m p ≤ 33*bits t m p + 6*d := by
  have a : rate m (grow t d).d ≤ 33*rate m t.d := by
    unfold grow; dsimp
    rcases le_total t.d d with e|e
    · rw [max_eq_right e]; exact h
    · rw [max_eq_left e]; omega
  have field_le (x y) : field (grow t d).d x y m ≤ 33*field t.d x y m := by
    cases m
    · simp only [field]; omega
    · exact a
  have rows : (∑ i ∈ t.rows, rowBits (grow t d) m i) ≤ 33*∑ i ∈ t.rows, rowBits t m i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold rowBits
    rw [Nat.mul_add]
    refine Nat.add_le_add (by omega) ?_
    change ((t.edge i).map (fun j => field (grow t d).d (t.pos i) (t.pos j) m)).sum ≤ _
    generalize t.edge i = l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (field_le _ _) ih
  have lines : (∑ j ∈ range p.L, lineBits (grow t d) m p.L j) ≤
      33*∑ j ∈ range p.L, lineBits t m p.L j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    unfold lineBits
    rw [Nat.mul_add]
    exact Nat.add_le_add (field_le _ _) (field_le _ _)
  have hdr : 4*(grow t d).d + uint (grow t d).d ≤ 33*(4*t.d+uint t.d)+6*d := by
    have := Nat.log2_le_self (max t.d d)
    simp only [grow,uint]; omega
  unfold bits
  change 4*(grow t d).d + uint (grow t d).d + uint (t.line 0) +
    (∑ i ∈ t.rows, rowBits (grow t d) m i) + _ ≤ _
  omega


theorem lower_all (h : General.Rule f) (v : k ∈ costs m f n) :
    scale m h n ≤ 2860*k := by
  by_cases hn : 32 ≤ n
  · exact lower h hn v
  obtain ⟨δ,p,t,e,_,u,rfl⟩ := v
  have hd : 1 ≤ t.d := e.2.2.1.trans_le u.capacity.2
  have a : 4 ≤ bits t m p := by unfold bits; omega
  have w : rate m (n+1) ≤ 6 :=
    (rate_mono m (show n+1 ≤ 32 by omega)).trans (by cases m <;> decide)
  have b := Nat.mul_le_mul (show n ≤ 31 by omega) (show n ≤ 31 by omega)
  exact ((scale_le h).mpr (fits_big m h n)).trans
    ((Nat.mul_le_mul b w).trans (by omega))

theorem family :
    ∃ A : ℕ, ∀ (m : Mode) {f : ℕ → ℕ} (h : General.Rule f) (n : ℕ), 1 ≤ n →
      ∃ k ∈ costs m f n, k ≤ A*scale m h n := by
  obtain ⟨A,v⟩ := bit_family
  refine ⟨66*A+6,fun m {f} h n hn => ?_⟩
  let d := scale m h n
  have nd : n ≤ d := index_le m h n
  have hb := h.pos (hn.trans nd)
  obtain ⟨p,t,e,r,u,w⟩ := v (f d) n hb hn
  have hd : 1 ≤ t.d := e.2.2.1.trans_le u.capacity.2
  have bound : max n 32 ≤ 520*t.d := by
    by_cases big : 32 ≤ n
    · have := u.lower e r big hb
      have := (card_le_card u.subset).trans u.capacity.1
      have := u.capacity.2
      have := Nat.zero_le (n*n/f d)
      omega
    · omega
  have c := (rate_mono m (Nat.succ_le_succ (le_max_left n 32))).trans
    (rate_lower m (le_max_right _ _) bound)
  change rate m (n+1) ≤ 11*rate m t.d at c
  have a : rate m d ≤ 33*rate m t.d := by
    have v : rate m d ≤ 3*rate m (n+1) := rate_scale _ h _
    omega
  have y : Bits.scale m (f d) n ≤ 2*d := by
    obtain ⟨l,g⟩ := fits m h n
    change n*n*rate m (n+1) ≤ d*f d at g
    have z : n*n/f d * rate m (n+1) ≤ d := by
      apply Nat.le_of_mul_le_mul_right _ hb
      rw [Nat.mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans g
    rw [Bits.scale,Nat.add_mul]
    change n*rate m (n+1) ≤ d at l
    omega
  refine ⟨_,⟨_,p,grow t d,e,r,grow_reads u h,rfl⟩,(grow_cost t p m d a).trans ?_⟩
  change _ ≤ (66*A+6)*d
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 33
    ((w m).trans (Nat.mul_le_mul_left A y))) (6*d)).trans_eq (by ring)

/-- Uniform for discontinuous monotone caps, both encodings and all
positive targets. The minimum ranges over actual encoded bit strings. -/
theorem general_bit_budget :
    ∃ A : ℕ, ∀ (m : Mode) {f : ℕ → ℕ} (h : General.Rule f) (n : ℕ), 1 ≤ n →
      ∃ k, IsLeast (List.length '' streams m f n) k ∧
        scale m h n ≤ 2860*k ∧ k ≤ A*scale m h n := by
  classical
  obtain ⟨A,v⟩ := family
  refine ⟨A,fun m {f} h n hn => ?_⟩
  rw [lengths]
  obtain ⟨k,hk,c⟩ := v m h n hn
  have ex : ∃ k, k ∈ costs m f n := ⟨_,hk⟩
  exact ⟨Nat.find ex,⟨Nat.find_spec ex,fun _ a => Nat.find_min' ex a⟩,
    lower_all h (Nat.find_spec ex),(Nat.find_min' ex hk).trans c⟩

end
end MetaGrowth.Hardy.PA.Dag.Bits.Adaptive
