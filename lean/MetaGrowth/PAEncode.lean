import MetaGrowth.PADefinable

/-! # Encoding definable bounded sets by the exact divisibility test -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

def Div (m x : M) := ∃ y, x = m*y
def Safe (m x : M) := ∀ y, Div m (x*y) → Div m y
def md (d i : M) := d*i+1
def Hit (d w i : M) := ∃ q, q < w+1 ∧ w = md d i * q

variable {m x y z d i j N : M}

omit [IsStrictOrderedRing M] in
theorem diff (h : x ≤ y) : ∃ z, x+z = y := by
  rcases h.eq_or_lt with rfl|p
  · exact ⟨0,add_zero _⟩
  · exact Peano.gap _ _ p

theorem le_plus (x y : M) : x ≤ x+y := by simpa using add_le_add_right (nn y) x
theorem le_plus' (x y : M) : y ≤ x+y := by rw [add_comm]; exact le_plus _ _

omit [LinearOrder M] [IsStrictOrderedRing M] [Peano M] in
theorem Div.mul (h : Div m x) (y : M) : Div m (x*y) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨a*y,mul_assoc _ _ _⟩

omit [LinearOrder M] [IsStrictOrderedRing M] [Peano M] in
theorem Div.sum (a : Div m x) (b : Div m y) : Div m (x+y) := by
  obtain ⟨u,rfl⟩ := a; obtain ⟨v,rfl⟩ := b; exact ⟨u+v,(mul_add _ _ _).symm⟩

theorem Div.cancel (hm : 0 < m) (a : Div m (x+y)) (b : Div m x) : Div m y := by
  obtain ⟨u,h⟩ := a; obtain ⟨v,rfl⟩ := b
  have p : m*v ≤ m*u := h ▸ le_plus _ _
  obtain ⟨k,rfl⟩ := diff ((mul_le_mul_iff_right₀ hm).mp p)
  rw [mul_add] at h
  exact ⟨k,add_left_cancel h⟩

theorem Div.le (h : Div m x) (hp : 0 < x) : m ≤ x := by
  obtain ⟨u,rfl⟩ := h
  have hu : 0 < u := (nn u).lt_of_ne (by rintro e; rw [← e,mul_zero] at hp; exact lt_irrefl _ hp)
  simpa using mul_le_mul_of_nonneg_left (Peano.first u hu) (nn m)

theorem md_pos (d i : M) : 0 < md d i := (nn _).trans_lt (lt_add_one _)
theorem md_gt (hd : 0 < d) (hi : 0 < i) : d < md d i := by
  have k : d ≤ d*i := by simpa using mul_le_mul_of_nonneg_left (Peano.first _ hi) hd.le
  exact k.trans_lt (lt_add_one _)

theorem safe_d (d i : M) : Safe (md d i) d := by
  intro y h
  have k := h.mul i
  apply Div.cancel (md_pos _ _) _ k
  exact ⟨y,by unfold md; ring⟩

omit [LinearOrder M] [IsStrictOrderedRing M] [Peano M] in
theorem safe_prod (a : Safe m x) (b : Safe m y) : Safe m (x*y) := by
  intro z h; rw [mul_assoc] at h; exact b _ (a _ h)

omit [LinearOrder M] [IsStrictOrderedRing M] [Peano M] in
theorem safe_factor (a : Safe m x) (h : Div y x) : Safe m y := by
  obtain ⟨u,rfl⟩ := h
  intro z g
  apply a
  rw [mul_right_comm]; exact g.mul _

theorem separated (hd : ∀ k, 0 < k → k ≤ N → Div k d)
    (hi : i ≤ N) (hj : j ≤ N) (hne : i ≠ j) : Safe (md d i) (md d j) := by
  intro y h
  have f : Div (md d i) (md d i * y) := ⟨y,rfl⟩
  rcases lt_or_gt_of_ne hne with l|l
  · obtain ⟨k,rfl⟩ := Peano.gap _ _ l
    have g := hd k ((add_lt_add_iff_left i).mp (by simpa using l))
      ((le_plus' _ _).trans hj)
    apply safe_prod (safe_d d i) (safe_factor (safe_d d i) g) y
    apply Div.cancel (md_pos _ _) _ f
    rw [← add_mul,show md d i + d*k = md d (i+k) by unfold md; ring]; exact h
  · obtain ⟨k,rfl⟩ := Peano.gap _ _ l
    have g := hd k ((add_lt_add_iff_left j).mp (by simpa using l))
      ((le_plus' _ _).trans hi)
    apply safe_prod (safe_d d _) (safe_factor (safe_d d _) g) y
    apply Div.cancel (md_pos _ _) _ h
    rw [← add_mul,show md d j + d*k = md d (j+k) by unfold md; ring]; exact f

theorem hit_iff (d w i : M) : Hit d w i ↔ Div (md d i) w := by
  constructor
  · rintro ⟨q,_,k⟩; exact ⟨q,k⟩
  · rintro ⟨q,rfl⟩
    refine ⟨q,lt_step.mpr ?_,rfl⟩
    simpa using mul_le_mul_of_nonneg_right (Peano.first _ (md_pos d i)) (nn q)

/-- The cutoff matters. Divisibility beyond it is unrestricted. -/
theorem encode {p : M → Prop} (hp : Unary p) (N b : M) :
    ∃ d w : M, b < w ∧ d < w ∧ ∀ i, 0 < i → i ≤ N → (Hit d w i ↔ p i) := by
  obtain ⟨a,ha,cm⟩ := common N
  let d := a*(b+1+1)
  have big : b < d := by
    have k := mul_le_mul_of_nonneg_right (Peano.first a ha) (nn (b+1+1))
    rw [one_mul] at k
    exact ((lt_add_one _).trans (lt_add_one _)).trans_le k
  have pos := (nn b).trans_lt big
  have cm' : ∀ k, 0 < k → k ≤ N → Div k d :=
    fun k h l => Div.mul (cm k h l) _
  let f := fun n : M => n ≤ N → ∃ w : M, d ≤ w ∧
    ∀ i, 0 < i → i ≤ N → (Div (md d i) w ↔ i ≤ n ∧ p i)
  have df : Unary f := by
    unfold f Div md
    defin
    apply hp.use; defin
  have h0 : f 0 := by
    intro _
    refine ⟨d,le_rfl,fun i hi _ => ⟨fun h => ?_,fun h => (hi.not_ge h.1).elim⟩⟩
    exact ((md_gt pos hi).not_ge (h.le pos)).elim
  have hs (n : M) (ih : f n) : f (n+1) := by
    intro hn
    obtain ⟨w,hw,ok⟩ := ih ((lt_add_one _).le.trans hn)
    by_cases h : p (n+1)
    · refine ⟨md d (n+1)*w,hw.trans ?_,fun i hi hN => ?_⟩
      · simpa using mul_le_mul_of_nonneg_right (Peano.first _ (md_pos d (n+1))) (nn w)
      · by_cases e : i = n+1
        · subst i; exact ⟨fun _ => ⟨le_rfl,h⟩,fun _ => ⟨w,rfl⟩⟩
        · refine ⟨fun g => ?_,fun g => ?_⟩
          · obtain ⟨l,k⟩ := (ok i hi hN).mp (separated cm' hN hn e w g)
            exact ⟨l.trans (lt_add_one _).le,k⟩
          · rw [mul_comm]
            exact ((ok i hi hN).mpr ⟨lt_step.mp (g.1.lt_of_ne e),g.2⟩).mul _
    · refine ⟨w,hw,fun i hi hN => ?_⟩
      rw [ok i hi hN]
      exact ⟨fun g => ⟨g.1.trans (lt_add_one _).le,g.2⟩,
        fun g => ⟨lt_step.mp (g.1.lt_of_ne (fun e => h (e ▸ g.2))),g.2⟩⟩
  obtain ⟨w,hw,k⟩ := induction df h0 hs N le_rfl
  refine ⟨d,d*w,?_,?_,?_⟩
  · exact big.trans_le (hw.trans (by simpa using mul_le_mul_of_nonneg_right (Peano.first _ pos) (nn w)))
  · have h1 : 1 < d := by
      have h2 := mul_le_mul_of_nonneg_right (Peano.first _ ha) (nn (b+1+1))
      rw [one_mul] at h2
      exact ((le_plus' b 1).trans_lt (lt_add_one _)).trans_le h2
    simpa using mul_lt_mul_of_pos_left (h1.trans_le hw) pos
  · intro i hi hN
    rw [hit_iff]
    exact ⟨fun g => ((k i hi hN).mp (safe_d d i w g)).2,
      fun g => by rw [mul_comm]; exact ((k i hi hN).mpr ⟨hN,g⟩).mul _⟩

end
end MetaGrowth.Hardy.PA.Henkin
