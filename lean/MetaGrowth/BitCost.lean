import MetaGrowth.BitLayout

/-! Bit accounting for arbitrary tables and for the folded schedule. -/
namespace MetaGrowth.Hardy.PA.Dag.Bits
open Finset Build
open scoped Classical
noncomputable section

def rate : Mode → ℕ → ℕ
  | .relative, _ => 1
  | .fixed, d => width d

theorem positive (m : Mode) (d : ℕ) : 1 ≤ rate m d := by
  cases m <;> simp [rate,width]

theorem field_lower (m : Mode) (d x y : ℕ) : rate m d ≤ field d x y m := by
  cases m <;> simp [rate,field]

theorem field_upper (m : Mode) {x y W a d : ℕ} (e : gap x y ≤ 4*W+a) :
    field d x y m ≤ (8*W+4+2*a)*rate m d := by
  cases m with
  | relative =>
    have := Nat.log2_le_self (gap x y)
    simp only [field,uint,rate,Nat.mul_one]; omega
  | fixed => exact Nat.le_mul_of_pos_left _ (by omega)

variable {t : Table} {p : Book} {n W b : ℕ}

theorem Reads.capacity (h : Reads t p b) : t.rows.card ≤ t.d ∧ p.L ≤ t.d := by
  have a := card_le_card_of_injOn (s := t.rows) (t := range t.d) t.pos
    (fun i hi => mem_range.mpr (h.slots i hi)) h.unique
  have c := card_le_card_of_injOn (s := range p.L) (t := range t.d) t.line
    (fun j hj => mem_range.mpr (h.lines j (mem_range.mp hj))) h.distinct
  simpa using And.intro a c

private theorem map_cost (l : List Key) (f : Key → ℕ) (a : ℕ)
    (h : ∀ i ∈ l, f i ≤ a) : (l.map f).sum ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih (fun j e => h j (List.mem_cons_of_mem _ e))
    have := h i List.mem_cons_self
    omega

theorem count_fields (m : Mode) (t : Table) (p : Book) :
    ((targets t p).card+p.L)*rate m t.d ≤ bits t m p := by
  let r := rate m t.d
  have rows (i : Key) : (t.edge i).length*r ≤ rowBits t m i := by
    unfold rowBits
    refine le_trans ?_ (Nat.le_add_left _ _)
    generalize t.edge i = l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add (field_lower _ _ _ _) ih
  have a : (t.rows.biUnion (fun i => (t.edge i).toFinset)).card * r ≤
      ∑ i ∈ t.rows, rowBits t m i := by
    refine (Nat.mul_le_mul_right r card_biUnion_le).trans ?_
    have distribute (s : Finset Key) :
        (∑ i ∈ s, (t.edge i).toFinset.card)*r = ∑ i ∈ s, (t.edge i).toFinset.card*r := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,Nat.add_mul,ih]
    rw [distribute]
    exact sum_le_sum fun i _ => (Nat.mul_le_mul_right _ (List.toFinset_card_le _)).trans (rows i)
  have c : p.L*(r+r) ≤ ∑ j ∈ range p.L, lineBits t m p.L j := by
    rw [show p.L*(r+r) = ∑ _j ∈ range p.L, (r+r) by simp]
    exact sum_le_sum fun _ _ => Nat.add_le_add (field_lower _ _ _ _) (field_lower _ _ _ _)
  have u : ((range p.L).image t.root).card ≤ p.L := card_image_le.trans (card_range _).le
  have v := Nat.mul_le_mul_right r u
  unfold targets bits
  refine (Nat.mul_le_mul_right r (Nat.add_le_add_right (card_union_le _ _) _)).trans ?_
  rw [Nat.mul_add] at c
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- Fixed fields use exactly the least positive width with d+1 codes. -/
theorem width_spec {d : ℕ} (hd : 0 < d) : 2^(width d-1) ≤ d ∧ d < 2^width d :=
  ⟨Nat.log2_self_le hd.ne',Nat.lt_log2_self⟩

theorem rate_lower (m : Mode) {d : ℕ} (hn : 32 ≤ n) (e : n ≤ 520*d) :
    rate m (n+1) ≤ 11*rate m d := by
  cases m with
  | relative => simp [rate]
  | fixed =>
    have a := Nat.lt_log2_self (n := d)
    have u : (n+1).log2 < d.log2+1+10 := by
      apply (Nat.log2_lt (by omega)).mpr
      rw [pow_add]; omega
    simp only [rate,width]; omega

theorem lower (m : Mode) {k : ℕ} (hb : 1 ≤ b) (hn : 32 ≤ n)
    (h : k ∈ budgets m b n) :
    (n+n*n/b)*rate m (n+1) ≤ 2860*k := by
  obtain ⟨δ,p,t,e,r,h,rfl⟩ := h
  have a := h.lower e r hn hb
  have u := (card_le_card h.subset).trans h.capacity.1
  have v := h.capacity.2
  have := Nat.zero_le (n*n/b)
  have c := rate_lower m (d := t.d) hn (by omega)
  refine (Nat.mul_le_mul a c).trans ?_
  rw [show ∀ x y : ℕ, 260*x*(11*y) = 2860*(x*y) by intros; ring]
  exact Nat.mul_le_mul_left _ (count_fields _ _ _)

theorem Layout.row_cost (h : Layout t p b n W) (m : Mode) (i : Key) (hi : i ∈ t.rows) :
    rowBits t m i ≤ (18*W+9)*rate m t.d := by
  have u : (t.edge i).length ≤ 2 := by
    rw [← List.length_map (f := val),h.expand i hi]; exact arity _
  have v : extra (val i) ≤ (2*W+1)*rate m t.d := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (positive _ _))
    have := h.labels i hi
    unfold extra; split <;> omega
  have c := map_cost (t.edge i) (fun k => field t.d (t.pos i) (t.pos k) m)
    ((8*W+4+2*0)*rate m t.d) (fun k hk => field_upper m (h.edges i hi k hk))
  exact (Nat.add_le_add v (c.trans (Nat.mul_le_mul_right _ u))).trans_eq (by ring)

theorem Layout.line_cost (h : Layout t p b n W) (m : Mode) (L : ℕ) (hl : L ≤ p.L) :
    (∑ j ∈ range L, lineBits t m p.L j) ≤
      ((16*W+8)*L + 2*(L/b*span W n))*rate m t.d := by
  induction L with
  | zero => simp
  | succ j ih =>
    have e := ih (by omega)
    have a := field_upper (d := t.d) (a := 0) m (h.rootsNear j hl)
    have c := field_upper (d := t.d) m (show gap (t.line j)
        (if j+1 < p.L then t.line (j+1) else t.line j) ≤
          4*W + ((j+1)/b-j/b)*span W n by
      split
      · exact h.next j
      · simp [gap])
    rw [sum_range_succ]
    refine (Nat.add_le_add e (Nat.add_le_add a c)).trans_eq ?_
    have le : j/b ≤ (j+1)/b := Nat.div_le_div_right (Nat.le_succ j)
    conv => rhs; rw [← Nat.add_sub_of_le le]
    ring

theorem Layout.cost (h : Layout t p b n W) (m : Mode) (hp : 0 < p.L) :
    bits t m p ≤ (34*W+33)*t.d*rate m t.d := by
  obtain ⟨u,v⟩ := h.toReads.capacity
  have a : 4*t.d + uint t.d + uint (t.line 0) ≤ 14*t.d*rate m t.d := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (positive _ _))
    have := h.lines 0 hp
    have := Nat.log2_le_self t.d
    have := Nat.log2_le_self (t.line 0)
    unfold uint; omega
  have c := sum_le_card_nsmul t.rows _ _ (h.row_cost m)
  change _ ≤ t.rows.card * ((18*W+9)*rate m t.d) at c
  have g : p.L/b*span W n ≤ t.d := by
    rw [h.size]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have f := (h.line_cost m p.L le_rfl).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.mul_le_mul_left _ v) (Nat.mul_le_mul_left 2 g)))
  exact (Nat.add_le_add (Nat.add_le_add a (c.trans (Nat.mul_le_mul_right _ u))) f).trans_eq (by ring)

end
end MetaGrowth.Hardy.PA.Dag.Bits
