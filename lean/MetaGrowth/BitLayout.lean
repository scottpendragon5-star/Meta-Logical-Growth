import MetaGrowth.BitLayers

/-! Physical layout with one copy per b consecutive proof lines.
Only a proof successor can cross copies. -/
namespace MetaGrowth.Hardy.PA.Dag.Bits
open Node Build Finset
open scoped Classical
noncomputable section

def span (W n : ℕ) := (n+3)*(2*W)
def place (W n a k i : ℕ) := a * span W n + (k*(2*W)+i)

theorem inside {W n k i : ℕ} (hk : k ≤ n+2) (hi : i < 2*W) :
    k*(2*W)+i < span W n := by
  have h := Nat.mul_le_mul_right (2*W) hk
  rw [span,show n+3 = n+2+1 by omega,Nat.succ_mul (n+2)]
  omega

private theorem split_addr {a c i j w : ℕ} (h : a*w+i = c*w+j)
    (hi : i < w) (hj : j < w) : a = c ∧ i = j := by
  have e : a = c := by
    rcases lt_trichotomy a c with r|r|r
    · have := Nat.mul_le_mul_right w r
      rw [Nat.succ_mul] at this
      omega
    · exact r
    · have := Nat.mul_le_mul_right w r
      rw [Nat.succ_mul] at this
      omega
  subst c; exact ⟨rfl,Nat.add_left_cancel h⟩

theorem place_inj {W n a c k r i j : ℕ} (hk : k ≤ n+2) (hr : r ≤ n+2)
    (hi : i < 2*W) (hj : j < 2*W) (e : place W n a k i = place W n c r j) :
    a = c ∧ k = r ∧ i = j := by
  obtain ⟨u,v⟩ := split_addr e (inside hk hi) (inside hr hj)
  exact ⟨u,split_addr v hi hj⟩

theorem place_lt {W n a k i B : ℕ} (ha : a < B) (hk : k ≤ n+2) (hi : i < 2*W) :
    place W n a k i < B * span W n := by
  have := Nat.mul_le_mul_right (span W n) ha
  rw [Nat.succ_mul] at this
  have := inside hk hi
  unfold place
  omega

theorem place_gap {W n a c k r i j : ℕ} (ha : a ≤ c) (e : gap k r ≤ 1)
    (hi : i < 2*W) (hj : j < 2*W) :
    gap (place W n a k i) (place W n c r j) ≤ 4*W + (c-a)*span W n := by
  unfold gap at e
  have h := Nat.mul_le_mul_right (2*W) (show k ≤ r+1 by omega)
  have g := Nat.mul_le_mul_right (2*W) (show r ≤ k+1 by omega)
  rw [Nat.succ_mul r] at h
  rw [Nat.succ_mul k] at g
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (span W n) ha
  unfold gap place
  omega

theorem close {W n k r i j : ℕ} (a : ℕ) (e : gap k r ≤ 1)
    (hi : i < 2*W) (hj : j < 2*W) :
    gap (place W n a k i) (place W n a r j) ≤ 4*W := by
  simpa using (place_gap (n := n) (le_refl a) e hi hj)

theorem adjacent {C : ℕ} (hc : 0 < C) (n j : ℕ) :
    gap (here n C j) (here n C (j+1)) ≤ 1 := by
  have a : j/C ≤ (j+1)/C := Nat.div_le_div_right (Nat.le_succ j)
  have h : (j+1)/C < j/C+2 := by
    apply (Nat.div_lt_iff_lt_mul hc).mpr
    have := Nat.lt_mul_div_succ j hc
    rw [Nat.mul_comm] at this
    rw [Nat.succ_mul]; omega
  unfold here level gap; omega

private theorem slots {W : ℕ} (s : Finset Node) (h : s.card ≤ W) :
    ∃ f : Node → ℕ, (∀ x ∈ s, f x < W) ∧ Set.InjOn f ↑s := by
  let g := Fintype.equivFinOfCardEq (α := ↥s) (n := s.card) (by simp)
  refine ⟨fun x => if m : x ∈ s then (g ⟨x,m⟩).val else 0,?_,?_⟩
  · intro x hx
    simp only [dite_eq_left hx]; exact (g _).isLt.trans_le h
  · intro x hx y hy e
    simp only [dite_eq_left (show x ∈ s from hx),dite_eq_left (show y ∈ s from hy)] at e
    exact congrArg Subtype.val (g.injective (Fin.ext e))

structure Layout (t : Table) (p : Book) (b n W : ℕ) : Prop extends Reads t p b where
  size : t.d = (p.L/b+1)*span W n
  labels : ∀ i ∈ t.rows, label (val i) ≤ W
  edges : ∀ i ∈ t.rows, ∀ x ∈ t.edge i, gap (t.pos i) (t.pos x) ≤ 4*W
  rootsNear : ∀ j < p.L, gap (t.line j) (t.pos (t.root j)) ≤ 4*W
  next : ∀ j, gap (t.line j) (t.line (j+1)) ≤ 4*W + ((j+1)/b-j/b)*span W n

def cells (B n : ℕ) (S : ℕ → Finset Node) : Finset Key :=
  (range B).biUnion fun a => (range (n+3)).biUnion fun k => (S k).image fun x => (a,k,x)

theorem cell {B n a k x S} :
    (a,k,x) ∈ cells B n S ↔ a < B ∧ k ≤ n+2 ∧ x ∈ S k := by
  simp [cells, Nat.lt_succ_iff]

noncomputable def dest (n : ℕ) (S : ℕ → Finset Node) (a k : ℕ) (y : Node) : Key :=
  (a,if h : Near S n k y then Classical.choose h else 0,y)

theorem dest_ok {B n a k y S} (ha : a < B) (h : Near S n k y) :
    dest n S a k y ∈ cells B n S ∧ gap k (dest n S a k y).2.1 ≤ 1 := by
  obtain ⟨u,v,w⟩ := Classical.choose_spec h
  simp only [dest,dite_eq_left h]
  exact ⟨cell.mpr ⟨ha,u,w⟩,v⟩


theorem layout {p : Book} {n C W b S} (h : Layers p n C W S) (hb : 1 ≤ b) :
    ∃ t, Layout t p b n W := by
  have slot (k : ℕ) : ∃ f : Node → ℕ, k ≤ n+2 →
      (∀ x ∈ S k, f x < W) ∧ Set.InjOn f ↑(S k) := by
    by_cases e : k ≤ n+2
    · obtain ⟨f,u⟩ := slots (S k) (h.bound _ e)
      exact ⟨f,fun _ => u⟩
    · exact ⟨fun _ => 0,fun u => (e u).elim⟩
  choose f hf using slot
  let B := p.L/b+1
  let R := cells B n S
  let off := fun j => W+lane n C j
  let t : Table := ⟨B*span W n,R,
    fun i => place W n i.1 i.2.1 (f i.2.1 (val i)),
    fun j => place W n (j/b) (here n C j) (off j),
    fun i => (args (val i)).map (dest n S i.1 i.2.1),
    fun j => dest n S (j/b) (here n C j) (formula (p.line j)),
    fun j i => j/b = i.1⟩
  have addr (i : Key) (hi : i ∈ R) :
      i.1 < B ∧ i.2.1 ≤ n+2 ∧ val i ∈ S i.2.1 ∧ f i.2.1 (val i) < W := by
    obtain ⟨a,k,x⟩ := i
    obtain ⟨a1,a2,a3⟩ := cell.mp hi
    exact ⟨a1,a2,a3,(hf _ a2).1 _ a3⟩
  have row (i : Key) (hi : i ∈ R) : f i.2.1 (val i) < 2*W := by
    have := (addr i hi).2.2.2
    omega
  have line (j) : off j < 2*W := by
    have := lane_lt h.positive n j
    have := h.space
    unfold off; omega
  have group (j) (hj : j < p.L) : j/b < B := Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  have edge (i : Key) (hi : i ∈ R) (x : Key) (hx : x ∈ t.edge i) :
      x ∈ R ∧ x.1 = i.1 ∧ gap i.2.1 x.2.1 ≤ 1 := by
    obtain ⟨a,k,v,_⟩ := addr i hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨e,u⟩ := dest_ok a (h.edges _ k _ v _ hy)
    exact ⟨e,rfl,u⟩
  have root (j) (hj : j < p.L) :
      t.root j ∈ R ∧ gap (here n C j) (t.root j).2.1 ≤ 1 :=
    dest_ok (group j hj) (h.roots j hj)
  refine ⟨t,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_⟩⟩
  · intro i hi
    exact place_lt (addr i hi).1 (addr i hi).2.1 (row i hi)
  · rintro ⟨a,k,x⟩ hi ⟨c,r,y⟩ hj e
    obtain ⟨_,u,v,_⟩ := addr _ hi
    obtain ⟨_,z,w,_⟩ := addr _ hj
    obtain ⟨e1,e2,e3⟩ := place_inj u z (row _ hi) (row _ hj) e
    change a = c at e1
    change k = r at e2
    subst c r
    exact congrArg (fun o => (a,k,o)) ((hf k u).2 v w e3)
  · exact fun j hj => place_lt (group j hj) (here_le _ _ _) (line j)
  · intro i hi j hj e
    obtain ⟨_,a,c⟩ := place_inj (here_le n C i) (here_le n C j) (line i) (line j) e
    exact lane_inj h.positive ((mem_range.mp hi).trans_le h.count)
      ((mem_range.mp hj).trans_le h.count) a (Nat.add_left_cancel c)
  · intro i hi j _ e
    obtain ⟨_,_,u⟩ := place_inj (addr i hi).2.1 (here_le n C j) (row i hi) (line j) e
    have := (addr i hi).2.2.2
    unfold off at u; omega
  · intro i _
    change ((args (val i)).map (dest n S i.1 i.2.1)).map val = _
    rw [List.map_map]
    exact List.map_id _
  · intro i hi x hx
    obtain ⟨u,v,_⟩ := edge i hi x hx
    exact ⟨u,fun _ m => Eq.trans m v.symm⟩
  · exact fun j hj => ⟨(root j hj).1,rfl,rfl⟩
  · intro i _
    rw [card_filter]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (batch_count b 1 p.L i.1 hb)
    intro j _
    simp only [t,batches,Nat.div_one,decide_eq_true_eq]
    split_ifs <;> rfl
  · intro i hi
    exact h.labels _ (addr i hi).2.1 _ (addr i hi).2.2.1
  · intro i hi x hx
    obtain ⟨u,v,w⟩ := edge i hi x hx
    change gap (place W n i.1 _ _) (place W n x.1 _ _) ≤ _
    rw [v]
    exact close _ w (row _ hi) (row _ u)
  · exact fun j hj => close (j/b) (root j hj).2 (line j) (row _ (root j hj).1)
  · exact fun j => place_gap (Nat.div_le_div_right (Nat.le_succ j))
      (adjacent h.positive _ _) (line j) (line _)

end
end MetaGrowth.Hardy.PA.Dag.Bits
