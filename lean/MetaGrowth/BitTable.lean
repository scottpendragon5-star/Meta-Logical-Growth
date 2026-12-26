import MetaGrowth.DagBounded

/-!
# Physical tables for the bit budget

Keys are names in a decoding certificate, never written to the file. Their
last component is the raw unfolding. Locations are zero based and injective.
Unoccupied slots are unused zero vertices, charged at the full tag price.
The successor field encodes zero for the terminator. Premises are implicit.
-/
namespace MetaGrowth.Hardy.PA.Dag.Bits
open Node Build Finset
open scoped Classical
noncomputable section

abbrev Key := ℕ × ℕ × Node
def val (i : Key) := i.2.2

def args : Node → List Node
  | term (.var _) | term .zero | term .one => []
  | term (.add t u) | term (.mul t u) | formula (.eq t u) | formula (.lt t u) =>
      [term t,term u]
  | formula (.neg a) | formula (.all a) => [formula a]
  | formula (.imp a b) => [formula a,formula b]
  | formula (.ball t a) => [term t,formula a]

theorem arity (x : Node) : (args x).length ≤ 2 := by
  cases x with
  | term t => cases t <;> simp [args]
  | formula a => cases a <;> simp [args]

structure Table where
  d : ℕ
  rows : Finset Key
  pos : Key → ℕ
  line : ℕ → ℕ
  edge : Key → List Key
  root : ℕ → Key
  mark : ℕ → Key → Prop

structure Reads (t : Table) (p : Book) (b : ℕ) : Prop where
  slots : ∀ i ∈ t.rows, t.pos i < t.d
  unique : Set.InjOn t.pos ↑t.rows
  lines : ∀ j < p.L, t.line j < t.d
  distinct : Set.InjOn t.line ↑(range p.L)
  separate : ∀ i ∈ t.rows, ∀ j < p.L, t.pos i ≠ t.line j
  expand : ∀ i ∈ t.rows, (t.edge i).map val = args (val i)
  closed : ∀ i ∈ t.rows, ∀ x ∈ t.edge i, x ∈ t.rows ∧ ∀ j, t.mark j i → t.mark j x
  roots : ∀ j < p.L, t.root j ∈ t.rows ∧ val (t.root j) = formula (p.line j) ∧ t.mark j (t.root j)
  cap : ∀ i ∈ t.rows, ((range p.L).filter (fun j => t.mark j i)).card ≤ b

inductive Mode where
  | relative | fixed

/-- Unary bit length, stop bit, binary payload (one digit for zero). -/
def uint (n : ℕ) := 2*(n.log2+1)+1
def extra (x : Node) := if label x = 0 then 0 else 2*label x+1
def gap (x y : ℕ) := (x-y)+(y-x)
def width (d : ℕ) := d.log2+1

/-- One sign bit in relative mode. In absolute mode use locations plus
one, reserving code zero. The same width suffices for the terminator. -/
def field (d : ℕ) (x y : ℕ) : Mode → ℕ
  | .relative => 1 + uint (gap x y)
  | .fixed => width d

def rowBits (t : Table) (m : Mode) (i : Key) :=
  extra (val i) + ((t.edge i).map (fun k => field t.d (t.pos i) (t.pos k) m)).sum

def lineBits (t : Table) (m : Mode) (L j : ℕ) :=
  field t.d (t.line j) (t.pos (t.root j)) m +
  field t.d (t.line j) (if j+1 < L then t.line (j+1) else t.line j) m

def bits (t : Table) (m : Mode) (p : Book) :=
  4*t.d + uint t.d + uint (t.line 0) + (∑ i ∈ t.rows, rowBits t m i) +
    ∑ j ∈ range p.L, lineBits t m p.L j

def budgets (m : Mode) (b n : ℕ) : Set ℕ := {k |
  ∃ (δ : Fm) (p : Book) (t : Table), Eligible δ p ∧ Reaches δ n ∧
    Reads t p b ∧ bits t m p = k}

private def mass : Node → ℕ
  | term t => t.size
  | formula a => a.size

private theorem smaller (x y : Node) (h : y ∈ args x) : mass y < mass x := by
  cases x with
  | term t =>
    cases t <;> simp only [args,List.mem_cons,List.not_mem_nil,or_false] at h <;>
      (rcases h with rfl|rfl <;> simp only [mass,Tm.size] <;> omega)
  | formula a =>
    cases a <;> simp only [args,List.mem_cons,List.not_mem_nil,or_false] at h <;>
      first | (subst y; simp [mass,Fm.size]) |
        (rcases h with rfl|rfl <;> simp only [mass,Fm.size] <;> omega)

private theorem maximum (s : Finset Key) (h : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, mass (val j) ≤ mass (val i) := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,e⟩ := ih hs
      rcases le_total (mass (val a)) (mass (val i)) with u|u
      · exact ⟨i,mem_insert_of_mem hi,fun j hj =>
          (mem_insert.mp hj).elim (fun r => r.symm ▸ u) (e j)⟩
      · exact ⟨a,mem_insert_self _ _,fun j hj =>
          (mem_insert.mp hj).elim (fun r => by rw [r]) (fun r => (e j r).trans u)⟩
    · simp [not_nonempty_iff_eq_empty.mp hs]

/-- A closed subset can be sorted independently of physical order.
Strict decrease excludes cycles even with forward pointers. -/
theorem sorted (s : Finset Key)
    (h : ∀ i ∈ s, ∀ y ∈ args (val i), ∃ j ∈ s, val j = y) :
    ∃ xs, Valid xs ∧ xs.length = s.card ∧ ∀ i ∈ s, val i ∈ xs := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,m⟩ := maximum s hs
      have e (k) (hk : k ∈ s) (y) (hy : y ∈ args (val k)) :
          ∃ j ∈ s.erase i, val j = y := by
        obtain ⟨j,hj,rfl⟩ := h k hk y hy
        exact ⟨j,mem_erase.mpr ⟨fun r => by subst j; exact (smaller _ _ hy).not_ge (m _ hk),hj⟩,rfl⟩
      obtain ⟨xs,v,l,r⟩ := ih _ (erase_ssubset hi) (fun k hk => e k (mem_of_mem_erase hk))
      refine ⟨val i :: xs,⟨?_,v⟩,by rw [List.length_cons,l,card_erase_add_one hi],?_⟩
      · have hall (y) (hy : y ∈ args (val i)) : y ∈ xs := by
          obtain ⟨j,hj,rfl⟩ := e i hi y hy
          exact r _ hj
        generalize val i = x at hall ⊢
        cases x with
        | term t => cases t <;> first | trivial | exact ⟨hall _ (by simp [args]),hall _ (by simp [args])⟩
        | formula a =>
          cases a <;> first | exact hall _ (by simp [args]) |
            exact ⟨hall _ (by simp [args]),hall _ (by simp [args])⟩
      · intro j hj
        by_cases u : j = i
        · simp [u]
        · exact List.mem_cons_of_mem _ (r j (mem_erase.mpr ⟨u,hj⟩))
    · exact ⟨[],trivial,by simp [not_nonempty_iff_eq_empty.mp hs],by simp [not_nonempty_iff_eq_empty.mp hs]⟩

def targets (t : Table) (p : Book) :=
  (range p.L).image t.root ∪ t.rows.biUnion (fun i => (t.edge i).toFinset)

variable {p : Book} {t : Table} {b n : ℕ}

theorem Reads.subset (h : Reads t p b) : targets t p ⊆ t.rows := by
  intro x hx
  rcases mem_union.mp hx with e|e
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    exact (h.roots j (mem_range.mp hj)).1
  · obtain ⟨i,hi,he⟩ := mem_biUnion.mp e
    exact (h.closed i hi x (List.mem_toFinset.mp he)).1

/-- Retain only targets of actual fields. Thus unused records cannot
invalidate the fixed-width lower bound. -/
theorem Reads.lower (h : Reads t p b) {δ : Fm} (e : Eligible δ p) (r : Reaches δ n)
    (hn : 32 ≤ n) (hb : 1 ≤ b) :
    n + n*n/b ≤ 260*((targets t p).card+p.L) := by
  let s := targets t p
  have sub : s ⊆ t.rows := h.subset
  have edge (i) (hi : i ∈ s) (y) (hy : y ∈ args (val i)) :
      ∃ x ∈ s, val x = y ∧ ∀ j, t.mark j i → t.mark j x := by
    rw [← h.expand i (sub hi)] at hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,mem_union_right _ (mem_biUnion.mpr ⟨i,sub hi,List.mem_toFinset.mpr hx⟩),
      rfl,(h.closed i (sub hi) x hx).2⟩
  have root (j) (hj : j < p.L) : t.root j ∈ s :=
    mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hj))
  obtain ⟨xs,v,l,m⟩ := sorted s (by
    intro i hi y hy
    obtain ⟨x,hx,rfl,_⟩ := edge i hi y hy
    exact ⟨x,hx,rfl⟩)
  have c : Covers xs p := ⟨v,fun j hj => (h.roots _ hj).2.1 ▸ m _ (root j hj)⟩
  have dep : depthSum p ≤ b * xs.length := by
    rw [l,show b*s.card = ∑ _i ∈ s, b by simp [Nat.mul_comm]]
    unfold depthSum
    refine le_trans ?_ (sum_le_sum (s := s) (fun i hi => h.cap i (sub hi)))
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨z,vz,lz,mz⟩ := sorted (s.filter (t.mark j)) (by
      intro i hi y hy
      obtain ⟨u,a⟩ := mem_filter.mp hi
      obtain ⟨x,hx,rfl,f⟩ := edge i u y hy
      exact ⟨x,mem_filter.mpr ⟨hx,f _ a⟩,rfl⟩)
    rw [← card_filter,← lz]
    apply height_bound _ vz
    rw [← (h.roots _ hj').2.1]
    exact mz _ (mem_filter.mpr ⟨root j hj',(h.roots _ hj').2.2⟩)
  have u := linear_lower c _ e.1 e.2.2.1 e.2.2.2 n r
  have q := reuse_lower c _ e.1 e.2.2.1 e.2.2.2 n b hn hb dep r
  have z : n*n/b < 256 * cost xs p := (Nat.div_lt_iff_lt_mul hb).mpr (q.trans_eq (by ring))
  change _ ≤ 260*(s.card+p.L)
  unfold cost at u z
  omega

end
end MetaGrowth.Hardy.PA.Dag.Bits
