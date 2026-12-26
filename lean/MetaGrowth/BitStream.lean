import MetaGrowth.BitCodec

/-! Realize the cost model as the exact length of a prefix-coded stream.
The decoding certificate itself occupies no space. -/
namespace MetaGrowth.Hardy.PA.Dag.Bits.Codec
open Node Finset Build
open scoped Classical
noncomputable section

def tag : Node → ℕ
  | term (.var _) => 0
  | term .zero => 1
  | term .one => 2
  | formula (.neg _) => 3
  | formula (.all _) => 4
  | term (.add _ _) => 5
  | term (.mul _ _) => 6
  | formula (.eq _ _) => 7
  | formula (.lt _ _) => 8
  | formula (.imp _ _) => 9
  | formula (.ball _ _) => 10

def index : Node → ℕ
  | term (.var i) => i
  | _ => 0

def vertex (t : Table) (i : Key) : Record :=
  ⟨tag (val i),index (val i),(t.edge i).map t.pos⟩
def step (t : Table) (p : Book) (j : ℕ) : Record :=
  ⟨11,0,[t.pos (t.root j),if j+1 < p.L then t.line (j+1) else t.line j]⟩
def blank : Record := ⟨1,0,[]⟩

variable {t : Table} {b : ℕ} {p : Book}

theorem vertex_ok (h : Reads t p b) (i : Key) (hi : i ∈ t.rows) :
    (vertex t i).Ok t.d := by
  have l : (t.edge i).length = (args (val i)).length := by
    rw [← List.length_map (f := val),h.expand i hi]
  simp only [Record.Ok,vertex,List.length_map,l]
  refine ⟨?_,?_,?_,?_⟩
  · rcases i with ⟨a,k,x⟩
    cases x with
    | term t => cases t <;> simp [val,tag]
    | formula a => cases a <;> simp [val,tag]
  · rcases i with ⟨a,k,x⟩
    cases x with
    | term t => cases t <;> simp [val,tag,index]
    | formula a => cases a <;> simp [val,tag,index]
  · rcases i with ⟨a,k,x⟩
    cases x with
    | term t => cases t <;> simp [val,tag,args]
    | formula a => cases a <;> simp [val,tag,args]
  · intro j hj
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    exact h.slots _ (h.closed i hi _ hy).1

theorem step_ok (h : Reads t p b) (j : ℕ) (hj : j < p.L) : (step t p j).Ok t.d := by
  refine ⟨by simp [step],fun _ => rfl,rfl,?_⟩
  simp only [step,List.mem_cons,List.not_mem_nil,or_false]
  rintro i (rfl|rfl)
  · exact h.slots _ (h.roots _ hj).1
  · split
    · exact h.lines _ (by assumption)
    · exact h.lines _ hj

def occupied (t : Table) (p : Book) := t.rows.image t.pos ∪ (range p.L).image t.line

structure Physical (t : Table) (p : Book) (f : ℕ → Record) : Prop where
  ok : ∀ i < t.d, (f i).Ok t.d
  rows : ∀ i ∈ t.rows, f (t.pos i) = vertex t i
  lines : ∀ j < p.L, f (t.line j) = step t p j
  fill : ∀ x, x ∉ occupied t p → f x = blank

theorem physical (h : Reads t p b) : ∃ f, Physical t p f := by
  have aux (x) : ∃ r : Record, r.Ok t.d ∧
      (∀ i ∈ t.rows, t.pos i = x → r = vertex t i) ∧
      (∀ j < p.L, t.line j = x → r = step t p j) ∧ (x ∉ occupied t p → r = blank) := by
    by_cases s : x ∈ t.rows.image t.pos
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp s
      exact ⟨_,vertex_ok h i hi,fun k hk e => congrArg _ (h.unique hi hk e.symm),
        fun j hj e => (h.separate i hi j hj e.symm).elim,
        fun z => (z (mem_union_left _ (mem_image_of_mem _ hi))).elim⟩
    by_cases u : x ∈ (range p.L).image t.line
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp u
      exact ⟨_,step_ok h j (mem_range.mp hj),fun i hi e => (s (mem_image.mpr ⟨i,hi,e⟩)).elim,
        fun k hk e => congrArg _ (h.distinct hj (mem_range.mpr hk) e.symm),
        fun z => (z (mem_union_right _ (mem_image_of_mem _ hj))).elim⟩
    exact ⟨blank,by simp [Record.Ok,blank],fun i hi e => (s (mem_image.mpr ⟨i,hi,e⟩)).elim,
      fun j hj e => (u (mem_image.mpr ⟨j,mem_range.mpr hj,e⟩)).elim,fun _ => rfl⟩
  choose f hf using aux
  exact ⟨f,fun i _ => (hf i).1,fun i hi => (hf _).2.1 i hi rfl,
    fun j hj => (hf _).2.2.1 j hj rfl,fun x => (hf x).2.2.2⟩

def payload (m : Mode) (d x : ℕ) (r : Record) :=
  (if r.tag = 0 then uint r.name else 0) + (r.links.map (fun y => field d x y m)).sum

theorem write_length (m : Mode) (d x : ℕ) (r : Record) :
    (write m d x r).length = 4 + payload m d x r := by
  simp only [write,List.length_append,bin_length,List.length_flatMap,ref_length,payload]
  split <;> simp [Nat.add_assoc]

theorem vertex_cost (m : Mode) (t : Table) (i : Key) :
    payload m t.d (t.pos i) (vertex t i) = rowBits t m i := by
  simp only [payload,vertex,List.map_map,Function.comp_def,rowBits]
  congr 1
  rcases i with ⟨a,k,x⟩
  cases x with
  | term u => cases u <;> simp [val,tag,index,uint,extra,label]
  | formula a => cases a <;> simp [val,tag,extra,label]

theorem step_cost (m : Mode) (t : Table) (p : Book) (j : ℕ) :
    payload m t.d (t.line j) (step t p j) = lineBits t m p.L j := by
  simp [payload,step,lineBits]

theorem exact_length (m : Mode) (h : Reads t p b) {f : ℕ → Record} (a : Physical t p f) :
    (encode m t.d (t.line 0) f).length = bits t m p := by
  let F := fun i => payload m t.d i (f i)
  have occ : occupied t p ⊆ range t.d := by
    intro x hx
    rcases mem_union.mp hx with s|s
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp s
      exact mem_range.mpr (h.slots i hi)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp s
      exact mem_range.mpr (h.lines j (mem_range.mp hj))
  have dis : Disjoint (t.rows.image t.pos) ((range p.L).image t.line) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    exact h.separate i hi j (mem_range.mp hj) e.symm
  have cost : ∑ x ∈ range t.d, F x =
      (∑ i ∈ t.rows, rowBits t m i) + ∑ j ∈ range p.L, lineBits t m p.L j := by
    rw [← sum_subset occ (fun x _ hx => show F x = 0 by
      unfold F; rw [a.fill x hx]; rfl),occupied,sum_union dis,sum_image h.unique,sum_image h.distinct]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun i hi => by unfold F; rw [a.rows i hi,vertex_cost])
      (sum_congr rfl fun j hj => by unfold F; rw [a.lines j (mem_range.mp hj),step_cost])
  have len : ((List.range t.d).flatMap (fun i => write m t.d i (f i))).length =
      ∑ i ∈ range t.d, (4+F i) := by
    rw [List.length_flatMap]
    simp only [write_length]
    rw [← List.sum_toFinset _ List.nodup_range]
    rw [show (List.range t.d).toFinset = range t.d by ext; simp]
  rw [sum_add_distrib,cost,sum_const,card_range] at len
  change _ = t.d * 4 + _ at len
  rw [encode,List.length_append,List.length_append,number_length,number_length,len,bits]
  omega

end
end MetaGrowth.Hardy.PA.Dag.Bits.Codec
