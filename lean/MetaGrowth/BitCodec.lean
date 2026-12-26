import MetaGrowth.BitTable

/-!
# A prefix code for the physical table

Write integers least significant digit first. A variable-length unsigned
field consists of a unary length (ones then zero) and that many digits.
A relative field adds a sign. A self-reference represents the terminator.
The decoding theorem allows an arbitrary continuation after a table.
-/
namespace MetaGrowth.Hardy.PA.Dag.Bits.Codec
abbrev Word := List Bool

def bin : ℕ → ℕ → Word
  | 0, _ => []
  | w+1, n => decide (n%2 = 1) :: bin w (n/2)

def unary : ℕ → Word
  | 0 => [false]
  | n+1 => true :: unary n

def number (n : ℕ) := unary (width n) ++ bin (width n) n

def ref (d x : ℕ) (m : Mode) (y : ℕ) : Word :=
  match m with
  | .relative => decide (y < x) :: number (gap x y)
  | .fixed => bin (width d) (if y = x then 0 else y+1)

@[simp] theorem bin_length (w n : ℕ) : (bin w n).length = w := by
  induction w generalizing n <;> simp [bin, *]

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n+1 := by
  induction n <;> simp [unary, *]

@[simp] theorem number_length (n : ℕ) : (number n).length = uint n := by
  simp [number,uint,width]; omega

@[simp] theorem ref_length (d x y : ℕ) (m : Mode) :
    (ref d x m y).length = field d x y m := by
  cases m <;> simp [ref,field,Nat.add_comm]

variable {x y w d : ℕ} {u v : Word}

theorem bin_prefix (hx : x < 2^w) (hy : y < 2^w)
    (e : bin w x ++ u = bin w y ++ v) : x = y ∧ u = v := by
  induction w generalizing x y with
  | zero =>
    simp only [pow_zero] at hx hy
    exact ⟨by omega,e⟩
  | succ w ih =>
    rw [pow_succ] at hx hy
    simp only [bin,List.cons_append,List.cons.injEq,decide_eq_decide] at e
    obtain ⟨a,b⟩ := ih (by omega : x/2 < 2^w) (by omega : y/2 < 2^w) e.2
    exact ⟨by have := e.1; omega,b⟩

theorem unary_prefix (e : unary x ++ u = unary y ++ v) : x = y ∧ u = v := by
  induction x generalizing y with
  | zero => cases y <;> simp [unary] at e ⊢; exact e
  | succ x ih =>
    cases y with
    | zero => simp [unary] at e
    | succ y =>
      simp only [unary,List.cons_append,List.cons.injEq,true_and] at e
      obtain ⟨rfl,rfl⟩ := ih e
      exact ⟨rfl,rfl⟩

theorem number_prefix (e : number x ++ u = number y ++ v) : x = y ∧ u = v := by
  simp only [number,List.append_assoc] at e
  obtain ⟨a,b⟩ := unary_prefix e
  rw [← a] at b
  exact bin_prefix (w := width x) Nat.lt_log2_self (by rw [a]; exact Nat.lt_log2_self) b

theorem ref_prefix {m : Mode} {i : ℕ} (hx : x < d) (hy : y < d)
    (e : ref d i m x ++ u = ref d i m y ++ v) : x = y ∧ u = v := by
  cases m with
  | relative =>
    simp only [ref,List.cons_append,List.cons.injEq,decide_eq_decide] at e
    obtain ⟨a,b⟩ := number_prefix e.2
    exact ⟨by have := e.1; unfold gap at a; omega,b⟩
  | fixed =>
    have h : d < 2^width d := Nat.lt_log2_self
    rw [ref,ref] at e
    obtain ⟨a,b⟩ := bin_prefix (by split <;> omega) (by split <;> omega) e
    exact ⟨by split_ifs at a <;> omega,b⟩

/-- Tags 0,1,2 are variable, zero, one. Tags 3,4 are negation and
universal quantification. Tags 5 through 10 are binary constructors and
tag 11 is a line (root and successor). -/
structure Record where
  tag : ℕ
  name : ℕ
  links : List ℕ

def Record.Ok (d : ℕ) (r : Record) : Prop :=
  r.tag < 12 ∧ (r.tag ≠ 0 → r.name = 0) ∧
  r.links.length = (if r.tag < 3 then 0 else if r.tag < 5 then 1 else 2) ∧
  ∀ j ∈ r.links, j < d

def write (m : Mode) (d i : ℕ) (r : Record) :=
  bin 4 r.tag ++ (if r.tag = 0 then number r.name else []) ++ r.links.flatMap (ref d i m)

private theorem links_prefix {m : Mode} {i : ℕ} {a b : List ℕ}
    (ha : ∀ j ∈ a, j < d) (hb : ∀ j ∈ b, j < d) (l : a.length = b.length)
    (e : a.flatMap (ref d i m) ++ u = b.flatMap (ref d i m) ++ v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at l
    | cons y b =>
      simp only [List.flatMap_cons,List.append_assoc] at e
      obtain ⟨rfl,g⟩ := ref_prefix (ha x List.mem_cons_self) (hb y List.mem_cons_self) e
      obtain ⟨rfl,rfl⟩ := ih (fun j h => ha j (List.mem_cons_of_mem _ h))
        (fun j h => hb j (List.mem_cons_of_mem _ h)) (by simpa using l) g
      exact ⟨rfl,rfl⟩

theorem write_prefix {m : Mode} {i : ℕ} {a b : Record} (ha : a.Ok d) (hb : b.Ok d)
    (e : write m d i a ++ u = write m d i b ++ v) : a = b ∧ u = v := by
  rcases a with ⟨x,n,l⟩
  rcases b with ⟨y,k,r⟩
  simp only [Record.Ok] at ha hb
  simp only [write,List.append_assoc] at e
  obtain ⟨rfl,g⟩ := bin_prefix (ha.1.trans_le (by decide)) (hb.1.trans_le (by decide)) e
  have eq : n = k ∧ l.flatMap (ref d i m) ++ u = r.flatMap (ref d i m) ++ v := by
    by_cases z : x = 0
    · rw [ite_eq_left z,ite_eq_left z] at g
      exact number_prefix g
    · rw [ite_eq_right z,ite_eq_right z] at g
      exact ⟨(ha.2.1 z).trans (hb.2.1 z).symm,g⟩
  obtain ⟨rfl,rfl⟩ := links_prefix ha.2.2.2 hb.2.2.2 (ha.2.2.1.trans hb.2.2.1.symm) eq.2
  rw [eq.1]; exact ⟨rfl,rfl⟩

def encode (m : Mode) (d start : ℕ) (f : ℕ → Record) :=
  number d ++ number start ++ (List.range d).flatMap (fun i => write m d i (f i))

/-- A stream determines the header and every physical record uniquely
for the chosen mode, including the end of the encoded table. -/
theorem unique {m : Mode} {a b : ℕ} {f g : ℕ → Record}
    (hf : ∀ i < x, (f i).Ok x) (hg : ∀ i < y, (g i).Ok y)
    (e : encode m x a f ++ u = encode m y b g ++ v) :
    x = y ∧ a = b ∧ (∀ i < x, f i = g i) ∧ u = v := by
  simp only [encode,List.append_assoc] at e
  obtain ⟨rfl,e1⟩ := number_prefix e
  obtain ⟨rfl,e2⟩ := number_prefix e1
  suffices aux : ∀ l : List ℕ, (∀ i ∈ l, i < x) →
      l.flatMap (fun i => write m x i (f i)) ++ u =
      l.flatMap (fun i => write m x i (g i)) ++ v → (∀ i ∈ l, f i = g i) ∧ u = v by
    obtain ⟨h,w⟩ := aux _ (fun _ hi => List.mem_range.mp hi) e2
    exact ⟨rfl,rfl,fun _ hi => h _ (List.mem_range.mpr hi),w⟩
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro h e
    simp only [List.flatMap_cons,List.append_assoc] at e
    have u := h i List.mem_cons_self
    obtain ⟨a,c⟩ := write_prefix (hf i u) (hg i u) e
    obtain ⟨b,z⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) c
    exact ⟨fun j hj => (List.mem_cons.mp hj).elim (fun r => by rw [r]; exact a) (b j),z⟩

end MetaGrowth.Hardy.PA.Dag.Bits.Codec
