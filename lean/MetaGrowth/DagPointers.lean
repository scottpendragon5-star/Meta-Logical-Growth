import MetaGrowth.DagStore

/-!
# Explicit addresses for the structural DAG model

In a row the offset 0 denotes the very next vertex. In a proof root
it denotes the first vertex. Each operand has a single chosen address.
This is a finite table of constructors, not a serialization into bits.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Node Build

inductive Row where
  | var (v : ℕ)
  | zero | one
  | add (i j : ℕ) | mul (i j : ℕ)
  | eq (i j : ℕ) | lt (i j : ℕ)
  | neg (i : ℕ) | imp (i j : ℕ)
  | all (i : ℕ) | ball (i j : ℕ)

def Row.label : Row → ℕ
  | .var v => v.log2 + 1
  | _ => 0

def Points (s : List Node) (i : ℕ) (a : Node) :=
  ∃ h : i < s.length, s[i] = a

theorem Points.mem {s i a} (h : Points s i a) : a ∈ s := by
  obtain ⟨hi,rfl⟩ := h
  exact List.getElem_mem hi

theorem address_of_mem {a : Node} {s : List Node} (h : a ∈ s) :
    ∃ i, Points s i a := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,hi,e⟩

inductive Expands (s : List Node) : Row → Node → Prop where
  | var (v) : Expands s (.var v) (term (.var v))
  | zero : Expands s .zero (term .zero)
  | one : Expands s .one (term .one)
  | add {i j t u} : Points s i (term t) → Points s j (term u) →
      Expands s (.add i j) (term (.add t u))
  | mul {i j t u} : Points s i (term t) → Points s j (term u) →
      Expands s (.mul i j) (term (.mul t u))
  | eq {i j t u} : Points s i (term t) → Points s j (term u) →
      Expands s (.eq i j) (formula (.eq t u))
  | lt {i j t u} : Points s i (term t) → Points s j (term u) →
      Expands s (.lt i j) (formula (.lt t u))
  | neg {i a} : Points s i (formula a) → Expands s (.neg i) (formula (.neg a))
  | imp {i j a b} : Points s i (formula a) → Points s j (formula b) →
      Expands s (.imp i j) (formula (.imp a b))
  | all {i a} : Points s i (formula a) → Expands s (.all i) (formula (.all a))
  | ball {i j t a} : Points s i (term t) → Points s j (formula a) →
      Expands s (.ball i j) (formula (.ball t a))

theorem Expands.children {s r a} (h : Expands s r a) : HasChildren s a := by
  cases h with
  | var | zero | one => trivial
  | neg i | all i => exact i.mem
  | add i j | mul i j | eq i j | lt i j | imp i j | ball i j => exact ⟨i.mem,j.mem⟩

theorem encode_row {s : List Node} {a : Node} (h : HasChildren s a) :
    ∃ r, Expands s r a := by
  cases a with
  | term t =>
    cases t with
    | var v => exact ⟨_,.var v⟩
    | zero => exact ⟨_,.zero⟩
    | one => exact ⟨_,.one⟩
    | add t u | mul t u =>
      obtain ⟨i,hi⟩ := address_of_mem h.1
      obtain ⟨j,hj⟩ := address_of_mem h.2
      first | exact ⟨_,.add hi hj⟩ | exact ⟨_,.mul hi hj⟩
  | formula f =>
    cases f with
    | neg a | all a =>
      obtain ⟨i,hi⟩ := address_of_mem h
      first | exact ⟨_,.neg hi⟩ | exact ⟨_,.all hi⟩
    | eq t u | lt t u | imp t u | ball t u =>
      obtain ⟨i,hi⟩ := address_of_mem h.1
      obtain ⟨j,hj⟩ := address_of_mem h.2
      first
      | exact ⟨_,.eq hi hj⟩
      | exact ⟨_,.lt hi hj⟩
      | exact ⟨_,.imp hi hj⟩
      | exact ⟨_,.ball hi hj⟩

inductive Decodes : List Row → List Node → Prop where
  | nil : Decodes [] []
  | cons {r a rs s} : Expands s r a → Decodes rs s → Decodes (r :: rs) (a :: s)

theorem encode {s : List Node} (v : Valid s) : ∃ rs, Decodes rs s := by
  induction s with
  | nil => exact ⟨_,.nil⟩
  | cons a s ih =>
    obtain ⟨r,hr⟩ := encode_row v.1
    obtain ⟨rs,hs⟩ := ih v.2
    exact ⟨_,.cons hr hs⟩

theorem Decodes.valid {rs s} (h : Decodes rs s) : Valid s := by
  induction h with
  | nil => trivial
  | cons e _ ih => exact ⟨e.children,ih⟩

theorem Decodes.volume_eq {rs s} (h : Decodes rs s) :
    rs.length + (rs.map Row.label).sum = volume s := by
  induction h with
  | nil => rfl
  | @cons r a rs s e _ ih =>
    have hl : r.label = label a := by cases e <;> rfl
    rw [volume_cons,List.length_cons,List.map_cons,List.sum_cons,hl]
    omega

structure Graph where
  rows : List Row
  lines : ℕ
  root : Fin lines → ℕ

def Graph.cost (g : Graph) := g.rows.length + (g.rows.map Row.label).sum + g.lines

def Graph.Reads (g : Graph) (p : Book) := g.lines = p.L ∧
  ∃ s, Decodes g.rows s ∧ ∀ i, Points s (g.root i) (formula (p.line i.val))

theorem graph_iff (p : Book) (k : ℕ) :
    (∃ g : Graph, g.Reads p ∧ g.cost = k) ↔
    ∃ s, Covers s p ∧ structural s p = k := by
  constructor
  · rintro ⟨g,⟨e,s,h,r⟩,rfl⟩
    refine ⟨s,⟨h.valid,fun i hi => (r ⟨i,by omega⟩).mem⟩,?_⟩
    rw [Graph.cost,h.volume_eq,e,structural]
  · rintro ⟨s,⟨v,m⟩,rfl⟩
    obtain ⟨rs,h⟩ := encode v
    have roots (i : Fin p.L) := address_of_mem (m i.val i.isLt)
    choose root hr using roots
    refine ⟨⟨rs,p.L,root⟩,⟨rfl,s,h,hr⟩,?_⟩
    simp only [Graph.cost,h.volume_eq,structural]

end MetaGrowth.Hardy.PA.Dag
