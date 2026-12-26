import MetaGrowth.DagBounded

/-!
# Bounded sharing with a single concrete wiring

Each line marks its root. Each marked parent must mark its actual
operands, hence the marks cover every reachable vertex. Counting marks
gives the cap even when there are duplicate labels. These marks are a
certificate property of a graph and are not stored as syntax.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Node Build
open scoped Classical

theorem view_address {a : Node} {s : List Node} {f : ℕ → Bool} :
    a ∈ view f s ↔ ∃ i, Points s i a ∧ f (s.length-1-i) = true := by
  induction s with
  | nil => simp [view,Points]
  | cons x s ih =>
    have m : a ∈ view f (x :: s) ↔ (a = x ∧ f s.length = true) ∨ a ∈ view f s := by
      rw [view]; split <;> simp_all only [List.mem_cons, and_true, Bool.false_eq_true,
        and_false, false_or]
    rw [m,ih]
    constructor
    · rintro (⟨rfl,h⟩|⟨i,⟨hi,e⟩,h⟩)
      · exact ⟨0,⟨by simp,rfl⟩,by simpa using h⟩
      · exact ⟨i+1,⟨by simp [hi],e⟩,by simpa [Nat.sub_sub,Nat.add_comm 1 i] using h⟩
    · rintro ⟨i,⟨hi,e⟩,h⟩
      cases i with
      | zero => exact .inl ⟨e.symm,by simpa using h⟩
      | succ i => exact .inr ⟨i,⟨by simpa using hi,e⟩,by simpa [Nat.sub_sub,Nat.add_comm 1 i] using h⟩

def Row.marked (f : ℕ → Bool) (n : ℕ) : Row → Prop
  | .var _ | .zero | .one => True
  | .neg i | .all i => f (n-1-i) = true
  | .add i j | .mul i j | .eq i j | .lt i j | .imp i j | .ball i j =>
    f (n-1-i) = true ∧ f (n-1-j) = true

theorem marked_row {f : ℕ → Bool} {s : List Node} {a : Node} :
    HasChildren (view f s) a ↔ ∃ r, Expands s r a ∧ Row.marked f s.length r := by
  constructor
  · intro h
    cases a with
    | term t =>
      cases t with
      | var v => exact ⟨_,.var v,trivial⟩
      | zero => exact ⟨_,.zero,trivial⟩
      | one => exact ⟨_,.one,trivial⟩
      | add t u | mul t u =>
        obtain ⟨i,hi,mi⟩ := view_address.mp h.1
        obtain ⟨j,hj,mj⟩ := view_address.mp h.2
        first | exact ⟨_,.add hi hj,mi,mj⟩ | exact ⟨_,.mul hi hj,mi,mj⟩
    | formula a =>
      cases a with
      | neg a | all a =>
        obtain ⟨i,hi,mi⟩ := view_address.mp h
        first | exact ⟨_,.neg hi,mi⟩ | exact ⟨_,.all hi,mi⟩
      | eq t u | lt t u | imp t u | ball t u =>
        obtain ⟨i,hi,mi⟩ := view_address.mp h.1
        obtain ⟨j,hj,mj⟩ := view_address.mp h.2
        first
        | exact ⟨_,.eq hi hj,mi,mj⟩
        | exact ⟨_,.lt hi hj,mi,mj⟩
        | exact ⟨_,.imp hi hj,mi,mj⟩
        | exact ⟨_,.ball hi hj,mi,mj⟩
  · rintro ⟨r,h,m⟩
    cases h with
    | var | zero | one => trivial
    | neg i | all i => exact view_address.mpr ⟨_,i,m⟩
    | add i j | mul i j | eq i j | lt i j | imp i j | ball i j =>
      exact ⟨view_address.mpr ⟨_,i,m.1⟩,view_address.mpr ⟨_,j,m.2⟩⟩

inductive Wired (u : Usage) : List Row → List Node → Prop where
  | nil : Wired u [] []
  | cons {r a rs s} : Expands s r a → Row.marked (allowed u s.length) s.length r →
      Wired u rs s → Wired u (r :: rs) (a :: s)

theorem Coherent.wire {u s} (h : Coherent u s) : ∃ rs, Wired u rs s := by
  induction s with
  | nil => exact ⟨_,.nil⟩
  | cons a s ih =>
    obtain ⟨r,e,m⟩ := marked_row.mp h.1
    obtain ⟨rs,w⟩ := ih h.2
    exact ⟨_,.cons e m w⟩

theorem Wired.spec {u rs s} (h : Wired u rs s) :
    Decodes rs s ∧ Coherent u s ∧ rs.length = s.length := by
  induction h with
  | nil => exact ⟨.nil,trivial,rfl⟩
  | cons e m _ ih =>
    exact ⟨.cons e ih.1,⟨marked_row.mpr ⟨_,e,m⟩,ih.2.1⟩,by simp only [List.length_cons,ih.2.2]⟩

theorem Coherent.valid_view {u s} (h : Coherent u s) (j : ℕ) : Valid (view (u j) s) := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    rw [view]
    split
    · rename_i hj
      refine ⟨children_mono ?_ h.1,ih h.2⟩
      intro x hx
      obtain ⟨i,e,m⟩ := view_address.mp hx
      exact view_address.mpr ⟨i,e,of_decide_eq_true m j hj⟩
    · exact ih h.2

def Graph.certifies (g : Graph) (p : Book) (b : ℕ) :=
  g.lines = p.L ∧ ∃ (s : List Node) (u : Usage), Wired u g.rows s ∧
    (∀ j, Points s (g.root j) (formula (p.line j.val)) ∧
      u j.val (s.length-1-g.root j) = true) ∧
    (∀ i < s.length, (∑ j ∈ Finset.range p.L, if u j i then 1 else 0 : ℕ) ≤ b)

theorem Graph.certifies.reads {g : Graph} {p b} (h : g.certifies p b) : g.Reads p := by
  obtain ⟨e,s,u,w,r,_⟩ := h
  exact ⟨e,s,w.spec.1,fun i => (r i).1⟩

theorem shared_graph_iff (cap : ℕ → ℕ) (p : Book) (k : ℕ) :
    (∃ g : Graph, g.certifies p (cap (g.rows.length + g.lines)) ∧ g.cost = k) ↔
    ∃ s, Shared s p (cap (cost s p)) ∧ structural s p = k := by
  constructor
  · rintro ⟨g,⟨e,s,u,w,r,c⟩,rfl⟩
    obtain ⟨v,h,eq⟩ := w.spec
    rw [eq,e] at c
    refine ⟨s,⟨⟨v.valid,fun i hi => (r ⟨i,by omega⟩).1.mem⟩,u,⟨?_,c⟩,h⟩,?_⟩
    · exact fun i hi => ⟨h.valid_view i,view_address.mpr ⟨_,r ⟨i,by omega⟩⟩⟩
    · rw [Graph.cost,v.volume_eq,e,structural]
  · rintro ⟨s,⟨_,u,⟨m,c⟩,h⟩,rfl⟩
    obtain ⟨rs,w⟩ := h.wire
    obtain ⟨v,_,eq⟩ := w.spec
    have roots (i : Fin p.L) := view_address.mp (m i.val i.isLt).2
    choose root r using roots
    refine ⟨⟨rs,p.L,root⟩,⟨rfl,s,u,w,r,?_⟩,?_⟩
    · simp only [eq]; exact c
    · simp only [Graph.cost,v.volume_eq,structural]

theorem priced_iff (cap : ℕ → ℕ) (n k : ℕ) :
    k ∈ priced cap n ↔ ∃ (δ : Fm) (p : Book) (g : Graph), Eligible δ p ∧
      g.certifies p (cap (g.rows.length + g.lines)) ∧ g.cost = k ∧ Reaches δ n := by
  constructor
  · rintro ⟨δ,p,s,e,h,m,r⟩
    obtain ⟨g,hg,eg⟩ := (shared_graph_iff cap p k).mpr ⟨s,h,m⟩
    exact ⟨δ,p,g,e,hg,eg,r⟩
  · rintro ⟨δ,p,g,e,h,m,r⟩
    obtain ⟨s,hs,es⟩ := (shared_graph_iff cap p k).mp ⟨g,h,m⟩
    exact ⟨δ,p,s,e,hs,es,r⟩

end MetaGrowth.Hardy.PA.Dag
