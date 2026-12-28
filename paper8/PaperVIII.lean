import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/- The boundary obstruction and the rank-budget theorem of Paper VIII.
   Binary relation slots include equality when it is in the signature. -/
namespace PaperVIII

section Boundary
variable {α : Type} [LT α]

def ClosedBelow (names : α → Prop) (d : α) := ∀ x, names x → x < d

theorem self_obstruction (irr : ∀ x : α, ¬ x < x) {names : α → Prop}
    {d : α} (h : ClosedBelow names d) : ¬ names d :=
  fun p => irr d (h d p)

-- The same obstruction for a reflection schema, without assuming
-- the reflecting language can quantify over its own syntax.
theorem reflected_unique (irr : ∀ x : α, ¬ x < x) (d : α)
    (P : α → Prop) (unique : ∀ x, P x ↔ x = d)
    (reflect : (∃ x, P x) → ∃ y, y < d ∧ P y) : False := by
  obtain ⟨y, hy, py⟩ := reflect ⟨d, (unique d).mpr rfl⟩
  exact irr d ((unique y).mp py ▸ hy)

-- Earlier constants add no strength at a candidate which already
-- admits them as parameters.
theorem stage {ι : Type} (d : α) (base expanded : α → Prop)
    (c : ι → α) (incl : ∀ x, base x → expanded x)
    (named_constant : ∀ i, expanded (c i))
    (substitute : (∀ i, c i < d) → ∀ x, expanded x → base x) :
    ClosedBelow expanded d ↔ ClosedBelow base d ∧ ∀ i, c i < d :=
  ⟨fun h => ⟨fun x hx => h x (incl _ hx), fun i => h _ (named_constant i)⟩,
   fun h x hx => h.1 x (substitute h.2 _ hx)⟩

end Boundary

inductive Form (r : Nat) : Nat → Type
  | atom {k} (p : Fin r) (i j : Fin k) : Form r k
  | neg {k} (φ : Form r k) : Form r k
  | conj {k} (φ ψ : Form r k) : Form r k
  | ex {k} (φ : Form r (k+1)) : Form r k

variable {r k : Nat} {U : Type}
abbrev Rel (r : Nat) (U : Type) := Fin r → U → U → Bool

def extend (a : Fin k → U) (x : U) : Fin (k+1) → U := Fin.cons x a

def Form.qr : {k : Nat} → Form r k → Nat
  | _, .atom _ _ _ => 0
  | _, .neg φ => φ.qr
  | _, .conj φ ψ => max φ.qr ψ.qr
  | _, .ex φ => φ.qr + 1

def holds (R : Rel r U) : {k : Nat} → Form r k → (Fin k → U) → Prop
  | _, .atom p i j, a => R p (a i) (a j) = true
  | _, .neg φ, a => ¬ holds R φ a
  | _, .conj φ ψ, a => holds R φ a ∧ holds R ψ a
  | _, .ex φ, a => ∃ x, holds R φ (extend a x)

abbrev Diagram (r k : Nat) := Set (Fin r × Fin k × Fin k)

def Profile (r k : Nat) : Nat → Type
  | 0 => Diagram r k
  | q+1 => Diagram r k × Set (Profile r (k+1) q)

def diagram (R : Rel r U) (a : Fin k → U) : Diagram r k :=
  {s | R s.1 (a s.2.1) (a s.2.2) = true}

def profile (R : Rel r U) : (q k : Nat) → (Fin k → U) → Profile r k q
  | 0, _, a => diagram R a
  | q+1, k, a => (diagram R a, Set.range fun x => profile R q (k+1) (extend a x))

theorem same_diagram (R : Rel r U) (q : Nat) {a b : Fin k → U}
    (h : profile R q k a = profile R q k b) : diagram R a = diagram R b := by
  cases q with
  | zero => exact h
  | succ q => exact congrArg Prod.fst h

theorem matching (R : Rel r U) (q : Nat) {a b : Fin k → U}
    (h : profile R (q+1) k a = profile R (q+1) k b) (x : U) :
    ∃ y, profile R q (k+1) (extend b y) = profile R q (k+1) (extend a x) := by
  have he : (Set.range fun z => profile R q (k+1) (extend a z)) =
      (Set.range fun z => profile R q (k+1) (extend b z)) := congrArg Prod.snd h
  change profile R q (k+1) (extend a x) ∈ Set.range fun z => profile R q (k+1) (extend b z)
  rw [← he]
  exact ⟨x, rfl⟩

theorem invariant (R : Rel r U) (φ : Form r k) (q : Nat) (d : φ.qr ≤ q)
    {a b : Fin k → U} (h : profile R q k a = profile R q k b) :
    holds R φ a ↔ holds R φ b := by
  induction φ generalizing q with
  | atom p i j =>
    change (p, i, j) ∈ diagram R a ↔ (p, i, j) ∈ diagram R b
    rw [same_diagram R q h]
  | neg φ ih => exact not_congr (ih q d h)
  | conj φ ψ ih jh =>
    rw [Form.qr, max_le_iff] at d
    exact and_congr (ih q d.1 h) (jh q d.2 h)
  | ex φ ih =>
    rw [Form.qr] at d
    cases q with
    | zero => omega
    | succ q =>
      have d' : φ.qr ≤ q := by omega
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, e⟩ := matching R q h x
        exact ⟨y, (ih q d' e).mpr hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, e⟩ := matching R q h.symm y
        exact ⟨x, (ih q d' e).mpr hy⟩

def cap (r k : Nat) : Nat → Nat
  | 0 => 2^(r*(k*k))
  | q+1 => 2^(r*(k*k)) * 2^(cap r (k+1) q)

noncomputable instance profileFintype (r k q : Nat) : Fintype (Profile r k q) := by
  classical
  induction q generalizing k with
  | zero => rw [Profile]; infer_instance
  | succ q ih =>
    letI := ih (k+1)
    rw [Profile]
    infer_instance

theorem profile_count (r k q : Nat) : Fintype.card (Profile r k q) = cap r k q := by
  classical
  induction q generalizing k with
  | zero =>
    have e : Profile r k 0 = Diagram r k := by rw [Profile]
    rw [Fintype.card_congr (Equiv.cast e)]
    simp [Diagram, cap]
  | succ q ih =>
    have e : Profile r k (q+1) = (Diagram r k × Set (Profile r (k+1) q)) := by rw [Profile]
    rw [Fintype.card_congr (Equiv.cast e)]
    simp [Diagram, cap, ih]

def names (R : Rel r U) (q : Nat) (x : U) : Prop :=
  ∃ φ : Form r 1, φ.qr ≤ q ∧ ∀ y, holds R φ (fun _ => y) ↔ y = x

abbrev Named (R : Rel r U) (q : Nat) := {x // names R q x}

def fingerprint (R : Rel r U) (q : Nat) (x : Named R q) : Profile r 1 q :=
  profile R q 1 (fun _ => x.val)

theorem separates (R : Rel r U) (q : Nat) : Function.Injective (fingerprint R q) := by
  intro x y e
  obtain ⟨p, d, h⟩ := x.property
  have he := invariant R p q d (a := fun _ => x.val) (b := fun _ => y.val) e
  exact Subtype.ext ((h y.val).mp (he.mp ((h x.val).mpr rfl))).symm

noncomputable instance namedFintype (R : Rel r U) (q : Nat) : Fintype (Named R q) :=
  Fintype.ofInjective _ (separates R q)

theorem name_bound (R : Rel r U) (q : Nat) : Fintype.card (Named R q) ≤ cap r 1 q := by
  rw [← profile_count]
  exact Fintype.card_le_of_injective _ (separates R q)

-- A finite conjunction does not increase quantifier rank.
theorem finite_conj (R : Rel r U) (q : Nat) (p : Fin r) (i : Fin k)
    {ι : Type} (s : Finset ι) (P : ι → (Fin k → U) → Prop)
    (realize : ∀ t, ∃ φ : Form r k, φ.qr ≤ q ∧ ∀ a, holds R φ a ↔ P t a) :
    ∃ φ : Form r k, φ.qr ≤ q ∧ ∀ a, holds R φ a ↔ ∀ t ∈ s, P t a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let e : Form r k := .atom p i i
    refine ⟨.neg (.conj e (.neg e)), by simp [e, Form.qr], ?_⟩
    intro a
    simp [holds]
  | @insert t s _ ih =>
    obtain ⟨φ, h, a⟩ := realize t
    obtain ⟨ψ, g, b⟩ := ih
    exact ⟨.conj φ ψ, max_le h g, fun x => by simp [holds, a, b]⟩

-- Every profile, realized or not, has a characteristic formula.
theorem characteristic (R : Rel r U) (p : Fin r) (i : Fin k) (q : Nat)
    (t : Profile r k q) :
    ∃ φ : Form r k, φ.qr ≤ q ∧ ∀ a, holds R φ a ↔ profile R q k a = t := by
  classical
  have diag {k : Nat} (i : Fin k) (d : Diagram r k) :
      ∃ φ : Form r k, φ.qr ≤ 0 ∧ ∀ a, holds R φ a ↔ diagram R a = d := by
    let P := fun (s : Fin r × Fin k × Fin k) (a : Fin k → U) =>
      (s ∈ diagram R a ↔ s ∈ d)
    have make (s : Fin r × Fin k × Fin k) :
        ∃ φ : Form r k, φ.qr ≤ 0 ∧ ∀ a, holds R φ a ↔ P s a := by
      let e : Form r k := .atom s.1 s.2.1 s.2.2
      have h (a : Fin k → U) : holds R e a ↔ s ∈ diagram R a := Iff.rfl
      by_cases hs : s ∈ d
      · exact ⟨e, le_rfl, fun a => by simp [P, hs, h]⟩
      · exact ⟨.neg e, le_rfl, fun a => by simp only [P, holds, h, hs, iff_false]⟩
    obtain ⟨φ, h, b⟩ := finite_conj R 0 p i Finset.univ P make
    exact ⟨φ, h, fun a => by rw [b]; simp [P, Set.ext_iff]⟩
  induction q generalizing k with
  | zero => exact diag i t
  | succ q ih =>
    change Diagram r k × Set (Profile r (k+1) q) at t
    obtain ⟨d, S⟩ := t
    let P := fun (s : Profile r (k+1) q) (a : Fin k → U) =>
      ((∃ x, profile R q (k+1) (extend a x) = s) ↔ s ∈ S)
    have make (s : Profile r (k+1) q) :
        ∃ φ : Form r k, φ.qr ≤ q+1 ∧ ∀ a, holds R φ a ↔ P s a := by
      obtain ⟨ψ, g, b⟩ := ih 0 s
      by_cases hs : s ∈ S
      · exact ⟨.ex ψ, Nat.succ_le_succ g, fun a => by simp [P, hs, holds, b]⟩
      · exact ⟨.neg (.ex ψ), Nat.succ_le_succ g, fun a => by simp [P, hs, holds, b]⟩
    obtain ⟨φ, h, b⟩ := finite_conj R (q+1) p i Finset.univ P make
    obtain ⟨ψ, g, c⟩ := diag i d
    refine ⟨.conj ψ φ, max_le (le_trans g (Nat.zero_le _)) h, ?_⟩
    intro a
    change (holds R ψ a ∧ holds R φ a) ↔
      (diagram R a, Set.range fun x => profile R q (k+1) (extend a x)) = (d, S)
    simp [b, c, P, Set.ext_iff, Set.mem_range]

theorem names_iff (R : Rel r U) (p : Fin r) (q : Nat) (x : U) :
    names R q x ↔ ∀ y, profile R q 1 (fun _ => y) = profile R q 1 (fun _ => x) → y = x := by
  constructor
  · rintro ⟨φ, h, b⟩ y e
    exact (b y).mp ((invariant R φ q h (a := fun _ => y) (b := fun _ => x) e).mpr
      ((b x).mpr rfl))
  · intro h
    obtain ⟨φ, d, b⟩ := characteristic R p 0 q (profile R q 1 (fun _ => x))
    refine ⟨φ, d, fun y => (b _).trans ⟨h y, ?_⟩⟩
    rintro rfl
    rfl

-- The third slot is the graph of the total function with constant value m.
-- In particular no size bound on the values follows from the profile count.
def constantGraph (m : Nat) : Rel 3 Nat := fun p x y =>
  if p = 0 then decide (x = y) else if p = 1 then decide (x < y) else decide (y = m)

theorem unbounded_values (bound q : Nat) :
    ∃ m, bound < m ∧ names (constantGraph m) q m := by
  refine ⟨bound+1, Nat.lt_succ_self _, .atom 2 0 0, Nat.zero_le _, ?_⟩
  intro y
  change constantGraph (bound+1) 2 y y = true ↔ y = bound + 1
  simp [constantGraph]

end PaperVIII
