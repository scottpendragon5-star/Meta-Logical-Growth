import MetaGrowth.DagCache

/-!
# Finite Hilbert templates for Paper III

The target is the actual ordered proof of PAEmbed. A template can refer to
an earlier formula without copying its derivation. We charge an index v
by v+1, even though binary names would suffice. We also charge line breaks.
-/
namespace MetaGrowth.Hardy.PA.Build
open Fm

def tw : Tm → ℕ
  | .var v => v+1
  | .zero | .one => 1
  | .add s t | .mul s t => tw s + tw t + 1

def wt : Fm → ℕ
  | .eq s t | .lt s t => tw s + tw t + 1
  | .all a | .neg a => wt a + 1
  | .imp a b => wt a + wt b + 1
  | .ball t a => tw t + wt a + 2

theorem size_le (a : Fm) : a.size ≤ wt a := by
  have ht (t : Tm) : t.size ≤ tw t := by
    induction t <;> simp only [tw,Tm.size] <;> omega
  induction a with
  | eq s t | lt s t => simp only [size,wt]; have := ht s; have := ht t; omega
  | ball t a ih => simp only [size,wt]; have := ht t; omega
  | _ => simp only [size,wt]; omega

abbrev Book := Proof PAax
def cost (p : Book) := ∑ j ∈ Finset.range p.L, (wt (p.line j) + 1)

theorem len_le (p : Book) : p.len ≤ cost p :=
  Finset.sum_le_sum fun _ _ => (size_le _).trans (Nat.le_succ _)

def Seen (p : Book) (a : Fm) := ∃ j < p.L, p.line j = a
def Keeps (p q : Book) := ∀ ⦃a⦄, Seen p a → Seen q a

def empty : Book := ⟨0, fun _ => eq .zero .zero, by simp⟩

inductive Ready (p : Book) : Fm → Prop
  | pa {a} : PAax a → Ready p a
  | logic {a} : LogAx a → Ready p a
  | mp {a b} : Seen p a → Seen p (imp a b) → Ready p b
  | gen {a} : Seen p a → Ready p (all a)

def push (p : Book) (a : Fm) (h : Ready p a) : Book where
  L := p.L+1
  line j := if j < p.L then p.line j else a
  valid := by
    intro j hj
    by_cases hlt : j < p.L
    · simp only [ite_eq_left hlt]
      rcases p.valid j hlt with hp|hl|⟨u,hu,v,hv,e⟩|⟨u,hu,e⟩
      · exact .inl hp
      · exact .inr (.inl hl)
      · exact .inr (.inr (.inl ⟨u, hu, v, hv, by
          simp only [ite_eq_left (hu.trans hlt),ite_eq_left (hv.trans hlt),e]⟩))
      · exact .inr (.inr (.inr ⟨u, hu, by rw [ite_eq_left (hu.trans hlt)]; exact e⟩))
    · have : j = p.L := by omega
      subst j
      simp only [ite_eq_right (Nat.lt_irrefl _)]
      cases h with
      | pa h => exact .inl h
      | logic h => exact .inr (.inl h)
      | mp h₁ h₂ =>
        obtain ⟨u,hu,eu⟩ := h₁
        obtain ⟨v,hv,ev⟩ := h₂
        exact .inr (.inr (.inl ⟨u,hu,v,hv,by rw [ite_eq_left hu,ite_eq_left hv,eu,ev]⟩))
      | gen h =>
        obtain ⟨u,hu,eu⟩ := h
        exact .inr (.inr (.inr ⟨u,hu,by rw [ite_eq_left hu,eu]⟩))

theorem push_cost (p : Book) (a : Fm) (h : Ready p a) :
    cost (push p a h) = cost p + (wt a + 1) := by
  simp only [cost,push,Finset.sum_range_succ,ite_eq_right (Nat.lt_irrefl _)]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.mp hi)]

theorem push_keeps (p : Book) (a : Fm) (h : Ready p a) : Keeps p (push p a h) := by
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,Nat.lt_succ_of_lt hj,ite_eq_left hj⟩

theorem push_seen (p : Book) (a : Fm) (h : Ready p a) : Seen (push p a h) a :=
  ⟨p.L, Nat.lt_succ_self _, ite_eq_right (Nat.lt_irrefl _)⟩

theorem finish {p : Book} {a : Fm} (h : Seen p a) :
    ∃ q : Book, 0 < q.L ∧ q.line (q.L-1) = a ∧ cost q ≤ cost p := by
  obtain ⟨j,hj,rfl⟩ := h
  refine ⟨⟨j+1,p.line,fun i hi => p.valid i (by omega)⟩, Nat.succ_pos _, rfl, ?_⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

variable {X : Type} {w : X → ℕ} {Γ : X → Fm → Prop} {a b : X → Fm}

/-- The tree estimate includes the line break. For repeated templates
also keep the cost of the syntax outside a shared table, uniformly
under every fixed substitution (including shifts below binders). -/
def Linear [Dag.Sharing X] (w : X → ℕ) (a : X → Fm) :=
  (∃ c : ℕ, ∀ x, wt (a x) + 1 ≤ c * w x) ∧ Dag.LocalCost a

variable [Dag.Sharing X]

/-- A fixed proof tree with open references. The logical and PA axiom
checks are pointwise, including all de Bruijn substitutions. -/
inductive Script (w : X → ℕ) (Γ : X → Fm → Prop) : (X → Fm) → Prop
  | ref {a : X → Fm} : (∀ x, Γ x (a x)) → Script w Γ a
  | pa {a : X → Fm} : Linear w a → (∀ x, PAax (a x)) → Script w Γ a
  | logic {a : X → Fm} : Linear w a → (∀ x, LogAx (a x)) → Script w Γ a
  | mp {a b : X → Fm} : Script w Γ a → Script w Γ (fun x => imp (a x) (b x)) →
      Linear w b → Script w Γ b
  | gen {a : X → Fm} : Script w Γ a → Linear w (fun x => all (a x)) →
      Script w Γ (fun x => all (a x))

def Realize (w : X → ℕ) (Γ : X → Fm → Prop) (a : X → Fm) :=
  ∃ c : ℕ, ∀ x (p : Book), (∀ ⦃u⦄, Γ x u → Seen p u) →
    ∃ q : Book, Keeps p q ∧ Seen q (a x) ∧ cost q ≤ cost p + c * w x

private theorem emit (hl : Linear w a)
    (h : ∃ c : ℕ, ∀ x (p : Book), (∀ ⦃u⦄, Γ x u → Seen p u) →
      ∃ q : Book, Keeps p q ∧ Ready q (a x) ∧ cost q ≤ cost p + c * w x) :
    Realize w Γ a := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := hl.1
  refine ⟨c+d, fun x p hp => ?_⟩
  obtain ⟨q,hq,hr,he⟩ := hc x p hp
  refine ⟨push q _ hr, fun _ h => push_keeps _ _ _ (hq h), push_seen _ _ _, ?_⟩
  rw [push_cost,Nat.add_mul]
  have := hd x
  omega

theorem compile (t : Script w Γ a) : Realize w Γ a := by
  induction t with
  | ref h => exact ⟨0,fun x p hp => ⟨p,fun _ h => h,hp (h x),by simp⟩⟩
  | pa hl h => exact emit hl ⟨0,fun x p _ => ⟨p,fun _ h => h,.pa (h x),by simp⟩⟩
  | logic hl h => exact emit hl ⟨0,fun x p _ => ⟨p,fun _ h => h,.logic (h x),by simp⟩⟩
  | gen _ hl ih =>
    obtain ⟨c,hc⟩ := ih
    refine emit hl ⟨c,fun x p hp => ?_⟩
    obtain ⟨q,hq,ha,he⟩ := hc x p hp
    exact ⟨q,hq,.gen ha,he⟩
  | mp _ _ hl ih₁ ih₂ =>
    obtain ⟨c,hc⟩ := ih₁
    obtain ⟨d,hd⟩ := ih₂
    refine emit hl ⟨c+d,fun x p hp => ?_⟩
    obtain ⟨q,hq,ha,he⟩ := hc x p hp
    obtain ⟨r,hr,hi,hf⟩ := hd x q (fun _ h => hq (hp h))
    refine ⟨r,fun _ h => hr (hq h),.mp (hr ha) hi,?_⟩
    rw [Nat.add_mul]; omega

end MetaGrowth.Hardy.PA.Build
