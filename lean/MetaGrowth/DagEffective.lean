import MetaGrowth.DagSmooth
import Mathlib.Computability.PartrecCode

/-! Uniformly computable sharing rules for computably presented orders.
Computability is Mathlib's partial recursive notion throughout. -/
namespace MetaGrowth.Hardy.PA.Dag.Effective
open Inclusion Computable

variable {X : Type} [Primcodable X]

theorem iterate_comp (F : X → ℕ → ℕ) (b : ℕ) (step : X → ℕ × ℕ → ℕ)
    (hs : Computable₂ step) (z : ∀ x, F x 0 = b)
    (s : ∀ x i, F x (i+1) = step x (i,F x i)) : Computable₂ F := by
  apply Computable₂.mk
  have h : Computable₂ (fun a : X × ℕ => step a.1) :=
    Computable₂.mk (hs.comp (fst.comp fst) snd)
  apply (Computable.nat_rec snd (Computable.const b) h).of_eq
  rintro ⟨x,n⟩
  change Nat.rec (motive := fun _ => ℕ) b (fun i r => step x (i,r)) n = F x n
  induction n with
  | zero => exact (z x).symm
  | succ n ih => rw [s]; exact congrArg (fun r => step x (n,r)) ih

theorem jump_comp : Computable jump := by
  have h : Primrec₂ (fun _ : ℕ => fun y : ℕ => y^4) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp₂ Primrec.snd.to₂ (Primrec.const 4).to₂
  apply (Primrec.nat_rec₁ 2 h).to_comp.of_eq
  intro i
  induction i with
  | zero => rfl
  | succ n ih => rw [jump]; exact congrArg (fun r : ℕ => r^4) ih

/-- An ascending fold computes the same maximum as the early-exit scan. -/
def entry (a : Code) (d i : ℕ) :=
  if jump i ≤ d then (if enabled a i then jump i else 1) else 1

def fold (a : Code) (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => max (fold a d i) (entry a d i)

theorem fold_spec (a : Code) (d k z : ℕ) :
    fold a d k ≤ z ↔ 1 ≤ z ∧ ∀ i < k, jump i ≤ d → enabled a i = true → jump i ≤ z := by
  induction k with
  | zero => simp [fold]
  | succ k ih =>
    rw [fold,max_le_iff,ih]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      refine ⟨u,fun i l e r => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with h|rfl
      · exact v i h e r
      · simpa [entry,e,r] using w
    · rintro ⟨u,v⟩
      refine ⟨⟨u,fun i l => v i (by omega)⟩,?_⟩
      unfold entry
      split_ifs <;> first | exact u | exact v k (by omega) (by assumption) (by assumption)

theorem fold_eq (a : Code) (d : ℕ) : fold a d d = limit a d := by
  apply le_antisymm
  · exact (fold_spec _ _ _ _).mpr ⟨(limit_le.mp le_rfl).1,fun _ _ => active a⟩
  · obtain ⟨h,v⟩ := (fold_spec a d d _).mp le_rfl
    exact limit_le.mpr ⟨h,fun i e => v i (by have := jump_bound i; omega) e⟩

theorem limit_comp {a : X → Code} (ha : Computable₂ a) :
    Computable₂ (fun x => limit (a x)) := by
  have en : Computable₂ (fun x => enabled (a x)) := by
    apply Computable₂.mk
    apply (Computable.cond
      ((Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
        (Primrec.const 0)).to_comp) (Computable.const true)
      (ha.comp fst (Primrec.nat_div.to_comp.comp snd (Computable.const 2)))).of_eq
    intro p
    simp [enabled]
  have ce : Computable₂ (fun p : X × ℕ => entry (a p.1) p.2) := by
    apply Computable₂.mk
    apply (Computable.cond
      (Primrec.nat_le.decide.to_comp.comp (jump_comp.comp snd) (snd.comp fst))
      (Computable.cond (en.comp (fst.comp fst) snd) (jump_comp.comp snd)
        (Computable.const 1)) (Computable.const 1)).of_eq
    intro p
    simp [entry]
  have cf := iterate_comp (fun p : X × ℕ => fold (a p.1) p.2) 1
    (fun p y => max y.2 (entry (a p.1) p.2 y.1))
    (Computable₂.mk (Primrec.nat_max.to_comp.comp (snd.comp snd) (ce.comp fst (fst.comp snd))))
    (fun _ => rfl) (fun _ _ => rfl)
  exact Computable₂.mk ((cf.comp Computable.id snd).of_eq fun p => fold_eq _ _)

theorem smooth_comp {f : X → ℕ → ℕ} (h : Computable₂ f) :
    Computable₂ (fun x => Smoothing.smooth (f x)) :=
  iterate_comp _ 0 (fun x y => min (f x (y.1+1)) (y.2+1))
    (Computable₂.mk (Primrec.nat_min.to_comp.comp
      (h.comp fst (Computable.succ.comp (fst.comp snd))) (Computable.succ.comp (snd.comp snd))))
    (fun _ => rfl) (fun _ _ => rfl)

theorem cap_comp {a : X → Code} (h : Computable₂ a) :
    Computable₂ (fun x => Smoothing.cap (a x)) :=
  smooth_comp (limit_comp h)

/-- Repeat each encoded predecessor at arbitrarily large positions.
Invalid encodings contribute no bits. -/
def down (r : X → X → Bool) (x : X) : Code :=
  repeatBits fun i => Option.casesOn (Encodable.decode (α := X) i) false (fun y => r y x)

theorem down_comp {r : X → X → Bool} (hr : Computable₂ r) : Computable₂ (down r) := by
  apply Computable₂.mk
  exact Computable.option_casesOn (Computable.decode.comp (fst.comp (unpair.comp snd)))
    (Computable.const false) (Computable₂.mk (hr.comp snd (fst.comp fst)))

theorem universality [PartialOrder X] {r : X → X → Bool} (hr : Computable₂ r)
    (spec : ∀ x y, r x y = true ↔ x ≤ y) :
    Computable₂ (fun x => Smoothing.cap (down r x)) ∧
    ∀ (s : Format) (x y : X),
      Spectrum.Compare (Smoothing.rounded s (down r x)) (Smoothing.rounded s (down r y)) ↔
        x ≤ y := by
  refine ⟨cap_comp (down_comp hr),fun s x y => ?_⟩
  rw [Smoothing.comparison,and_iff_left le_rfl,down,down,repeat_iff]
  constructor
  · intro e
    have w := e (Encodable.encode x)
    simp only [Encodable.encodek] at w
    exact (spec _ _).mp (w ((spec _ _).mpr le_rfl))
  · intro h i
    cases Encodable.decode (α := X) i with
    | none => exact fun e => e
    | some z => exact fun e => (spec z y).mpr (((spec z x).mp e).trans h)

noncomputable def orderEmbedding [PartialOrder X] {r : X → X → Bool} (hr : Computable₂ r)
    (spec : ∀ x y, r x y = true ↔ x ≤ y) (s : Format) : X ↪o Degree :=
  OrderEmbedding.ofMapLEIff (fun x => degree (Smoothing.rounded s (down r x)))
    ((universality hr spec).2 s)

end MetaGrowth.Hardy.PA.Dag.Effective
