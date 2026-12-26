import MetaGrowth.HilbertBuild

/-! Uniform size and Hilbert combinators for families of formulas. -/
namespace MetaGrowth.Hardy.PA.Build
open Fm

theorem tw_shift (t : Tm) : tw t.shift ≤ 2 * tw t := by
  induction t <;> simp_all only [Tm.shift,Tm.subst,tw] <;> omega

theorem tw_sub (t : Tm) {B : ℕ} (hb : 1 ≤ B) (σ : ℕ → Tm) (h : ∀ i, tw (σ i) ≤ B) :
    tw (t.subst σ) ≤ t.size * B := by
  induction t with
  | var i => simpa [Tm.subst,Tm.size] using h i
  | zero | one => simpa [Tm.subst,tw,Tm.size] using hb
  | add t u ht hu | mul t u ht hu =>
    simp only [Tm.subst,Tm.size,tw,Nat.add_mul,Nat.one_mul]; omega

/-- A constant for a fixed formula. Avoid applying this bound to the
growing iterates themselves, where doubling at each binder is too loose. -/
def factor : Fm → ℕ
  | .eq s t | .lt s t => s.size + t.size + 1
  | .neg a => factor a + 1
  | .imp a b => factor a + factor b + 1
  | .all a => factor a * 2 + 1
  | .ball t a => t.size + factor a * 2 + 2

theorem wt_sub (a : Fm) {B : ℕ} (hb : 1 ≤ B) (σ : ℕ → Tm) (h : ∀ i, tw (σ i) ≤ B) :
    wt (a.subst σ) ≤ factor a * B := by
  have bigger {b : ℕ} (hb : 1 ≤ b) (f : ℕ → Tm) (hf : ∀ i, tw (f i) ≤ b) :
      ∀ i, tw (lift f i) ≤ 2*b := by
    intro i
    cases i with
    | zero => simp only [lift,tw]; omega
    | succ i => exact (tw_shift _).trans (Nat.mul_le_mul_left 2 (hf i))
  induction a generalizing B σ with
  | eq s t | lt s t =>
    have := tw_sub s hb σ h; have := tw_sub t hb σ h
    simp only [subst,wt,factor,Nat.add_mul,Nat.one_mul]; omega
  | neg a ih =>
    have := ih hb σ h
    simp only [subst,wt,factor,Nat.add_mul,Nat.one_mul]; omega
  | imp a b ha hc =>
    have := ha hb σ h; have := hc hb σ h
    simp only [subst,wt,factor,Nat.add_mul,Nat.one_mul]; omega
  | all a ih =>
    have := ih (by omega : 1 ≤ 2*B) _ (bigger hb σ h)
    simp only [subst,wt,factor,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]; omega
  | ball t a ih =>
    have := ih (by omega : 1 ≤ 2*B) _ (bigger hb σ h)
    have := tw_sub t hb σ h
    simp only [subst,wt,factor,Nat.add_mul,Nat.mul_assoc]; omega

variable {X : Type} [Dag.Sharing X] {w : X → ℕ} {Γ : X → Fm → Prop} {a b c : X → Fm}

theorem Linear.const (hw : ∀ x, 1 ≤ w x) (p : Fm) : Linear w (fun _ => p) :=
  ⟨⟨wt p + 1, fun x => Nat.le_mul_of_pos_right _ (hw x)⟩, fun _ _ _ => .const _⟩

theorem Linear.arr (ha : Linear w a) (hb : Linear w b) :
    Linear w (fun x => imp (a x) (b x)) := by
  refine ⟨?_,fun R h σ => (ha.2 R h σ).arr (hb.2 R h σ)⟩
  obtain ⟨d,hd⟩ := ha.1
  obtain ⟨e,he⟩ := hb.1
  refine ⟨d+e,fun x => ?_⟩
  rw [wt,Nat.add_mul]
  have := hd x; have := he x; omega

theorem Linear.not (ha : Linear w a) : Linear w (fun x => neg (a x)) := by
  refine ⟨?_,fun R h σ => (ha.2 R h σ).not⟩
  obtain ⟨d,hd⟩ := ha.1
  refine ⟨d+d,fun x => ?_⟩
  rw [wt,Nat.add_mul]
  have := hd x; omega

theorem Linear.forallF (ha : Linear w a) : Linear w (fun x => all (a x)) :=
  ⟨ha.not.1, fun R h σ => (ha.2 R h (lift σ)).univ⟩

theorem Script.k (ha : Linear w a) (hb : Linear w b) :
    Script w Γ (fun x => imp (a x) (imp (b x) (a x))) :=
  .logic (ha.arr (hb.arr ha)) (fun _ => .a1 _ _)

theorem Script.weaken (ha : Linear w a) (hb : Linear w b) (h : Script w Γ a) :
    Script w Γ (fun x => imp (b x) (a x)) := .mp h (.k ha hb) (hb.arr ha)

theorem Script.compose (ha : Linear w a) (hb : Linear w b) (hc : Linear w c)
    (h : Script w Γ (fun x => imp (a x) (b x)))
    (g : Script w Γ (fun x => imp (b x) (c x))) :
    Script w Γ (fun x => imp (a x) (c x)) :=
  .mp h (.mp (weaken (hb.arr hc) ha g)
    (.logic ((ha.arr (hb.arr hc)).arr ((ha.arr hb).arr (ha.arr hc)))
      (fun _ => .a2 _ _ _)) ((ha.arr hb).arr (ha.arr hc))) (ha.arr hc)

/-- Decode the positive branch of (b → ¬a) → ¬(¬a → b) using an
actual derivation from A1, A2, A3, MP and a proof of b. -/
theorem Script.decode (ha : Linear w a) (hb : Linear w b) (h : Script w Γ b)
    (g : Script w Γ (fun x => imp (imp (b x) (neg (a x)))
      (neg (imp (neg (a x)) (b x))))) : Script w Γ a := by
  have hc := ha.not.arr hb
  have hn := compose ha.not (hb.arr ha.not) hc.not (k ha.not hb) g
  have hp := weaken hc ha.not (weaken hb ha.not h)
  exact .mp hp (.mp hn (.logic ((ha.not.arr hc.not).arr ((ha.not.arr hc).arr ha))
    (fun _ => .a3 _ _)) ((ha.not.arr hc).arr ha)) ha

theorem Script.specialize (ha : Linear w (fun x => all (a x))) (hb : Linear w b)
    (h : Script w Γ (fun x => all (a x))) (t : X → Tm)
    (e : ∀ x, (a x).inst (t x) = b x) : Script w Γ b :=
  .mp h (.logic (ha.arr hb) (fun x => by rw [← e x]; exact .a4 _ _)) hb

end MetaGrowth.Hardy.PA.Build
