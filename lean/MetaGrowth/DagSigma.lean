import MetaGrowth.DagEffective

/-! Lightface Sigma-0-2 for affine comparison. The input families are
uniformly total. There is no promise that arbitrary machine indices
decide valid caps. -/
namespace MetaGrowth.Hardy.PA.Dag.Effective
open Inclusion Computable Bits Bits.Adaptive
open Spectrum (Compare)

variable {X : Type} [Primcodable X]

def SigmaTwo (P : X → Prop) :=
  ∃ b : X × ℕ → ℕ → Bool, Computable₂ b ∧ ∀ x, P x ↔ ∃ i, ∀ t, b (x,i) t = true

def Complete (Q : X → Prop) :=
  SigmaTwo Q ∧ ∀ P : ℕ → Prop, SigmaTwo P →
    ∃ f : ℕ → X, Computable f ∧ ∀ x, P x ↔ Q (f x)

theorem rate_comp (m : Mode) : Computable (fun n => rate m (n+1)) := by
  cases m with
  | relative => exact Computable.const 1
  | fixed =>
    have pow : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
    have log : Primrec (fun n : ℕ => (n+1).log2) := by
      have h : PrimrecRel (fun n i : ℕ => 2^i ≤ n+1) :=
        Primrec.nat_le.comp (pow.comp (Primrec.const 2) Primrec.snd)
          (Primrec.succ.comp Primrec.fst)
      apply (Primrec.nat_findGreatest Primrec.succ h).of_eq
      intro n
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨((Nat.log2_lt (Nat.succ_ne_zero n)).mpr Nat.lt_two_pow_self).le,
        fun _ => Nat.log2_self_le (Nat.succ_ne_zero n),?_⟩
      intro i hi _
      exact ((Nat.log2_lt (Nat.succ_ne_zero n)).mp hi).not_ge
    exact Computable.succ.comp log.to_comp

def checkFit (m : Mode) (n d b : ℕ) : Bool :=
  decide (n*rate m (n+1) ≤ d) && decide (n*n*rate m (n+1) ≤ d*b)

theorem checkFit_comp (m : Mode) {n d b : X → ℕ} (hn : Computable n) (hd : Computable d)
    (hb : Computable b) : Computable (fun x => checkFit m (n x) (d x) (b x)) := by
  have r := (rate_comp m).comp hn
  have l := Primrec.nat_le.decide.to_comp
  have u := Primrec.nat_mul.to_comp
  exact (Primrec.dom_bool₂ (· && ·)).to_comp.comp (l.comp (u.comp hn r) hd)
    (l.comp (u.comp (u.comp hn hn) r) (u.comp hd hb))

theorem checkFit_iff (m : Mode) (f : ℕ → ℕ) (n d : ℕ) :
    checkFit m n d (f d) = true ↔ Fits m f d n := by simp [checkFit,Fits]

theorem bridge (s : Format) {f : ℕ → ℕ} (h : General.Rule f) :
    degree (Smoothing.envelope s h) = degree (G (mode s) h) := by
  cases s with
  | relative | fixed => rfl
  | structural =>
    obtain ⟨x,y⟩ := General.general_growth h
    obtain ⟨p,q⟩ := growth .relative h
    have e : calibrated .relative f = General.calibration f := by
      funext L
      simp [calibrated,height,rate,General.calibration,General.height]
    rw [e] at p q
    exact degree_eq.mpr ⟨x.trans q,p.trans y⟩

theorem compare_test (s t : Format) {f g : ℕ → ℕ} (h : General.Rule f) (k : General.Rule g) :
    Compare (Smoothing.envelope s h) (Smoothing.envelope t k) ↔
      ∃ C : ℕ, ∀ n d, Fits (mode s) f d n → Fits (mode t) g (C*d) n := by
  rw [← degree_le,bridge,bridge,degree_le,compare_scale]
  constructor
  · rintro ⟨C,v⟩
    refine ⟨C,fun n d e => ?_⟩
    by_cases z : n = 0
    · simp [Fits,z]
    exact (scale_le k).mp ((v n (by omega)).trans (Nat.mul_le_mul_left C ((scale_le h).mpr e)))
  · rintro ⟨C,v⟩
    exact ⟨C,fun n _ => (scale_le k).mpr (v n _ (fits _ h n))⟩

/-- Uniform upper bound, even between different formats. The universal
variable encodes both the threshold index and the proposed scale. -/
theorem comparison_sigma (s t : Format) {f g : X → ℕ → ℕ}
    (hf : Computable₂ f) (hg : Computable₂ g)
    (h : ∀ x, General.Rule (f x)) (k : ∀ x, General.Rule (g x)) :
    SigmaTwo (fun x => Compare (Smoothing.envelope s (h x)) (Smoothing.envelope t (k x))) := by
  let b := fun a : (X × ℕ) × ℕ =>
    let n := (Nat.unpair a.2).1
    let d := (Nat.unpair a.2).2
    let z := a.1.2 * d
    !(checkFit (mode s) n d (f a.1.1 d)) || checkFit (mode t) n z (g a.1.1 z)
  have hb : Computable b := by
    have n : Computable (fun a : (X × ℕ) × ℕ => (Nat.unpair a.2).1) := fst.comp (unpair.comp snd)
    have d : Computable (fun a : (X × ℕ) × ℕ => (Nat.unpair a.2).2) := snd.comp (unpair.comp snd)
    have z := Primrec.nat_mul.to_comp.comp (snd.comp fst) d
    exact (Primrec.dom_bool₂ (fun u v => !u || v)).to_comp.comp
      (checkFit_comp _ n d (hf.comp (fst.comp fst) d))
      (checkFit_comp _ n z (hg.comp (fst.comp fst) z))
  refine ⟨_,hb.to₂,fun x => ?_⟩
  dsimp only
  rw [compare_test]
  apply exists_congr
  intro C
  have e (n d : ℕ) : b ((x,C),Nat.pair n d) = true ↔
      (Fits (mode s) (f x) d n → Fits (mode t) (g x) (C*d) n) := by
    rw [← checkFit_iff,← checkFit_iff]
    simp only [b,Nat.unpair_pair]
    cases checkFit (mode s) n d (f x d) <;> simp
  constructor
  · intro H i
    simpa using (e _ _).mpr (H (Nat.unpair i).1 (Nat.unpair i).2)
  · exact fun H n d => (e n d).mp (H _)

end MetaGrowth.Hardy.PA.Dag.Effective
