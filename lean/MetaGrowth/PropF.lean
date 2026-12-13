import MetaGrowth.Basic
import Mathlib.Computability.TuringDegree

/-!
# Description languages, and Proposition F: equal growth, different degrees

* `langK len val` turns a description language (a type `D` of descriptions with a length
  and a value map) into the complexity function of a `DescSystem`.
* Proposition F (review of v0.4, §6.1): for every oracle `A : ℕ → Bool` there is a
  description system `sysF A` whose envelope is
  `G_A(n) = 2^n - 1 + χ_A(n-1)` for `n ≥ 1`. Hence `G_A ≈_{+O(1)} G_∅` while
  `G_A ≡_T χ_A`: input-shift equivalence of envelopes does not determine Turing degree.

The example deliberately plants the bits of `A`; it is not claimed to be a "natural"
system (problem Q2'' in the research notes remains open for natural systems).
-/

open Set Computability

namespace MetaGrowth

section Lang

variable {D : Type*} (len : D → ℕ) (val : D → ℕ)

/-- Complexity function of a description language. -/
noncomputable def langK (m : ℕ) : ℕ∞ := ⨅ (d : D) (_ : val d = m), (len d : ℕ∞)

variable {len val}

lemma langK_le_iff {m n : ℕ} : langK len val m ≤ n ↔ ∃ d, val d = m ∧ len d ≤ n := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ langK len val m :=
      le_iInf₂ fun d hd => by exact_mod_cast Nat.succ_le_of_lt (hne d hd)
    have := h1.trans h
    norm_cast at this
    omega
  · rintro ⟨d, rfl, h⟩
    unfold langK
    exact le_trans (iInf₂_le (f := fun (d' : D) (_ : val d' = val d) => (len d' : ℕ∞)) d rfl)
      (by exact_mod_cast h)

/-- The description system of a language with finitely many descriptions of each
bounded length. -/
noncomputable def DescSystem.ofLang (hfin : ∀ n, {d | len d ≤ n}.Finite) : DescSystem where
  K := langK len val
  finite_le n := by
    apply ((hfin n).image val).subset
    intro m hm
    obtain ⟨d, hd, hl⟩ := langK_le_iff.1 hm
    exact ⟨d, hl, hd⟩

end Lang

/-! ### The example system -/

/-- Descriptions: a tag bit and a binary string, represented as `(tag, ℓ, v)` with
`v < 2^ℓ` (the binary strings of length `ℓ` are in bijection with `v < 2^ℓ`). -/
abbrev DescF := {p : Bool × ℕ × ℕ // p.2.2 < 2 ^ p.2.1}

/-- length of `(tag, s)` is `1 + |s|` -/
def lenF (d : DescF) : ℕ := d.1.2.1 + 1

/-- tag `0` names `val(s)`, tag `1` names `2 val(s) + χ_A(|s|)` -/
def valF (A : ℕ → Bool) (d : DescF) : ℕ :=
  if d.1.1 then 2 * d.1.2.2 + (A d.1.2.1).toNat else d.1.2.2

lemma lenF_finite (n : ℕ) : {d : DescF | lenF d ≤ n}.Finite := by
  have hS : ((univ : Set Bool) ×ˢ (Iic n ×ˢ Iio (2 ^ n))).Finite :=
    finite_univ.prod ((finite_Iic n).prod (finite_Iio _))
  apply (hS.preimage Subtype.val_injective.injOn).subset
  intro d hd
  simp only [mem_ofPred_eq, lenF] at hd
  have h1 : 2 ^ d.1.2.1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [mem_preimage, mem_prod, mem_univ, mem_Iic, mem_Iio, true_and]
  exact ⟨by omega, lt_of_lt_of_le d.2 h1⟩

/-- The system `S_A` of Proposition F. -/
noncomputable def sysF (A : ℕ → Bool) : DescSystem :=
  DescSystem.ofLang (len := lenF) (val := valF A) lenF_finite

lemma described_sysF (A : ℕ → Bool) (n m : ℕ) :
    m ∈ (sysF A).described n ↔ ∃ d, valF A d = m ∧ lenF d ≤ n :=
  langK_le_iff

/-- Explicit envelope of `S_A`. -/
theorem G_sysF (A : ℕ → Bool) (n : ℕ) :
    (sysF A).G n = if n = 0 then 1 else 2 ^ n - 1 + (A (n - 1)).toNat := by
  unfold DescSystem.G
  split_ifs with hn
  · subst hn
    have : (sysF A).described 0 = ∅ := by
      ext m
      simp only [described_sysF, lenF, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro d _; omega
    rw [this, csSup_empty]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hχ : (A k).toNat ≤ 1 := Bool.toNat_le _
    have hP : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    set M := 2 * (2 ^ k - 1) + (A k).toNat
    have hgreat : IsGreatest ((sysF A).described (k + 1)) M := by
      constructor
      · rw [described_sysF]
        refine ⟨⟨(true, k, 2 ^ k - 1), by simp only; omega⟩, ?_, ?_⟩
        · simp [valF, M]
        · simp [lenF]
      · intro m hm
        rw [described_sysF] at hm
        obtain ⟨⟨⟨b, l, v⟩, hv⟩, rfl, hl⟩ := hm
        simp only [lenF] at hl
        simp only at hv
        have hlk : 2 ^ l ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hχl : (A l).toNat ≤ 1 := Bool.toNat_le _
        cases b
        · simp only [valF, Bool.false_eq_true, ↓reduceIte, M]
          omega
        · simp only [valF, ↓reduceIte, M]
          rcases Nat.lt_or_ge l k with hlt | hge
          · have : 2 ^ (l + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hP' : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
            omega
          · have : l = k := by omega
            subst this
            omega
    rw [hgreat.csSup_eq]
    omega

theorem G_sysF_empty (n : ℕ) :
    (sysF fun _ => false).G n = if n = 0 then 1 else 2 ^ n - 1 := by
  rw [G_sysF]; simp

/-- Proposition F, growth part: `G_A ≈_{+O(1)} G_∅` for every oracle `A`. -/
theorem propF_shiftEquiv (A : ℕ → Bool) :
    ShiftEquiv (fun n => ((sysF A).G n : ℕ∞)) (fun n => ((sysF fun _ => false).G n : ℕ∞)) := by
  refine ⟨⟨1, fun n => ?_⟩, ⟨0, fun n => ?_⟩⟩
  · simp only [G_sysF, Bool.toNat_false]
    have hχ : (A (n - 1)).toNat ≤ 1 := Bool.toNat_le _
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hP : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    split_ifs <;> norm_cast <;> omega
  · simp only [G_sysF, Bool.toNat_false, add_zero]
    have hχ : (A (n - 1)).toNat ≤ 1 := Bool.toNat_le _
    split_ifs <;> norm_cast <;> omega

/-! ### Turing equivalence `G_A ≡_T A` -/

private lemma recIn_id {O : Set (ℕ →. ℕ)} : Nat.RecursiveIn O (fun n => Part.some n) :=
  Nat.Partrec.recursiveIn (Nat.Partrec.of_primrec Nat.Primrec.id)

private lemma recIn_prim {O : Set (ℕ →. ℕ)} {r : ℕ → ℕ} (hr : Primrec r) :
    Nat.RecursiveIn O (fun n => Part.some (r n)) :=
  Nat.Partrec.recursiveIn (Nat.Partrec.of_primrec (Primrec.nat_iff.1 hr))

/-- If `h` is computable in `O`, so is `n ↦ F n (h (r n))` for primitive recursive `F, r`. -/
lemma recIn_comp_prim {O : Set (ℕ →. ℕ)} {h : ℕ → ℕ}
    (hh : Nat.RecursiveIn O (fun n => Part.some (h n))) {F : ℕ → ℕ → ℕ} (hF : Primrec₂ F)
    {r : ℕ → ℕ} (hr : Primrec r) :
    Nat.RecursiveIn O (fun n => Part.some (F n (h (r n)))) := by
  have h1 : Nat.RecursiveIn O (fun n => Part.some (h (r n))) :=
    (Nat.RecursiveIn.comp hh (recIn_prim hr)).of_eq (fun n => by simp)
  have h2 : Nat.RecursiveIn O (fun n => Part.some (Nat.pair n (h (r n)))) :=
    (Nat.RecursiveIn.pair recIn_id h1).of_eq (fun n => by simp [Seq.seq])
  have hF' : Primrec (fun m : ℕ => F m.unpair.1 m.unpair.2) :=
    hF.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact (Nat.RecursiveIn.comp (recIn_prim hF') h2).of_eq (fun n => by simp)

private lemma primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) :=
  Primrec.nat_iff.2 ((Nat.Primrec.pow.comp ((Nat.Primrec.const 2).pair Nat.Primrec.id)).of_eq
    (fun n => by simp [Nat.unpaired]))

/-- Proposition F, degree part: `G_A ≡_T A` (as total functions `ℕ → ℕ`). -/
theorem propF_turingEquivalent (A : ℕ → Bool) :
    (fun n => Part.some ((sysF A).G n)) ≡ᵀ (fun n => Part.some ((A n).toNat)) := by
  have hA : Nat.RecursiveIn {fun n => Part.some ((A n).toNat)}
      (fun n => Part.some ((A n).toNat)) := Nat.RecursiveIn.oracle _ (mem_singleton _)
  have hG : Nat.RecursiveIn {fun n => Part.some ((sysF A).G n)}
      (fun n => Part.some ((sysF A).G n)) := Nat.RecursiveIn.oracle _ (mem_singleton _)
  constructor
  · -- `G_A n = if n = 0 then 1 else 2^n - 1 + χ_A(n-1)`
    refine RecursiveIn.iff_nat.2 ?_
    have hF : Primrec₂ (fun n v : ℕ => if n = 0 then 1 else 2 ^ n - 1 + v) := by
      refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 1) ?_
      exact Primrec.nat_add.comp (Primrec.nat_sub.comp (primrec_two_pow.comp Primrec.fst)
        (Primrec.const 1)) Primrec.snd
    exact (recIn_comp_prim (h := fun n => (A n).toNat) hA hF Primrec.pred).of_eq
      (fun n => by rw [G_sysF, Nat.pred_eq_sub_one])
  · -- `χ_A j = G_A (j+1) + 1 - 2^(j+1)`
    refine RecursiveIn.iff_nat.2 ?_
    have hF : Primrec₂ (fun j v : ℕ => v + 1 - 2 ^ (j + 1)) :=
      Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
        (primrec_two_pow.comp (Primrec.succ.comp Primrec.fst))
    refine (recIn_comp_prim (h := fun n => (sysF A).G n) hG hF Primrec.succ).of_eq
      (fun j => ?_)
    have hχ : (A j).toNat ≤ 1 := Bool.toNat_le _
    have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    simp only [G_sysF, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    congr 1
    omega

end MetaGrowth
