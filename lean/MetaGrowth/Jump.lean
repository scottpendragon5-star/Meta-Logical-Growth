import MetaGrowth.PropF
import Mathlib.Computability.PartrecCode

/-!
# Recovering the jump from a Busy Beaver upper bound (Paper I, Lemma 3.6(4), unrelativized)

Paper I, Lemma 3.6(4) says: if `g(n) ≥ BB_t^X(n)` for all `n`, then `X' ≤_T X ⊕ g`.
Mathlib has no oracle machine codes, so we formalize the unrelativized instance `X = ∅`,
with Mathlib's `Nat.Partrec.Code` as the machine model and the code number `c` itself as
the size measure (instead of the bit length of a program; the two differ by a monotone
change of variable).

* `halts c` : code `c` halts on input `c` (the diagonal halting problem `K`);
* `haltTime c` : the least `k` with `evaln k c c` defined (`0` if `c` does not halt);
* `BBt n` : the largest halting time of a halting code `c ≤ n` (time Busy Beaver);
* `halting_le_of_bound` : `K ≤_T g` for every `g` with `BBt ≤ g` pointwise;
* `cone_mono_of_shiftLe` : the sets computable from *every* pointwise upper bound of `f`
  only grow when `f` is replaced by `f'` with `f(n) ≤ f'(n+c)`. In particular this "common
  lower cone" is invariant under input-shift equivalence (used for Paper II, Theorem J).
-/

open Nat.Partrec Computability

namespace MetaGrowth

/-- Code number `c` halts on input `c`. -/
def halts (c : ℕ) : Prop := (Code.eval (Denumerable.ofNat Code c) c).Dom

open Classical in
/-- Characteristic function of the diagonal halting set `K`. -/
noncomputable def haltChar (c : ℕ) : ℕ := if halts c then 1 else 0

lemma halts_iff_evaln (c : ℕ) :
    halts c ↔ ∃ k, (Code.evaln k (Denumerable.ofNat Code c) c).isSome := by
  unfold halts
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem h)
    exact ⟨k, Option.isSome_iff_exists.2 ⟨_, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hk
    exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩

open Classical in
/-- Least halting time of `c` on input `c` (`0` if it does not halt). -/
noncomputable def haltTime (c : ℕ) : ℕ :=
  if h : halts c then Nat.find ((halts_iff_evaln c).1 h) else 0

lemma evaln_haltTime {c : ℕ} (h : halts c) :
    (Code.evaln (haltTime c) (Denumerable.ofNat Code c) c).isSome := by
  unfold haltTime
  simp only [h, ↓reduceDIte]
  exact Nat.find_spec ((halts_iff_evaln c).1 h)

/-- Time Busy Beaver: the largest halting time of a halting code `c ≤ n`. -/
noncomputable def BBt (n : ℕ) : ℕ := (Finset.range (n + 1)).sup haltTime

lemma haltTime_le_BBt {c n : ℕ} (h : c ≤ n) : haltTime c ≤ BBt n :=
  Finset.le_sup (f := haltTime) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

lemma BBt_mono : Monotone BBt := fun _ _ h =>
  Finset.sup_mono (Finset.range_subset_range.2 (Nat.succ_le_succ h))

/-- Halting is decided by running for `g c` steps, whenever `g` bounds the halting time. -/
lemma halts_iff_of_bound {g : ℕ → ℕ} (hg : ∀ n, BBt n ≤ g n) (c : ℕ) :
    halts c ↔ (Code.evaln (g c) (Denumerable.ofNat Code c) c).isSome := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (evaln_haltTime h)
    have hle : haltTime c ≤ g c := (haltTime_le_BBt le_rfl).trans (hg c)
    exact Option.isSome_iff_exists.2 ⟨x, Code.evaln_mono hle hx⟩
  · intro h
    exact (halts_iff_evaln c).2 ⟨_, h⟩

private lemma primrec_stepTest :
    Primrec₂ (fun c k : ℕ =>
      if (Code.evaln k (Denumerable.ofNat Code c) c).isSome = true then 1 else 0) := by
  have h1 : Primrec (fun p : ℕ × ℕ => Code.evaln p.2 (Denumerable.ofNat Code p.1) p.1) :=
    Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.snd ((Primrec.ofNat Code).comp Primrec.fst))
        Primrec.fst)
  have h2 : Primrec (fun p : ℕ × ℕ =>
      (Code.evaln p.2 (Denumerable.ofNat Code p.1) p.1).isSome) :=
    Primrec.option_isSome.comp h1
  exact Primrec.ite (Primrec.eq.comp h2 (Primrec.const true)) (Primrec.const 1)
    (Primrec.const 0)

/-- **Lemma 3.6(4), unrelativized.** Every pointwise upper bound of the time Busy Beaver
computes the halting problem: `K ≤_T g`. -/
theorem halting_le_of_bound {g : ℕ → ℕ} (hg : ∀ n, BBt n ≤ g n) :
    (fun c => Part.some (haltChar c)) ≤ᵀ (fun n => Part.some (g n)) := by
  have hO : Nat.RecursiveIn {fun n => Part.some (g n)} (fun n => Part.some (g n)) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  refine RecursiveIn.iff_nat.2 ?_
  refine (recIn_comp_prim (h := g) hO primrec_stepTest Primrec.id).of_eq (fun c => ?_)
  classical
  simp only [id, haltChar]
  by_cases h : halts c
  · simp [(halts_iff_of_bound hg c).1 h, h]
  · have h' : ¬ (Code.evaln (g c) (Denumerable.ofNat Code c) c).isSome = true :=
      fun h' => h ((halts_iff_of_bound hg c).2 h')
    simp [h', h]

/-- The same conclusion from a bound that holds only up to a constant input shift. -/
theorem halting_le_of_shift_bound {g : ℕ → ℕ} {s : ℕ} (hg : ∀ n, BBt n ≤ g (n + s)) :
    (fun c => Part.some (haltChar c)) ≤ᵀ (fun n => Part.some (g n)) := by
  have hO : Nat.RecursiveIn {fun n => Part.some (g n)} (fun n => Part.some (g n)) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have hs : (fun n => Part.some (g (n + s))) ≤ᵀ (fun n => Part.some (g n)) :=
    RecursiveIn.iff_nat.2 <| (recIn_comp_prim (h := g) hO (Primrec.snd (α := ℕ) (β := ℕ)).to₂
      (Primrec.nat_add.comp Primrec.id (Primrec.const s))).of_eq (fun n => by simp)
  exact (halting_le_of_bound hg).trans hs

/-! ### Common lower cones of upper bounds -/

/-- The functions computable from every pointwise upper bound of `f`. -/
def lowerCone (f : ℕ → ℕ) : Set (ℕ →. ℕ) :=
  {B | ∀ g : ℕ → ℕ, (∀ n, f n ≤ g n) → B ≤ᵀ (fun n => Part.some (g n))}

/-- If `f(n) ≤ f'(n + c)` for all `n`, every upper bound of `f'` yields (by a computable
shift) an upper bound of `f`, so `lowerCone f ⊆ lowerCone f'`. -/
theorem cone_mono_of_shiftLe {f f' : ℕ → ℕ} {c : ℕ} (h : ∀ n, f n ≤ f' (n + c)) :
    lowerCone f ⊆ lowerCone f' := by
  intro B hB g hg
  have hO : Nat.RecursiveIn {fun n => Part.some (g n)} (fun n => Part.some (g n)) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have hs : (fun n => Part.some (g (n + c))) ≤ᵀ (fun n => Part.some (g n)) :=
    RecursiveIn.iff_nat.2 <| (recIn_comp_prim (h := g) hO (Primrec.snd (α := ℕ) (β := ℕ)).to₂
      (Primrec.nat_add.comp Primrec.id (Primrec.const c))).of_eq (fun n => by simp)
  exact (hB (fun n => g (n + c)) (fun n => (h n).trans (hg (n + c)))).trans hs

/-- Input-shift equivalent functions have the same common lower cone
(Paper II, Theorem J: the HYP characterization transfers from `R` to `τ`). -/
theorem cone_eq_of_shiftEquiv {f f' : ℕ → ℕ} {c c' : ℕ} (h : ∀ n, f n ≤ f' (n + c))
    (h' : ∀ n, f' n ≤ f (n + c')) : lowerCone f = lowerCone f' :=
  Set.Subset.antisymm (cone_mono_of_shiftLe h) (cone_mono_of_shiftLe h')

/-- The halting problem lies in the lower cone of every function that dominates the time
Busy Beaver up to an input shift. -/
theorem halting_mem_cone {f : ℕ → ℕ} {s : ℕ} (hf : ∀ n, BBt n ≤ f (n + s)) :
    (fun c => Part.some (haltChar c)) ∈ lowerCone f :=
  fun _ hg => halting_le_of_shift_bound (fun n => (hf n).trans (hg (n + s)))

end MetaGrowth

namespace MetaGrowth

/-- If `h` is computable in `O`, so is `n ↦ F n (h (r n))` for primitive recursive `F` and
computable `r`. -/
lemma recIn_comp_comp {O : Set (ℕ →. ℕ)} {h : ℕ → ℕ}
    (hh : Nat.RecursiveIn O (fun n => Part.some (h n))) {F : ℕ → ℕ → ℕ} (hF : Primrec₂ F)
    {r : ℕ → ℕ} (hr : Computable r) :
    Nat.RecursiveIn O (fun n => Part.some (F n (h (r n)))) := by
  have hr' : Nat.RecursiveIn O (fun n => Part.some (r n)) :=
    Nat.Partrec.recursiveIn (Partrec.nat_iff.1 hr)
  have h1 : Nat.RecursiveIn O (fun n => Part.some (h (r n))) :=
    (Nat.RecursiveIn.comp hh hr').of_eq (fun n => by simp)
  have hid : Nat.RecursiveIn O (fun n => Part.some n) :=
    Nat.Partrec.recursiveIn (Nat.Partrec.of_primrec Nat.Primrec.id)
  have h2 : Nat.RecursiveIn O (fun n => Part.some (Nat.pair n (h (r n)))) :=
    (Nat.RecursiveIn.pair hid h1).of_eq (fun n => by simp [Seq.seq])
  have hF' : Primrec (fun m : ℕ => F m.unpair.1 m.unpair.2) :=
    hF.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have hF'' : Nat.RecursiveIn O (fun m => Part.some (F m.unpair.1 m.unpair.2)) :=
    Nat.Partrec.recursiveIn (Nat.Partrec.of_primrec (Primrec.nat_iff.1 hF'))
  exact (Nat.RecursiveIn.comp hF'' h2).of_eq (fun n => by simp)

/-- **Generalized cone lemma** (review of v0.6, §5.3). If `f(n) ≤ f'(h(n))` for all
`n ≥ N`, with `h` computable, then every upper bound of `f'` yields, computably, an upper
bound of `f` (finitely many exceptions are patched by a finite table). Hence
`lowerCone f ⊆ lowerCone f'`. In particular `≈_Comp`-equivalent functions (Paper I,
Definition 2.2) have the same common lower cone. -/
theorem cone_mono_of_comp {f f' h : ℕ → ℕ} (hh : Computable h) {N : ℕ}
    (hf : ∀ n, N ≤ n → f n ≤ f' (h n)) : lowerCone f ⊆ lowerCone f' := by
  intro B hB g hg
  set L : List ℕ := (List.range N).map f
  let F : ℕ → ℕ → ℕ := fun n v => if n < N then L.getD n 0 else v
  have hF : Primrec₂ F :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.const N))
      ((Primrec.list_getD 0).comp (Primrec.const L) Primrec.fst) Primrec.snd
  have hO : Nat.RecursiveIn {fun n => Part.some (g n)} (fun n => Part.some (g n)) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have hs : (fun n => Part.some (F n (g (h n)))) ≤ᵀ (fun n => Part.some (g n)) :=
    RecursiveIn.iff_nat.2 (recIn_comp_comp (h := g) hO hF hh)
  refine (hB (fun n => F n (g (h n))) (fun n => ?_)).trans hs
  by_cases hn : n < N
  · simp [F, hn, L, List.getD_eq_getElem?_getD, List.getElem?_map]
  · simp only [F, hn, ↓reduceIte]
    exact (hf n (Nat.le_of_not_lt hn)).trans (hg (h n))

end MetaGrowth
