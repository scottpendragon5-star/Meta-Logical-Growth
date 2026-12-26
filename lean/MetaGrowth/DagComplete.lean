import MetaGrowth.DagSigma

/-! A single family of total, unit-step caps gives a many-one complete
comparison problem in each format. Only bounded evaluation is used
to generate the bits, even for partial programs. -/
namespace MetaGrowth.Hardy.PA.Dag.Effective
open Inclusion Computable
open Nat.Partrec.Code (eval evaln evaln_mono evaln_sound evaln_complete eval_curry)
open Spectrum (Compare)

abbrev Machine := Nat.Partrec.Code

def Missing (e : Machine) := ∃ i, ¬ (eval e i).Dom

/-- Compile the counterexample search to a partial recursive program,
then specialize its first parameter by s-m-n. -/
theorem reduce_missing (P : ℕ → Prop) (h : SigmaTwo P) :
    ∃ f : ℕ → Machine, Computable f ∧ ∀ x, P x ↔ Missing (f x) := by
  obtain ⟨b,hb,v⟩ := h
  let test := fun a : ℕ × ℕ => fun t => !(b a t)
  have ht : Computable₂ test := (Primrec.dom_bool (!·)).to_comp.comp₂ hb
  let search := fun x i : ℕ => Nat.rfind (fun t => Part.some (test (x,i) t))
  have hs : Partrec₂ search := Partrec.rfind ht.partrec₂
  obtain ⟨e,he⟩ := Nat.Partrec.Code.exists_code.mp (Partrec₂.unpaired'.mpr hs)
  refine ⟨e.curry,Nat.Partrec.Code.primrec₂_curry.to_comp.comp
    (Computable.const e) Computable.id,fun x => ?_⟩
  rw [v,Missing]
  apply exists_congr
  intro i
  rw [eval_curry,he]
  simp only [Nat.unpaired,Nat.unpair_pair,search]
  constructor
  · intro a hdom
    obtain ⟨t,u,_⟩ := Nat.rfind_dom.mp hdom
    simp [test,a t] at u
  · intro hdom t
    by_contra bad
    apply hdom
    exact Nat.rfind_dom.mpr ⟨t,by simp [test,bad],fun _ => trivial⟩

def halted (e : Machine) (t i : ℕ) := (evaln t e i).isSome

def candidate (e : Machine) : ℕ → ℕ
  | 0 => 0
  | t+1 => let i := candidate e t
           bif halted e t i then i+1 else i

def changes (e : Machine) : Code := fun t => halted e t (candidate e t)

theorem halted_comp : Computable₂ (fun e p => halted e p.1 p.2 : Machine → ℕ × ℕ → Bool) :=
  Computable₂.mk (Primrec.option_isSome.to_comp.comp
    (Nat.Partrec.Code.primrec_evaln.to_comp.comp (((fst.comp snd).pair fst).pair (snd.comp snd))))

theorem candidate_comp : Computable₂ candidate :=
  iterate_comp candidate 0 (fun e p => bif halted e p.1 p.2 then p.2+1 else p.2)
    (Computable₂.mk (Computable.cond (halted_comp.comp fst snd)
      (Computable.succ.comp (snd.comp snd)) (snd.comp snd))) (fun _ => rfl) (fun _ _ => rfl)

theorem changes_comp : Computable₂ changes :=
  Computable₂.mk (halted_comp.comp fst (snd.pair (candidate_comp.comp fst snd)))

theorem family_comp : Computable₂ (fun e => Smoothing.cap (changes e)) := cap_comp changes_comp

theorem step (e : Machine) (t : ℕ) :
    candidate e (t+1) = if changes e t then candidate e t+1 else candidate e t := by
  unfold changes
  rw [candidate]
  cases halted e t (candidate e t) <;> rfl

theorem halted_iff (e : Machine) (t i : ℕ) :
    halted e t i = true ↔ ∃ y, y ∈ evaln t e i := by
  unfold halted
  cases evaln t e i <;> simp

def emptyBits : Code := fun _ => false

theorem finite_changes (e : Machine) : Almost (changes e) emptyBits ↔ Missing e := by
  constructor
  · rintro ⟨N,v⟩
    have stable (t : ℕ) (h : N ≤ t) : candidate e t = candidate e N := by
      induction t, h using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        rw [step,ite_eq_right (fun w => Bool.false_ne_true (v i hi w)),ih]
    refine ⟨candidate e N,fun h => ?_⟩
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,u⟩ := evaln_complete.mp hy
    apply Bool.false_ne_true (v (max N t) (le_max_left _ _) ?_)
    unfold changes
    rw [stable _ (le_max_left _ _),halted_iff]
    exact ⟨_,evaln_mono (le_max_right _ _) u⟩
  · rintro ⟨i,hi⟩
    have bound (t : ℕ) : candidate e t ≤ i := by
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        rw [step]
        split
        · rename_i v
          obtain ⟨y,u⟩ := (halted_iff _ _ _).mp v
          exact Nat.succ_le_of_lt (lt_of_le_of_ne ih fun eq =>
            hi (Part.dom_iff_mem.mpr ⟨y,eq ▸ evaln_sound u⟩))
        · exact ih
    have mono : Monotone (candidate e) := by
      apply monotone_nat_of_le_succ
      intro t
      rw [step]; split <;> omega
    by_contra h
    have growth (k : ℕ) : ∃ t, k ≤ candidate e t := by
      induction k with
      | zero => exact ⟨0,Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨t,u⟩ := ih
        have z : ∃ j ≥ t, changes e j = true := by
          by_contra! bad
          exact h ⟨t,fun j l r => (bad j l r).elim⟩
        obtain ⟨j,l,r⟩ := z
        exact ⟨j+1,by rw [step,ite_eq_left r]; exact Nat.succ_le_succ (u.trans (mono l))⟩
    obtain ⟨t,w⟩ := growth (i+1)
    exact Nat.not_succ_le_self _ (w.trans (bound t))

noncomputable def family (s : Format) (e : Machine) := Smoothing.rounded s (changes e)

theorem fixed_target (s : Format) :
    Complete (fun e => Compare (family s e) (Smoothing.rounded s emptyBits)) := by
  have c : Computable₂ (fun _ : Machine => Smoothing.cap emptyBits) :=
    cap_comp (a := fun _ => emptyBits) (Computable.const false)
  refine ⟨comparison_sigma s s family_comp c (fun e => (Smoothing.cap_rule (changes e)).1)
    (fun _ => (Smoothing.cap_rule emptyBits).1),fun P h => ?_⟩
  obtain ⟨f,hf,v⟩ := reduce_missing P h
  refine ⟨f,hf,fun x => ?_⟩
  simp only [family,Smoothing.comparison,and_iff_left le_rfl,finite_changes,v]

theorem empty_machine : ∃ z : Machine, changes z = emptyBits := by
  obtain ⟨z,hz⟩ := Nat.Partrec.Code.exists_code.mp Nat.Partrec.none
  have empty : changes z = emptyBits := by
    funext t
    apply Bool.eq_false_iff.mpr
    intro v
    obtain ⟨y,u⟩ := (halted_iff _ _ _).mp v
    have a := evaln_sound u
    rw [hz] at a
    exact Part.notMem_none _ a
  exact ⟨z,empty⟩

/-- Ordinary binary comparison, on pairs of indices from the same family. -/
theorem comparison_complete (s : Format) :
    Complete (fun p : Machine × Machine => Compare (family s p.1) (family s p.2)) := by
  have cl : Computable₂ (fun p : Machine × Machine => Smoothing.cap (changes p.1)) :=
    Computable₂.mk (family_comp.comp (fst.comp fst) snd)
  have cr : Computable₂ (fun p : Machine × Machine => Smoothing.cap (changes p.2)) :=
    Computable₂.mk (family_comp.comp (snd.comp fst) snd)
  refine ⟨comparison_sigma s s cl cr (fun p => (Smoothing.cap_rule (changes p.1)).1)
    (fun p => (Smoothing.cap_rule (changes p.2)).1),fun P h => ?_⟩
  obtain ⟨z,empty⟩ := empty_machine
  obtain ⟨f,hf,v⟩ := (fixed_target s).2 P h
  exact ⟨_,hf.pair (Computable.const z),fun x => by simpa only [family,empty] using v x⟩

end MetaGrowth.Hardy.PA.Dag.Effective
