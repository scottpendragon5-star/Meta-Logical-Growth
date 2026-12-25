import MetaGrowth.UpperReduction

/-!
# Induction along a finite chain of initial segments

The arithmetic input uses an auxiliary arithmetic formula C(z,i,s).
The code s supplies a family of sets indexed by natural numbers i.
A member at stage i+1 either belonged to stage i or lies in the range
of a smaller jump whose premise holds on a subset of stage i.
This module carries out the induction in PA, with a formula containing
the arbitrary previous predicate.
-/
namespace MetaGrowth.Hardy.PA.Upper.Segments
open Build Fm Compact Peak
abbrev F := Form price
abbrev Ctx := Pred2 → Fm → Prop
variable {Γ : Ctx} {Δ : List F}

def v := Tm.var
def D (l : Language) (a : ℕ) := fixed (plug l.domain (v a) .zero .zero)
def L (l : Language) (z b : ℕ) := fixed (plug l.left (v z) (v b) .zero)
def R (l : Language) (y b a : ℕ) := fixed (plug l.right (v y) (v b) (v a))
def C (w : Fm) (z : ℕ) (i : Tm) (s : ℕ) := fixed (plug w (v z) i (v s))
def Q (z : ℕ) : F := ⟨fun p => posAt p (v z),Schematic.Formula.atom_linear _⟩

def seg (l : Language) (b : ℕ) := ((L l 0 (b+1)).arr V).univ
def jump (l : Language) (a : ℕ) :=
  ((R l 0 1 (a+2)).arr ((seg l 1).arr V)).univ.univ
def smaller (l : Language) (a : ℕ) := ((L l 0 (a+1)).arr (jump l 0)).univ
def holds (w : Fm) (i : Tm) (s : ℕ) :=
  ((C w 0 i.shift (s+1)).arr V).univ
def start (l : Language) (w : Fm) (s b : ℕ) :=
  ((C w 0 .zero (s+1)).arr (L l 0 (b+1))).univ
def included (l : Language) (w : Fm) (c i s : ℕ) :=
  ((L l 0 (c+1)).arr (C w 0 (v (i+1)) (s+1))).univ
def uncovered (l : Language) (w : Fm) (s i z a : ℕ) :=
  ((L l 1 (a+2)).arr ((included l w 0 (i+2) (s+2)).arr
    (R l (z+2) 0 1).not)).univ.univ
def advance (l : Language) (w : Fm) (s a : ℕ) :=
  ((C w 0 (.add (v 1) .one) (s+2)).arr
    ((uncovered l w (s+2) 1 0 (a+2)).arr (C w 0 (v 1) (s+2)))).univ.univ

/-- Use assumption number n, with the innermost assumption numbered 0. -/
theorem localAt {a : F} (n : ℕ) (hn : n < Δ.length) (e : Δ[n] = a) : ND Γ Δ a :=
  e ▸ ND.localH (List.getElem_mem hn)

scoped macro "segment_simp" : tactic => `(tactic|
  (simp [Form.up,Form.univ,Form.arr,Form.not,Form.both,Form.either,advance,uncovered,
    included,start,holds,smaller,jump,seg,D,L,R,C,Q,V,pos,posAt,fixed,v,inst,shift,
    subst,plug_sub,Tm.subst,lift,tcons,Tm.shift,sigS] <;> try rfl))

scoped macro "local_at " n:num : tactic => `(tactic|
  (apply localAt $n (by simp)
   apply Form.ext
   intro x
   segment_simp))

theorem seg_at (l : Language) (b z : ℕ) (h : ND Γ Δ (seg l b)) :
    ND Γ Δ ((L l z b).arr (Q z)) := by
  apply h.spec (fun _ => v z)
  intro x; segment_simp

theorem holds_at (w : Fm) (z i s : ℕ) (h : ND Γ Δ (holds w (v i) s)) :
    ND Γ Δ ((C w z (v i) s).arr (Q z)) := by
  apply h.spec (fun _ => v z)
  intro x; segment_simp

theorem smaller_at (l : Language) (a j : ℕ) (h : ND Γ Δ (smaller l a)) :
    ND Γ Δ ((L l j a).arr (jump l j)) := by
  apply h.spec (fun _ => v j)
  intro x; segment_simp

theorem jump_at (l : Language) (a b z : ℕ) (h : ND Γ Δ (jump l a)) :
    ND Γ Δ ((R l z b a).arr ((seg l b).arr (Q z))) := by
  have u : ND Γ Δ ((R l 0 (b+1) (a+1)).arr ((seg l (b+1)).arr V)).univ := by
    apply h.spec (fun _ => v b)
    intro x; segment_simp
  apply u.spec (fun _ => v z)
  intro x; segment_simp

theorem stage_zero (l : Language) (w : Fm) (s b : ℕ) :
    ND Γ [] ((start l w s b).arr ((seg l b).arr (holds w .zero s))) := by
  apply ND.introH
  apply ND.introH
  apply ND.gen
  apply ND.introH
  have hs : ND Γ [C w 0 .zero (s+1),(seg l b).up,(start l w s b).up]
      (start l w s b).up := ND.here.more.more
  have f : ND Γ [C w 0 .zero (s+1),(seg l b).up,(start l w s b).up]
      ((C w 0 .zero (s+1)).arr (L l 0 (b+1))) := ND.reopen hs
  exact (ND.reopen ND.here.more).mp (f.mp .here)

theorem smaller_covers (l : Language) (w : Fm) (s i z a : ℕ) :
    ND Γ [] ((smaller l a).arr ((holds w (v i) s).arr
      ((Q z).not.arr (uncovered l w s i z a)))) := by
  apply ND.introH
  apply ND.introH
  apply ND.introH
  apply ND.gen
  apply ND.gen
  apply ND.introH
  apply ND.introH
  let B := [included l w 0 (i+2) (s+2),L l 1 (a+2),(Q z).not.up.up,
    (holds w (v i) s).up.up,(smaller l a).up.up]
  have sm : ND Γ B (smaller l (a+2)) := by unfold B; local_at 4
  have neg : ND Γ B (Q (z+2)).not := by unfold B; local_at 2
  have smj := (smaller_at l (a+2) 1 sm).mp ND.here.more
  have low : ND Γ B (seg l 0) := by
    apply ND.gen
    apply ND.introH
    have hs : ND Γ (L l 0 1 :: B.map Form.up) (holds w (v (i+3)) (s+3)) := by
      unfold B; local_at 4
    have use := holds_at w 0 (i+3) (s+3) hs
    have hi : ND Γ (L l 0 1 :: B.map Form.up)
        (included l w 0 (i+2) (s+2)).up := ND.here.more
    exact use.mp ((ND.reopen hi).mp ND.here)
  exact ND.notIntro (((jump_at l 1 0 (z+2) smj).more.mp .here).mp low.more) neg.more


theorem advance_at (l : Language) (w : Fm) (s a i z : ℕ) (h : ND Γ Δ (advance l w s a)) :
    ND Γ Δ ((C w z (.add (v i) .one) s).arr
      ((uncovered l w s i z a).arr (C w z (v i) s))) := by
  have f : ND Γ Δ ((C w 0 (.add (v (i+1)) .one) (s+1)).arr
      ((uncovered l w (s+1) (i+1) 0 (a+1)).arr (C w 0 (v (i+1)) (s+1)))).univ := by
    apply h.spec (fun _ => v i)
    intro x; segment_simp
  apply f.spec (fun _ => v z)
  intro x; segment_simp

def step (w : Fm) (s : ℕ) :=
  ((holds w (v 0) (s+1)).arr (holds w (.add (v 0) .one) (s+1))).univ

theorem stage_step (l : Language) (w : Fm) (s a : ℕ) :
    ND Γ [] ((smaller l a).arr ((advance l w s a).arr (step w s))) := by
  apply ND.introH
  apply ND.introH
  apply ND.gen
  apply ND.introH
  apply ND.gen
  apply ND.introH
  let B := [C w 0 (.add (v 1) .one) (s+2),(holds w (v 0) (s+1)).up,
    (advance l w s a).up.up,(smaller l a).up.up]
  have sm : ND Γ B (smaller l (a+2)) := by unfold B; local_at 3
  have ad : ND Γ B (advance l w (s+2) (a+2)) := by unfold B; local_at 2
  have ih : ND Γ B (holds w (v 1) (s+2)) := by unfold B; local_at 1
  have f := (advance_at l w (s+2) (a+2) 1 0 ad).mp ND.here
  have u := ((smaller_covers l w (s+2) 1 0 (a+2)).closed.mp sm).mp ih
  have z := holds_at w 0 1 (s+2) ih
  have hf : ND Γ B V := ND.byContra
    (z.more.mp (f.more.mp (u.more.mp ND.here))) ND.here
  exact hf

def allStages (w : Fm) (s : ℕ) := (holds w (v 0) (s+1)).univ

/-- This is a single PA induction axiom with a free sequence parameter.
The inserted predicate can be an arbitrarily large two-slot iterate. -/
theorem induction_line (w : Fm) (s : ℕ) :
    ND Γ [] ((holds w .zero s).arr ((step w s).arr (allStages w s))) := by
  apply ND.prior
  apply Script.pa (Form.cost _)
  intro x
  refine Or.inr ⟨(holds w (v 0) (s+1)).val x,?_⟩
  unfold step allStages ind
  segment_simp

theorem every_stage (l : Language) (w : Fm) (s b a : ℕ)
    (sm : ND Γ Δ (smaller l a)) (old : ND Γ Δ (seg l b))
    (init : ND Γ Δ (start l w s b)) (ad : ND Γ Δ (advance l w s a)) :
    ND Γ Δ (allStages w s) := by
  have h0 := ((stage_zero l w s b).closed.mp init).mp old
  have h1 := ((stage_step l w s a).closed.mp sm).mp ad
  exact ((induction_line w s).closed.mp h0).mp h1

def reject (l : Language) (w : Fm) (y b a : ℕ) :=
  ((start l w 0 (b+1)).arr ((advance l w 0 (a+1)).arr
    (C w (y+2) (v 0) 1).not.univ)).univ

theorem reject_of_failure (l : Language) (w : Fm) (y b a : ℕ) :
    ND Γ [] ((smaller l a).arr ((seg l b).arr ((Q y).not.arr (reject l w y b a)))) := by
  apply ND.introH
  apply ND.introH
  apply ND.introH
  apply ND.gen
  apply ND.introH
  apply ND.introH
  let B := [advance l w 0 (a+1),start l w 0 (b+1),(Q y).not.up,
    (seg l b).up,(smaller l a).up]
  have sm : ND Γ B (smaller l (a+1)) := by unfold B; local_at 4
  have old : ND Γ B (seg l (b+1)) := by unfold B; local_at 3
  have hs := every_stage l w 0 (b+1) (a+1) sm old ND.here.more ND.here
  -- Derive the universal implication before introducing its bound variable.
  have aux : ND Γ [] ((allStages w 0).arr
      ((Q (y+1)).not.arr (C w (y+2) (v 0) 1).not.univ)) := by
    apply ND.introH
    apply ND.introH
    apply ND.gen
    have n : ND Γ [(Q (y+1)).not.up,(allStages w 0).up] (Q (y+2)).not := by local_at 0
    have t : ND Γ [(Q (y+1)).not.up,(allStages w 0).up] (holds w (v 0) 1) :=
      ND.reopen ND.here.more
    exact ND.notIntro ((holds_at w (y+2) 0 1 t).more.mp ND.here) n.more
  have n : ND Γ B (Q (y+1)).not := by unfold B; local_at 2
  exact (aux.closed.mp hs).mp n

end MetaGrowth.Hardy.PA.Upper.Segments
