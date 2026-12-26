import MetaGrowth.UpperRecords

/-!
# Local arithmetic obligations for base progressiveness

The three cases correspond to the empty notation, a head exponent
equal to zero, and a nonzero head exponent. In the successor case we
iterate the run at the tail by an actual PA induction instance.
-/
namespace MetaGrowth.Hardy.PA.Upper.Routes.Base
open Build Fm Compact Peak Segments History Quadratic
abbrev G : Ctx := fun _ _ => False
variable {Δ : List Segments.F}

def request (l : Language) := exs (matrix l (v 3) (v 4))
def runAt (l : Language) (a x : Tm) := fixed (plug (request l) a x .zero)
def total (l : Language) (a : ℕ) := (runAt l (v (a+1)) (v 0)).univ
def prior (l : Language) (a : ℕ) := ((L l 0 (a+1)).arr (total l 0)).univ

theorem total_eq (l : Language) (p : Pred2) :
    (total l 0).val p = unpolarized l := by
  simp only [total,runAt,fixed,Form.univ,request,unpolarized,syntaxData,matrix,
    below,traceAt,plug,exs,subst,fc,Tm.subst,lift]
  congr 11
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

/-- One common box contains all operands of the recorded rows.
The step and evaluation tables have the same local checks as checkFm. -/
def box (b d w : Tm) := conj (copiesFm b d w) (conj (stepsFm b d w) (runsFm b d w))
def inside (xs : List Tm) (b : Tm) (f : Fm) := xs.foldr (fun x p => conj (lt x b) p) f

/-- Parameters t,x,i. The table witnesses H at i copies of ω^t.
The five bound variables, from index zero, are y,c,w,d,b. -/
def copiesRun :=
  exs (exs (exs (exs (exs (inside [v 5,v 6,v 7,v 0,v 1,.one] (v 4)
    (conj (rowFm (v 3) (v 2) (.add .one .one) (v 5) (v 7) .one (v 1))
      (conj (rowFm (v 3) (v 2) .zero (v 1) (v 6) (v 0) .zero)
        (box (v 4) (v 3) (v 2)))))))))

/-- Parameters a,x,c. A non-successor cell has a certified step to c.
The five bound variables, from index zero, are tail,head,w,d,b. -/
def limitStep :=
  exs (exs (exs (exs (exs (inside [v 5,v 6,v 7,v 0,v 1] (v 4)
    (conj (nodeFm (v 5) (v 1) (v 0)) (conj (neg (eq (v 1) .one))
      (conj (rowFm (v 3) (v 2) .one (v 5) (v 6) (v 7) .zero)
        (box (v 4) (v 3) (v 2))))))))))

def rep (t x : ℕ) (i : Tm) :=
  (E i .zero).either (fixed (plug copiesRun (v t) (v x) i))
def stepAt (a x c : ℕ) := fixed (plug limitStep (v a) (v x) (v c))
def succAt (a t : ℕ) := fixed (plug records.node (v a) .one (v t))

def iterStep (t x : ℕ) :=
  ((rep (t+1) (x+1) (v 0)).arr (rep (t+1) (x+1) (.add (v 0) .one))).univ
def iterAll (t x : ℕ) := (rep (t+1) (x+1) (v 0)).univ

scoped macro "base_simp" : tactic => `(tactic|
  (simp only [total,runAt,prior,rep,stepAt,succAt,iterStep,iterAll] <;> route_simp))

theorem iter_induction (t x : ℕ) :
    ND G [] ((iterStep t x).arr (iterAll t x)) := by
  have h : ND G [] ((rep t x .zero).arr ((iterStep t x).arr (iterAll t x))) := by
    apply ND.prior
    apply Script.pa (Form.cost _)
    intro p
    refine Or.inr ⟨(rep (t+1) (x+1) (v 0)).val p,?_⟩
    unfold ind
    simp only [sigS]
    base_simp
  have e : ND G [] (E .zero .zero) := .logic (fun _ => .e1 _)
  exact h.mp e.inl

def arithmetic (a : Segments.F) := PAProves (a.val p₀)

theorem line {a : Segments.F} (h : arithmetic a) (e : ∀ p, a.val p = a.val p₀) :
    ND G Δ a := by
  apply ND.prior
  rw [show a.val = fun _ => a.val p₀ from funext e]
  exact fixed_script Rise.hw h

def addCopy (l : Language) :=
  (total l 2).arr ((rep 2 1 (v 0)).arr (rep 2 1 (.add (v 0) .one)))

theorem iterate (l : Language) (h : arithmetic (addCopy l)) :
    ND G [] ((total l 1).arr (rep 1 0 (.add (v 0) .one))) := by
  apply ND.introH
  have f : ND G [total l 1] (iterStep 1 0) := by
    apply ND.gen
    have t : ND G [(total l 1).up] (total l 2) := by
      have he : (total l 1).up = total l 2 := by
        apply Form.ext; intro p; base_simp
      rw [he]; exact ND.here
    exact (line h (fun _ => rfl)).mp t
  apply ((iter_induction 1 0).closed.mp f).spec (fun _ => .add (v 0) .one)
  intro p; base_simp

def successor (l : Language) := ((succAt 1 0).both (L l 0 1)).someF
def limit (l : Language) := ((L l 0 2).both (stepAt 2 1 0)).someF.univ
def splitCases (l : Language) :=
  (D l 0).arr ((E (v 0) .one).either ((successor l).either (limit l)))
def leafRun (l : Language) := (runAt l .one (v 0)).univ
def finishCopies (l : Language) :=
  (succAt 2 1).arr ((rep 1 0 (.add (v 0) .one)).arr (runAt l (v 2) (v 0)))
def liftStep (l : Language) :=
  (stepAt 2 1 0).arr ((runAt l (v 0) (v 1)).arr (runAt l (v 2) (v 1)))

/-- These are five fixed arithmetic PA derivations, not semantic premises. -/
structure Closure (l : Language) : Prop where
  classify : arithmetic (splitCases l)
  zero : arithmetic (leafRun l)
  extendRun : arithmetic (addCopy l)
  successorRun : arithmetic (finishCopies l)
  limitRun : arithmetic (liftStep l)

theorem prior_at (l : Language) (a z : ℕ) (h : ND G Δ (prior l a))
    (lo : ND G Δ (L l z a)) : ND G Δ (total l z) := by
  apply ND.mp _ lo
  apply h.spec (fun _ => v z)
  intro p; base_simp

theorem empty_case (l : Language) (h : arithmetic (leafRun l)) :
    ND G [] ((E (v 0) .one).arr (total l 0)) := by
  apply ND.introH
  have r : ND G [E (v 0) .one] (E (v 0) (v 0)) := .logic (fun _ => .e1 _)
  have rev : ND G [E (v 0) .one] (E .one (v 0)) := by
    apply r.substitute ND.here (fun _ => eq (v 0) (v 1))
      (fun _ => v 0) (fun _ => .one) (fun _ => rfl) <;> intro p <;> rfl
  apply (line h (fun _ => rfl)).substitute rev (fun _ => (total l 0).val p₀)
    (fun _ => .one) (fun _ => v 0) (fun _ => rfl) <;> intro p <;> (try unfold leafRun) <;> base_simp

theorem succ_case (l : Language) (h : Closure l) :
    ND G [] ((prior l 0).arr ((successor l).arr (total l 0))) := by
  apply ND.introH
  apply ND.introH
  apply ND.unpack ND.here
  let A := (succAt 1 0).both (L l 0 1)
  let B := A :: [(total l 0).not,successor l,prior l 0].map Form.up
  have a : ND G B A := ND.here
  have k : ND G B (prior l 1) := by
    have e : (prior l 0).up = prior l 1 := by apply Form.ext; intro p; base_simp
    rw [← e]; exact ND.here.more.more.more
  have prev := prior_at l 1 0 k a.right
  have use : ND G [] ((succAt 1 0).arr ((total l 0).arr (total l 1))) := by
    apply ND.introH
    apply ND.introH
    apply ND.gen
    have e : (total l 0).up = total l 1 := by apply Form.ext; intro p; base_simp
    have f : (succAt 1 0).up = succAt 2 1 := by apply Form.ext; intro p; base_simp
    change ND G [(total l 0).up,(succAt 1 0).up] _
    rw [e,f]
    exact ((line h.successorRun (fun _ => rfl)).mp ND.here.more).mp
      ((iterate l h.extendRun).closed.mp ND.here)
  have e : (total l 0).up = total l 1 := by apply Form.ext; intro p; base_simp
  rw [e]
  exact (use.closed.mp a.left).mp prev

theorem limit_case (l : Language) (h : arithmetic (liftStep l)) :
    ND G [] ((prior l 0).arr ((limit l).arr (total l 0))) := by
  apply ND.introH
  apply ND.introH
  apply ND.gen
  let A := (L l 0 2).both (stepAt 2 1 0)
  let B := [(limit l).up,(prior l 0).up]
  have g : ND G B A.someF := ND.reopen ND.here
  apply g.unpack
  let J := A :: ((runAt l (v 1) (v 0)).not :: B).map Form.up
  have a : ND G J A := ND.here
  have k : ND G J (prior l 2) := by
    have e : (prior l 0).up.up = prior l 2 := by apply Form.ext; intro p; base_simp
    rw [← e]; exact ND.here.more.more.more
  have prev := prior_at l 2 0 k a.left
  have f : ND G J (runAt l (v 0) (v 1)) := by
    apply prev.spec (fun _ => v 1)
    intro p; base_simp
  have e : (runAt l (v 1) (v 0)).up = runAt l (v 2) (v 1) := by
    apply Form.ext; intro p; base_simp
  rw [e]
  exact ((line h (fun _ => rfl)).mp a.right).mp f

theorem progress_nd (l : Language) (h : Closure l) :
    ND G [] ((D l 0).arr ((prior l 0).arr (total l 0))).univ := by
  apply ND.gen
  apply ND.introH
  apply ND.introH
  have f : ND G [prior l 0,D l 0] (splitCases l) := line h.classify (fun _ => rfl)
  unfold splitCases at f
  apply (f.mp ND.here.more).switch
  · exact (empty_case l h.zero).closed.mp ND.here
  · have k : ND G [(successor l).either (limit l),prior l 0,D l 0]
        ((successor l).either (limit l)) := ND.here
    apply k.switch
    · exact ((succ_case l h).closed.mp ND.here.more.more).mp ND.here
    · exact ((limit_case l h.limitRun).closed.mp ND.here.more.more).mp ND.here

theorem progress_pa (l : Language) (h : Closure l) : PAProves (baseProgress l) := by
  have k := export_pa p₀ (progress_nd l h)
  simp only [Form.univ,Form.arr,prior,total_eq] at k
  exact k

theorem minimum (h : Closure (lang records)) :
    ∃ A : ℕ, ∀ n : ℕ, 32 ≤ n → ∃ k, IsLeast (costs n) k ∧
      n*n < 128*k ∧ k ≤ A*n*n :=
  minimum_of_base records (progress_pa _ h)

theorem upper (h : Closure (lang records)) : UpperBound :=
  upper_of_base records (progress_pa _ h)

end MetaGrowth.Hardy.PA.Upper.Routes.Base
