import Std

/- Independent check of the grounded semantics. No use of Extensions.lean. -/
namespace XiAudit

inductive T where
  | I | K | S | O
  | app (f a : T)
  deriving DecidableEq
open T
infixl:75 " ⬝ " => T.app

inductive View where
  | done
  | move (s : T)
  | ask (q y n : T)
  deriving DecidableEq

def head : T → T → Option View
  | I, x => some (.move x)
  | K ⬝ x, _ => some (.move x)
  | S ⬝ f ⬝ g, x => some (.move (f ⬝ x ⬝ (g ⬝ x)))
  | O ⬝ q ⬝ y, n => some (.ask q y n)
  | _, _ => none

-- The context is never part of the separate query computation.
def liftView (C : T → T) : View → View
  | .done => .done
  | .move s => .move (C s)
  | .ask q y n => .ask q (C y) (C n)

def inspect : T → View
  | f ⬝ a =>
    match head f a with
    | some v => v
    | none =>
      match inspect f with
      | .done => liftView (f ⬝ ·) (inspect a)
      | v => liftView (· ⬝ a) v
  | _ => .done

abbrev Outcome := Option T
abbrev Rel := T → Outcome → Prop
def Sub (A B : Rel) := ∀ t a, A t a → B t a
def Agree (A B : Rel) := ∀ t a b, A t a → B t b → a = b
def Step (A : Rel) (t s : T) : Prop :=
  match inspect t with
  | .done => False
  | .move u => u = s
  | .ask q y n => ∃ a, A q a ∧ (if a = some I then y else n) = s

def Run (A : Rel) : Nat → T → T → Prop
  | 0, t, s => t = s
  | m+1, t, s => ∃ u, Step A t u ∧ Run A m u s

def Phi (A : Rel) : Rel := fun t a =>
  match a with
  | some s => inspect s = .done ∧ ∃ m, Run A m t s
  | none => ∀ m, ∃ s, Run A m t s

variable {A B : Rel} {s t u v : T} {m n : Nat}

theorem stepMono (h : Sub A B) (p : Step A t u) : Step B t u := by
  unfold Step at *
  revert p
  cases inspect t <;> intro p
  case ask q y z =>
    obtain ⟨a, ha, e⟩ := p
    exact ⟨a, h _ _ ha, e⟩
  all_goals exact p

theorem runMono (h : Sub A B) (p : Run A m t u) : Run B m t u := by
  induction m generalizing t with
  | zero => exact p
  | succ m ih =>
    obtain ⟨w, hw, r⟩ := p
    exact ⟨w, stepMono h hw, ih r⟩

theorem mono (h : Sub A B) : Sub (Phi A) (Phi B) := by
  intro t a p
  cases a with
  | some s =>
    obtain ⟨e, m, r⟩ := p
    exact ⟨e, m, runMono h r⟩
  | none =>
    intro m
    obtain ⟨s, r⟩ := p m
    exact ⟨s, runMono h r⟩

theorem stepAgree (h : Agree A B) (p : Step A t u) (r : Step B t v) : u = v := by
  unfold Step at p r
  revert p r
  cases inspect t <;> intro p r
  case done => exact False.elim p
  case move w => exact Eq.trans (Eq.symm p) r
  case ask q y z =>
    obtain ⟨a, ha, e⟩ := p
    obtain ⟨b, hb, g⟩ := r
    cases h _ _ _ ha hb
    exact e.symm.trans g

theorem compareRuns (h : Agree A B) (p : Run A m t u) (e : inspect u = .done)
    (r : Run B n t v) : n ≤ m ∧ (n = m → u = v) := by
  induction m generalizing n t with
  | zero =>
    change t = u at p
    subst t
    cases n with
    | zero => exact ⟨Nat.le_refl _, fun _ => r⟩
    | succ n =>
      obtain ⟨w, hw, _⟩ := r
      simp [Step, e] at hw
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨w, hw, p'⟩ := p
      obtain ⟨z, hz, r'⟩ := r
      cases stepAgree h hw hz
      obtain ⟨le, eq⟩ := ih p' r'
      exact ⟨Nat.succ_le_succ le, fun E => eq (Nat.succ.inj E)⟩

theorem incompatible (h : Agree A B) (p : Phi A t (some u)) (r : Phi B t none) :
    False := by
  obtain ⟨e, m, run⟩ := p
  obtain ⟨v, rv⟩ := r (m+1)
  exact Nat.not_succ_le_self m (compareRuns h run e rv).1

theorem preserve (h : Agree A B) : Agree (Phi A) (Phi B) := by
  have rev : Agree B A := fun t a b x y => (h t b a y x).symm
  intro t a b p r
  cases a <;> cases b
  · rfl
  · exact (incompatible rev r p).elim
  · exact (incompatible h p r).elim
  · obtain ⟨e, m, rm⟩ := p
    obtain ⟨f, n, rn⟩ := r
    obtain ⟨le, eq⟩ := compareRuns h rm e rn
    exact congrArg some (eq (Nat.le_antisymm le (compareRuns rev rn f rm).1))

def G : Rel := fun t a => ∀ A, Sub (Phi A) A → A t a

theorem closedG : Sub (Phi G) G :=
  fun t a p A h => h t a (mono (A := G) (fun _ _ g => g A h) t a p)

theorem unfoldG : Sub G (Phi G) := fun _ _ p => p _ (mono closedG)

-- A relation of answers compatible with G is itself pre-fixed.
-- This proves uniqueness without assuming rank assignments or uniqueness of G.
theorem unique : Agree G G := by
  let P : Rel := fun t a => ∀ b, G t b → a = b
  have h : Agree P G := fun _ _ b p g => p b g
  have hp : Sub (Phi P) P := fun t a p b g =>
    preserve h t a b p (unfoldG t b g)
  exact fun _ _ b p g => p P hp b g

theorem strict {q y z : T} {a : Outcome} (p : G (O ⬝ q ⬝ y ⬝ z) a) :
    ∃ b, G q b := by
  have aux : ∀ m u, Run G (m+1) (O ⬝ q ⬝ y ⬝ z) u → ∃ b, G q b := by
    rintro m u ⟨v, ⟨b, hb, _⟩, _⟩
    exact ⟨b, hb⟩
  have r := unfoldG _ _ p
  cases a with
  | none =>
    obtain ⟨u, hu⟩ := r 1
    exact aux 0 u hu
  | some u =>
    obtain ⟨e, m, run⟩ := r
    cases m with
    | zero =>
      change O ⬝ q ⬝ y ⬝ z = u at run
      subst u
      contradiction
    | succ m => exact aux m u run

example : inspect (K ⬝ I ⬝ (O ⬝ S ⬝ I ⬝ I)) = .move I := by decide
example : inspect (K ⬝ (O ⬝ S ⬝ I ⬝ I)) = .ask S (K ⬝ I) (K ⬝ I) := by decide
example : inspect (O ⬝ (I ⬝ K) ⬝ I ⬝ S ⬝ K) =
    .ask (I ⬝ K) (I ⬝ K) (S ⬝ K) := by decide

-- The outer wrapper in the well-founded-tree reduction.
theorem finiteTest (q : T) :
    (∃ u, G (O ⬝ q ⬝ I ⬝ I) (some u)) ↔ ∃ a, G q a := by
  constructor
  · rintro ⟨_, p⟩
    exact strict p
  · rintro ⟨a, p⟩
    refine ⟨I, closedG _ _ ⟨rfl, 1, I, ⟨a, p, ?_⟩, rfl⟩⟩
    simp

-- A direct dependency includes even the first unsupported query, if reached.
def Calls (q t : T) : Prop :=
  ∃ m u y z, Run G m t u ∧ inspect u = .ask q y z

theorem progress {a : Outcome} (p : Phi A t a) (ne : inspect t ≠ .done) :
    ∃ w, Step A t w := by
  cases a with
  | none =>
    obtain ⟨_, w, h, _⟩ := p 1
    exact ⟨w, h⟩
  | some u =>
    obtain ⟨e, m, r⟩ := p
    cases m with
    | zero =>
      change t = u at r
      exact (ne (r.symm ▸ e)).elim
    | succ m =>
      obtain ⟨w, h, _⟩ := r
      exact ⟨w, h⟩

theorem reachable {a : Outcome} (inc : Sub A G) (p : Phi A t a)
    (r : Run G m t u) : Phi A u a := by
  have h : Agree A G := fun t a b x y => unique t a b (inc _ _ x) y
  induction m generalizing t with
  | zero =>
    change t = u at r
    exact r ▸ p
  | succ m ih =>
    obtain ⟨w, hw, rw'⟩ := r
    apply ih _ rw'
    cases a with
    | none =>
      intro n
      obtain ⟨v, z, hz, rest⟩ := p (n+1)
      cases stepAgree h hz hw
      exact ⟨v, rest⟩
    | some v =>
      obtain ⟨e, n, rn⟩ := p
      cases n with
      | zero =>
        change t = v at rn
        subst v
        simp [Step, e] at hw
      | succ n =>
        obtain ⟨z, hz, rest⟩ := rn
        cases stepAgree h hz hw
        exact ⟨e, n, rest⟩

theorem accessible {a : Outcome} (g : G t a) : Acc Calls t := by
  let P : Rel := fun t a => G t a ∧ Acc Calls t
  have inc : Sub P G := fun _ _ p => p.1
  have pf : Sub (Phi P) P := by
    intro v b p
    refine ⟨closedG v b (mono inc v b p), Acc.intro v ?_⟩
    rintro q ⟨m, w, y, z, r, e⟩
    obtain ⟨s, hs⟩ := progress (reachable inc p r) (by simp [e])
    unfold Step at hs
    rw [e] at hs
    obtain ⟨_, hq, _⟩ := hs
    exact hq.2
  exact (g P pf).2

theorem grounded_iff : (∃ a, G t a) ↔ Acc Calls t := by
  classical
  constructor
  · rintro ⟨_, g⟩
    exact accessible g
  · intro ac
    induction ac with
    | intro v _ ih =>
      by_cases inf : ∀ m, ∃ u, Run G m v u
      · exact ⟨none, closedG _ _ inf⟩
      · have h : ∀ m, (∃ u, Run G m v u) ∨ (∃ a, G v a) := by
          intro m
          induction m with
          | zero => exact .inl ⟨_, rfl⟩
          | succ m prev =>
            rcases prev with ⟨u, r⟩ | ok
            · by_cases e : inspect u = .done
              · exact .inr ⟨some u, closedG _ _ ⟨e, m, r⟩⟩
              have nxt : ∃ w, Step G u w := by
                unfold Step
                cases f : inspect u with
                | done => contradiction
                | move w => exact ⟨w, rfl⟩
                | ask q y z =>
                  obtain ⟨b, g⟩ := ih q ⟨m, u, y, z, r, f⟩
                  exact ⟨_, b, g, rfl⟩
              obtain ⟨w, hw⟩ := nxt
              left
              refine ⟨w, ?_⟩
              suffices ext : ∀ k s, Run G k s u → Run G (k+1) s w from ext m v r
              intro k
              induction k with
              | zero =>
                intro s eq
                change s = u at eq
                subst s
                exact ⟨w, hw, rfl⟩
              | succ k hyp =>
                rintro s ⟨x, hx, tail⟩
                exact ⟨x, hx, hyp _ tail⟩
            · exact .inr ok
        exact Classical.byContradiction fun no => inf fun m => (h m).resolve_right no

/- Concrete boundary cases. D x reduces to x (I x). -/
def D := S ⬝ I ⬝ I
def wrap (x : T) : Nat → T
  | 0 => x
  | n+1 => I ⬝ wrap x n

def Q := S ⬝ (S ⬝ (S ⬝ (K ⬝ O) ⬝ D) ⬝ (K ⬝ I)) ⬝ (K ⬝ I)

def Blocked (A : Rel) (t : T) := ∀ a, ¬ Phi A t a

theorem back {w : T} (e : inspect t = .move w) (h : Blocked A w) : Blocked A t := by
  intro a p
  have aux : ∀ m u, Run A (m+1) t u → Run A m w u := by
    rintro m u ⟨v, hv, r⟩
    simp [Step, e] at hv
    exact hv.symm ▸ r
  apply h a
  cases a with
  | none =>
    intro m
    obtain ⟨u, r⟩ := p (m+1)
    exact ⟨u, aux m u r⟩
  | some u =>
    obtain ⟨f, m, r⟩ := p
    cases m with
    | zero =>
      change t = u at r
      subst u
      simp [e] at f
    | succ m => exact ⟨f, m, aux m u r⟩

def avoid : Rel := fun t _ => ∀ n, t ≠ D ⬝ wrap Q n

theorem queryBlock (n : Nat) :
    Blocked avoid (O ⬝ (D ⬝ wrap Q n) ⬝ (K ⬝ I ⬝ wrap Q n) ⬝ (K ⬝ I ⬝ wrap Q n)) := by
  let x := wrap Q n
  let t := O ⬝ (D ⬝ x) ⬝ (K ⬝ I ⬝ x) ⬝ (K ⬝ I ⬝ x)
  have aux : ∀ m u, Run avoid (m+1) t u → False := by
    rintro m u ⟨v, ⟨_, hv, _⟩, _⟩
    exact hv n rfl
  intro a p
  cases a with
  | none =>
    obtain ⟨u, r⟩ := p 1
    exact aux 0 u r
  | some u =>
    obtain ⟨f, m, r⟩ := p
    cases m with
    | zero =>
      change t = u at r
      subst u
      contradiction
    | succ m => exact aux m u r

theorem wrappedBlock (m n : Nat) : Blocked avoid (wrap Q m ⬝ wrap Q n) := by
  induction m with
  | zero =>
    let x := wrap Q n
    let k := K ⬝ I
    let g := S ⬝ (K ⬝ O) ⬝ D
    apply back (w := S ⬝ g ⬝ k ⬝ x ⬝ (k ⬝ x)) rfl
    apply back (w := g ⬝ x ⬝ (k ⬝ x) ⬝ (k ⬝ x)) rfl
    apply back (w := K ⬝ O ⬝ x ⬝ (D ⬝ x) ⬝ (k ⬝ x) ⬝ (k ⬝ x)) rfl
    exact back rfl (queryBlock n)
  | succ m ih => exact back rfl ih

theorem ungrounded (n : Nat) (a : Outcome) : ¬ G (D ⬝ wrap Q n) a := by
  have pf : Sub (Phi avoid) avoid := by
    intro t b p i eq
    subst t
    have h := wrappedBlock i (i+1)
    have h' : Blocked avoid (I ⬝ wrap Q i ⬝ (I ⬝ wrap Q i)) := back rfl h
    exact (back (t := D ⬝ wrap Q i) rfl h') b p
  exact fun g => g avoid pf n rfl

theorem equalBranchesStillBlocked (a : Outcome) :
    ¬ G (O ⬝ (D ⬝ Q) ⬝ I ⬝ I) a := by
  intro g
  obtain ⟨b, hb⟩ := strict g
  exact ungrounded 0 b hb

theorem erased : G (K ⬝ I ⬝ (D ⬝ Q)) (some I) :=
  closedG _ _ ⟨rfl, 1, I, rfl, rfl⟩

theorem pureLoop : G (D ⬝ D) none := by
  have h : ∀ k i j : Nat, ∃ u, Run G k (wrap D i ⬝ wrap D j) u := by
    intro k
    induction k with
    | zero => exact fun _ _ => ⟨_, rfl⟩
    | succ k ih =>
      intro i j
      cases i with
      | zero =>
        obtain ⟨u, p⟩ := ih (j+1) (j+1)
        exact ⟨u, wrap D (j+1) ⬝ wrap D (j+1), rfl, p⟩
      | succ i =>
        obtain ⟨u, p⟩ := ih i j
        exact ⟨u, wrap D i ⬝ wrap D j, rfl, p⟩
  exact closedG _ _ (fun k => h k 0 0)

theorem negativeDivergence : G (O ⬝ (D ⬝ D) ⬝ I ⬝ K) (some K) :=
  closedG _ _ ⟨rfl, 1, K, ⟨none, pureLoop, rfl⟩, rfl⟩

theorem negativeOther : G (O ⬝ (K ⬝ I) ⬝ I ⬝ K) (some K) :=
  closedG _ _ ⟨rfl, 1, K, ⟨some (K ⬝ I), closedG _ _ ⟨rfl, 0, rfl⟩, rfl⟩, rfl⟩

theorem positive : G (O ⬝ (I ⬝ I) ⬝ I ⬝ K) (some I) :=
  closedG _ _ ⟨rfl, 1, I, ⟨some I, closedG _ _ ⟨rfl, 1, I, rfl, rfl⟩, rfl⟩, rfl⟩

end XiAudit
