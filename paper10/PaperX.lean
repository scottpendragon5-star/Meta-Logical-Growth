import Std

/- Paper X. L n v means that v can be named at cost at most n.
   No inversion or computability of the base evaluator is required. -/
namespace PaperX

abbrev Lang := Nat → Nat → Prop

structure Record (L : Lang) (m : Nat) (g : Nat → Nat) : Prop where
  mono : ∀ {n k v}, n ≤ k → L n v → L k v
  starts : ∀ {n v}, L n v → m ≤ n
  best : ∀ {n}, m ≤ n → L n (g n)
  upper : ∀ {n v}, L n v → v ≤ g n
  strict : ∀ {n k}, m ≤ n → n < k → g n < g k
  large : ∀ {n}, m ≤ n → n ≤ g n

structure Frame where
  raw : Lang
  m : Nat
  q : Nat
  base : Nat → Nat
  record : Record raw m base
  cost : Nat → Nat
  -- plug h t v means a suffix of cost at most q+t returns v at height h.
  plug : Nat → Nat → Nat → Prop
  decode : ∀ {h t v}, plug h t v → raw (cost h + t) v
  tight : ∀ {h}, m ≤ h → plug h 0 (base (cost h))
  growth : ∀ {h k}, h ≤ k → cost h + (k-h) ≤ cost k
  overhead : ∀ {h}, m ≤ h → h + q ≤ cost h

namespace Frame
variable (S : Frame)

def wrap (L : Lang) : Lang := fun n v => S.raw n v ∨
  ∃ k h t, k + S.q + t ≤ n ∧ L k h ∧ S.plug h t v

def up (g : Nat → Nat) (n : Nat) : Nat :=
  if S.m + S.q ≤ n then S.base (S.cost (g (n-S.q))) else S.base n

def level : Nat → Lang
  | 0 => S.raw
  | d+1 => S.wrap (level d)

def G : Nat → Nat → Nat
  | 0 => S.base
  | d+1 => S.up (G d)

theorem spacing {L : Lang} {m : Nat} {g : Nat → Nat} (R : Record L m g)
    {i j : Nat} (hi : m ≤ i) (le : i ≤ j) : g i + (j-i) ≤ g j := by
  induction le with
  | refl => simp
  | @step j hj ih =>
    have t := R.strict (n := j) (Nat.le_trans hi hj) (Nat.lt_succ_self j)
    omega

theorem up_at (g : Nat → Nat) {k : Nat} (hk : S.m ≤ k) :
    S.up g (k+S.q) = S.base (S.cost (g k)) := by
  simp [up, show S.m+S.q ≤ k+S.q by omega]

theorem lift_record {L : Lang} {g : Nat → Nat} (R : Record L S.m g) :
    Record (S.wrap L) S.m (S.up g) := by
  let u := fun n => if S.m+S.q ≤ n then S.cost (g (n-S.q)) else n
  have grow (n : Nat) : n ≤ u n := by
    unfold u
    split
    · have a := R.large (n := n-S.q) (by omega)
      have b := S.overhead (h := g (n-S.q)) (by omega)
      omega
    · exact Nat.le_refl _
  have eq (n : Nat) : S.up g n = S.base (u n) := by unfold u up; split <;> rfl
  constructor
  · intro n k v h p
    rcases p with p | ⟨i,y,t,b,a,c⟩
    · exact Or.inl (S.record.mono h p)
    · exact Or.inr ⟨i,y,t,by omega,a,c⟩
  · intro n v p
    rcases p with p | ⟨k,h,t,b,a,_⟩
    · exact S.record.starts p
    · have := R.starts a
      omega
  · intro n hn
    unfold up
    split
    · have a := R.large (n := n-S.q) (by omega)
      exact Or.inr ⟨n-S.q,g (n-S.q),0,by omega,R.best (by omega),S.tight (by omega)⟩
    · exact Or.inl (S.record.best hn)
  · intro n v p
    rw [eq]
    apply S.record.upper
    rcases p with p | ⟨k,h,t,b,a,c⟩
    · exact S.record.mono (grow n) p
    · have km := R.starts a
      have s := spacing R km (show k ≤ n-S.q by omega)
      have l := R.upper a
      have m := S.growth (h := h) (k := g (n-S.q)) (by omega)
      apply S.record.mono _ (S.decode c)
      unfold u
      rw [ite_eq_left (by omega)]
      omega
  · intro n k hn h
    rw [eq,eq]
    have a := grow n
    apply S.record.strict (by omega)
    by_cases b : S.m+S.q ≤ n
    · have c := R.strict (n := n-S.q) (k := k-S.q) (by omega) (by omega)
      have d := S.growth (Nat.le_of_lt c)
      unfold u
      rw [ite_eq_left b, ite_eq_left (by omega)]
      omega
    · have z := grow k
      simp only [show u n = n from ite_eq_right b]
      omega
  · intro n hn
    rw [eq]
    have := grow n
    exact Nat.le_trans this (S.record.large (by omega))

theorem records (d : Nat) : Record (S.level d) S.m (S.G d) := by
  induction d with
  | zero => exact S.record
  | succ d ih => exact S.lift_record ih

theorem recurrence (d n : Nat) (hn : S.m ≤ n) :
    S.G (d+1) (n+S.q) = S.base (S.cost (S.G d n)) :=
  S.up_at (S.G d) hn

/-- Every description up to the source budget can be translated within
    the same additive slack, and the two maxima coincide at the endpoint. -/
structure Transfer (d j n slack : Nat) : Prop where
  fits : ∀ {k v}, k ≤ n → S.level d k v → S.level j (k+slack) v
  matchTop : S.G d n = S.G j (n+slack)

theorem flatten (d n : Nat) (hn : S.m ≤ n) {slack : Nat}
    (bill : n + S.q + slack = S.cost (S.G d n)) :
    S.Transfer (d+1) 0 (n+S.q) slack := by
  constructor
  · intro k v kn p
    change S.wrap (S.level d) k v at p
    rcases p with p | ⟨i,h,t,len,a,c⟩
    · exact S.record.mono (by omega : k ≤ k+slack) p
    · have R := S.records d
      have y := R.upper a
      have z := spacing R (R.starts a) (show i ≤ n by omega)
      have w := S.growth (h := h) (k := S.G d n) (by omega)
      exact S.record.mono (by omega : S.cost h+t ≤ k+slack) (S.decode c)
  · rw [S.recurrence d n hn, bill]
    rfl

theorem keep {d j n slack : Nat} (hn : S.m ≤ n) (T : S.Transfer d j n slack) :
    S.Transfer (d+1) (j+1) (n+S.q) slack := by
  constructor
  · intro k v kn p
    change S.wrap (S.level d) k v at p
    change S.wrap (S.level j) (k+slack) v
    rcases p with p | ⟨i,h,t,len,a,c⟩
    · exact Or.inl (S.record.mono (by omega) p)
    · exact Or.inr ⟨i+slack,h,t,by omega,T.fits (by omega) a,c⟩
  · rw [show n+S.q+slack = n+slack+S.q by omega, S.recurrence d n hn,
      S.recurrence j (n+slack) (by omega), T.matchTop]

def Covers (d j n b : Nat) := ∀ v, S.level d n v → S.level j b v

theorem optimal {d j n slack : Nat} (hn : S.m ≤ n) (T : S.Transfer d j n slack) (b : Nat) :
    S.Covers d j n b ↔ n+slack ≤ b := by
  have R := S.records j
  constructor
  · intro cov
    have a := cov _ ((S.records d).best hn)
    have z := R.upper a
    rw [T.matchTop] at z
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_lt_of_ge z (R.strict (R.starts a) lt)
  · exact fun u _ p => R.mono u (T.fits (Nat.le_refl n) p)

theorem translate (d j n : Nat) (hn : S.m ≤ n) {slack : Nat}
    (bill : n + S.q + slack = S.cost (S.G d n)) :
    S.Transfer (d+1+j) j (n+S.q+S.q*j) slack := by
  induction j with
  | zero => simpa using S.flatten d n hn bill
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc (n+S.q)]
    exact S.keep (by omega) ih

/-- The exact worst-case *minimum* length, allowing arbitrary target words. -/
theorem exact_cost (d j n b : Nat) (hn : S.m ≤ n) :
    S.Covers (d+1+j) j (n+S.q+S.q*j) b ↔ S.cost (S.G d n) + S.q*j ≤ b := by
  have a := (S.records d).large hn
  have u := S.overhead (Nat.le_trans hn a)
  let slack := S.cost (S.G d n) - (n+S.q)
  have bill : n+S.q+slack = S.cost (S.G d n) := by unfold slack; omega
  rw [S.optimal (by omega) (S.translate d j n hn bill)]
  omega

theorem envelope_shift (d j n : Nat) (hn : S.m ≤ n) :
    S.G (d+1+j) (n+S.q+S.q*j) = S.G j (S.cost (S.G d n)+S.q*j) := by
  have a := (S.records d).large hn
  have u := S.overhead (Nat.le_trans hn a)
  let slack := S.cost (S.G d n) - (n+S.q)
  have bill : n+S.q+slack = S.cost (S.G d n) := by unfold slack; omega
  rw [(S.translate d j n hn bill).matchTop]
  congr 1
  omega

-- Stabilization is pointwise in the budget. A new layer consumes positive cost.
def unlimited (n v : Nat) := ∃ d, S.level d n v

theorem raise_level {d e n v : Nat} (de : d ≤ e) (p : S.level d n v) : S.level e n v := by
  induction d generalizing e n v with
  | zero =>
    cases e with
    | zero => exact p
    | succ e => exact Or.inl p
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      change S.wrap _ _ _ at p
      change S.wrap _ _ _
      rcases p with u | ⟨k,h,t,b,l,a⟩
      · exact Or.inl u
      · exact Or.inr ⟨k,h,t,b,ih (by omega) l,a⟩

theorem stabilize_at {n d v : Nat} (depth : n < S.m + S.q*(d+1)) :
    S.unlimited n v ↔ S.level d n v := by
  refine ⟨?_,fun x => ⟨d,x⟩⟩
  rintro ⟨j,h⟩
  induction j generalizing n d v with
  | zero => exact S.raise_level (Nat.zero_le d) h
  | succ j ih =>
    change S.wrap _ _ _ at h
    rcases h with u | ⟨k,y,t,b,l,a⟩
    · exact S.raise_level (d := 0) (Nat.zero_le d) u
    · have start := (S.records j).starts l
      rw [Nat.mul_succ] at depth
      cases d with
      | zero => simp only [Nat.mul_zero] at depth; omega
      | succ d => exact Or.inr ⟨k,y,t,b,ih (by omega) l,a⟩

theorem stabilize (hq : 0 < S.q) {n d v : Nat} (depth : n ≤ d) :
    S.unlimited n v ↔ S.level d n v := by
  apply S.stabilize_at
  have z := Nat.mul_le_mul_right (d+1) hq
  rw [Nat.one_mul] at z
  omega

theorem short_cost {j n : Nat} (hn : S.m ≤ n) (short : n < S.m + S.q*(j+1))
    (b : Nat) : (∀ v, S.unlimited n v → S.level j b v) ↔ n ≤ b := by
  constructor
  · intro cov
    have R := S.records j
    have p := cov _ ⟨j,R.best hn⟩
    exact Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (R.upper p) (R.strict (R.starts p) lt)
  · exact fun le _ u => (S.records j).mono le ((S.stabilize_at short).mp u)

theorem stable_peak (hq : 0 < S.q) {n d : Nat} (hn : S.m ≤ n) (depth : n ≤ d) :
    S.G d n = S.G n n := by
  apply Nat.le_antisymm
  · exact (S.records n).upper ((S.stabilize hq (Nat.le_refl n)).mp
      ⟨d,(S.records d).best hn⟩)
  · exact (S.records d).upper (S.raise_level depth ((S.records n).best hn))

theorem unlimited_exact (hq : 0 < S.q) (j n b : Nat) (hn : S.m ≤ n) :
    (∀ v, S.unlimited (n+S.q+S.q*j) v → S.level j b v) ↔
        S.cost (S.G n n) + S.q*j ≤ b := by
  let d := n+S.q+S.q*j
  have stable : ∀ v, S.unlimited d v ↔ S.level (d+1+j) d v :=
    fun _ => S.stabilize hq (by omega)
  change (∀ v, S.unlimited d v → _) ↔ _
  simp only [stable]
  rw [← S.stable_peak hq hn (show n ≤ d by unfold d; omega)]
  exact S.exact_cost d j n b hn

-- Each prescribed affine target budget is eventually beaten.
theorem separation
    (large : ∀ a b : Nat, ∃ t, ∀ n ≥ t, a*n+b < S.cost (S.base n))
    (j a b : Nat) :
    ∃ t, ∀ N ≥ t, S.m ≤ a*N+b → S.G j (a*N+b) < S.G (j+1) N := by
  obtain ⟨t,H⟩ := large a (a*(S.q+S.q*j)+b)
  refine ⟨t+S.m+S.q+S.q*j, ?_⟩
  intro N hN harg
  let n := N-(S.q+S.q*j)
  have hn : S.m ≤ n := by unfold n; omega
  have eq : N = n+S.q+S.q*j := by unfold n; omega
  have lt := H n (by omega)
  have shift := S.envelope_shift 0 j n hn
  rw [Nat.add_comm (0+1) j, ← eq, G] at shift
  rw [shift]
  apply (S.records j).strict harg
  rw [eq, Nat.add_assoc n, Nat.mul_add]
  omega

-- A value excluded by every suffix has the same budget test at all levels.
theorem protected_value {v : Nat} (avoid : ∀ h t, ¬ S.plug h t v) (d n : Nat) :
    S.level d n v ↔ S.raw n v := by
  cases d with
  | zero => exact Iff.rfl
  | succ d =>
    change S.wrap _ _ _ ↔ _
    refine ⟨?_, Or.inl⟩
    rintro (p | ⟨_,h,t,_,_,out⟩)
    · exact p
    · exact (avoid h t out).elim

theorem protected_cost {n v : Nat} (avoid : ∀ h t, ¬ S.plug h t v)
    (sharp : ∀ b, S.raw b v ↔ n ≤ b) {i j : Nat} (ij : i ≤ j) (b : Nat) :
    S.Covers i j n b ↔ n ≤ b := by
  constructor
  · intro cov
    have w := (S.protected_value avoid i n).mpr ((sharp n).mpr (Nat.le_refl n))
    exact (sharp b).mp ((S.protected_value avoid j b).mp (cov v w))
  · exact fun le _ p => (S.records j).mono le (S.raise_level ij p)

end Frame
end PaperX
