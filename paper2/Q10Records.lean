import Std

/-!
Finite checks for the Paper II note on Q10.
Ranks can be coded by naturals within any single finite row with its marker.
No claim about obtaining the row, its ranks, or the complexity bounds effectively.
-/

namespace Q10Records

structure Event where
  rank : Nat
  code : Nat
  value : Nat

/-- Include all ties at the marker, independently of the code order. -/
def through (r : Nat) : List Event → Nat
  | [] => 0
  | e :: es => max (if e.rank ≤ r then e.value else 0) (through r es)

theorem through_ge {r : Nat} {es : List Event} {e : Event}
    (mem : e ∈ es) (le : e.rank ≤ r) : e.value ≤ through r es := by
  induction es with
  | nil => simp at mem
  | cons h t ih =>
    rw [through]
    rcases List.mem_cons.mp mem with eq | rest
    · subst h
      rw [ite_eq_left le]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

/-- Stop before the first value at least m, including a possible overshoot. -/
def before (m : Nat) : List Event → List Nat
  | [] => []
  | e :: es => if e.value < m then e.code :: before m es else []

theorem before_subset {m k : Nat} {es : List Event} (h : k ∈ before m es) :
    ∃ e ∈ es, e.code = k := by
  induction es with
  | nil => simp [before] at h
  | cons e es ih =>
    rw [before] at h
    split at h
    · rcases List.mem_cons.mp h with eq | rest
      · exact ⟨e, by simp, eq.symm⟩
      · obtain ⟨f, hf, hk⟩ := ih rest
        exact ⟨f, List.mem_cons_of_mem _ hf, hk⟩
    · simp at h

theorem seen {m : Nat} {es : List Event} {e : Event}
    (ord : es.Pairwise (fun a b => a.rank ≤ b.rank))
    (mem : e ∈ es) (small : through e.rank es < m) :
    e.code ∈ before m es := by
  induction es with
  | nil => simp at mem
  | cons h t ih =>
    have ho := List.pairwise_cons.mp ord
    have le : h.rank ≤ e.rank := by
      rcases List.mem_cons.mp mem with eq | rest
      · exact Nat.le_of_eq (congrArg Event.rank eq.symm)
      · exact ho.1 e rest
    have lt := Nat.lt_of_le_of_lt (through_ge (List.mem_cons_self ..) le) small
    rw [before, ite_eq_left lt]
    rcases List.mem_cons.mp mem with eq | rest
    · simp [eq]
    · apply List.mem_cons_of_mem
      apply ih ho.2 rest
      rw [through] at small
      exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) small

/-- The graph-to-formula translation is the hypothesis 'frame'.
The record bound concerns K, not arbitrary event values. -/
theorem erasure {K : Nat → Nat} {n m i cost tag : Nat} {es : List Event}
    (ord : es.Pairwise (fun a b => a.rank ≤ b.rank))
    (record : ∀ x, K x ≤ n → x ≤ m)
    (short : K i + cost ≤ n)
    (frame : ∀ e ∈ es, e.code = tag →
      K (through e.rank es + 1) ≤ K i + cost) :
    tag ∈ before m es ↔ ∃ e ∈ es, e.code = tag := by
  refine ⟨before_subset, ?_⟩
  rintro ⟨e, he, rfl⟩
  exact seen ord he (record _ (Nat.le_trans (frame e he rfl) short))

theorem position_cost {K : Nat → Nat} {n m j cost value : Nat}
    (record : ∀ x, K x ≤ n → x ≤ m) (hit : m ≤ value)
    (frame : K (value + 1) ≤ K j + cost) : n < K j + cost := by
  apply Nat.lt_of_not_ge
  intro h
  have := record _ (Nat.le_trans frame h)
  omega

/-- 'start' is j*b, 'inner' is the raw input length, and d the frame size.
The hypotheses also allow d = 0 for an ordinary entry. -/
theorem overhead {w start b inner d C slack fullSlack δ : Nat}
    (lo : start < inner) (hi : inner ≤ start + b)
    (room : w * d + 1 ≤ C + slack) (mono : slack ≤ fullSlack) (bit : δ ≤ 1) :
    let t := w * (start + b) + C + slack + δ
    w * (inner + d) + 1 ≤ t ∧
      t ≤ w * (inner + d) + w * b + C + 1 + fullSlack := by
  dsimp
  have h₁ := Nat.mul_le_mul_left w (Nat.le_of_lt lo)
  have h₂ := Nat.mul_le_mul_left w hi
  simp only [Nat.mul_add] at *
  omega

/-- The ordinary and earlier maxima are absorbed at both budgets.
A guarded entry with a false guard contributes zero. -/
def early (prior raw L M : Nat) (middle guard : Bool) : Nat :=
  max (max prior raw) (max L (max (if middle then M else 0)
    (if guard then L + 1 else 0)))

theorem readout {prior raw L M H : Nat}
    (old : prior < L) (base : raw < L) (lm : L < M) (mh : M < H)
    (guard : Bool) :
    early prior raw L M false false = L ∧
    early prior raw L M true false = M ∧
    early prior raw L M false guard = L + guard.toNat ∧
    max (early prior raw L M true guard) H = H := by
  cases guard <;> simp [early] <;> omega

/-- The wrapped winner is an attainable, high-complexity threshold.
N is the last block endpoint fitting together with the fixed frame. -/
theorem band {K m : Nat → Nat} {N n d h t : Nat}
    (record : ∀ r x, K x ≤ r → x ≤ m r)
    (mono : ∀ r s, r ≤ s → m r ≤ m s)
    (attain : K (m N) ≤ N)
    (close : n - d ≤ N) (fits : N + h ≤ n)
    (lifted : K t ≤ K (m N) + h) (larger : m N < t) :
    m (n - d) < t ∧ t ≤ m n ∧ n - d < K t ∧ K t ≤ n := by
  have upper : K t ≤ n := by omega
  have lower : N < K t := by
    apply Nat.lt_of_not_ge
    intro le
    exact (Nat.not_le_of_lt larger) (record N t le)
  exact ⟨Nat.lt_of_le_of_lt (mono _ _ close) larger, record n t upper, by omega, upper⟩

/-- A template acts on all solutions, including non-natural ones. -/
theorem singleton_image {α : Type} (F : α → α)
    (inj : ∀ a b, F a = F b → a = b) (sol : α → Prop) (x : α) :
    (∀ z, (∃ y, sol y ∧ F y = z) ↔ z = F x) ↔ (∀ y, sol y ↔ y = x) := by
  constructor
  · intro h y
    constructor
    · intro sy
      exact inj y x ((h (F y)).mp ⟨y, sy, rfl⟩)
    · intro eq
      obtain ⟨a, sa, ha⟩ := (h (F x)).mpr rfl
      rw [eq, ← inj a x ha]
      exact sa
  · intro h z
    constructor
    · rintro ⟨y, sy, rfl⟩
      rw [(h y).mp sy]
    · intro eq
      exact ⟨x, (h x).mpr rfl, eq.symm⟩

/-! Section 3. A branch may diverge on counterfactual replies.
Only an actual finite run is required for replay. -/
namespace BoundedUse

structure Query where
  which : Bool
  row : Nat
  threshold : Nat

abbrev Table := Bool → Nat → Nat

def reply (f : Table) (q : Query) : Bool :=
  decide (q.threshold < f q.which q.row)

def clipped (f : Table) (d : Nat) (q : Query) : Bool :=
  if q.row ≤ d then reply f q else true

/-- Partial deterministic interaction, with state including any fixed side oracle.
A missing transition may model a diverging internal computation. -/
inductive Step (σ : Type) where
  | stop (out : Nat)
  | ask (q : Query) (next : Bool → σ)

variable {σ : Type}

inductive Run (machine : σ → Option (Step σ)) (ans : Query → Bool) :
    σ → List Query → Nat → Prop where
  | done {s out} (halt : machine s = some (.stop out)) : Run machine ans s [] out
  | more {s q next qs out} (req : machine s = some (.ask q next))
      (tail : Run machine ans (next (ans q)) qs out) :
      Run machine ans s (q :: qs) out

theorem replay {machine : σ → Option (Step σ)} {s : σ}
    {f : Table} {d out : Nat} {qs : List Query}
    (run : Run machine (reply f) s qs out)
    (neg : ∀ q ∈ qs, reply f q = false → q.row ≤ d) :
    Run machine (clipped f d) s qs out := by
  induction run with
  | done halt => exact .done halt
  | @more s q next qs out req _ ih =>
    have agree : clipped f d q = reply f q := by
      unfold clipped
      split
      · rfl
      · rename_i high
        cases e : reply f q with
        | false => exact False.elim (high (neg q (by simp) e))
        | true => rfl
    apply Run.more req
    rw [agree]
    exact ih (fun x hx => neg x (List.mem_cons_of_mem _ hx))

/-- A short list of true labels that has the correct cardinality is exact. -/
theorem count_exact {α : Type} {xs ys : List α} (initial : xs <+: ys)
    (count : xs.length = ys.length) : xs = ys := by
  obtain ⟨tail, rfl⟩ := initial
  simp at count
  simp [count]

/-- Contradiction if all negative answers lie in a short table.
K is applied to codes of finite objects (k, the table and the answers). -/
theorem insufficient {K : Nat → Nat} {k table output d C overhead : Nat}
    (hard : k < K output + overhead)
    (simulate : K output ≤ K k + K table + overhead)
    (short : K table ≤ C * (d + 1))
    (small : K k + C * (d + 1) + 2 * overhead ≤ k) : False := by
  omega

/-- If the whole tree through r rounds has a short maximum, no actual
branch containing the required high threshold can finish in r rounds. -/
theorem rounds {K R : Nat → Nat} {k s t c H roundsUsed : Nat} {G : Nat → Nat → Nat}
    (record : ∀ x, K x ≤ t → x < R t)
    (winner : K (R s) ≤ s + c)
    (frame : ∀ r, K (G k r) ≤ K k + K r + c)
    (room : K k + s + 2 * c ≤ t)
    (high : R t ≤ H)
    (tree : ∀ r, roundsUsed ≤ r → H ≤ G k r) :
    R s < roundsUsed := by
  apply Nat.lt_of_not_ge
  intro small
  have := frame (R s)
  have low := record (G k (R s)) (by omega)
  exact (Nat.not_le_of_lt low) (Nat.le_trans high (tree (R s) small))

/-- A run that could only be replayed using a large table must actually
receive a negative answer beyond the proposed cutoff. -/
theorem high_negative {machine : σ → Option (Step σ)} {s : σ}
    {f : Table} {d out k table C overhead : Nat} {qs : List Query}
    {K : Nat → Nat}
    (run : Run machine (reply f) s qs out)
    (hard : k < K out + overhead)
    (frame : Run machine (clipped f d) s qs out →
      K out ≤ K k + K table + overhead)
    (short : K table ≤ C * (d + 1))
    (small : K k + C * (d + 1) + 2 * overhead ≤ k) :
    ∃ q ∈ qs, d < q.row ∧ f q.which q.row ≤ q.threshold := by
  apply Classical.byContradiction
  intro no
  apply insufficient hard _ short small
  apply frame
  apply replay run
  intro q mem negative
  apply Nat.le_of_not_gt
  intro high
  apply no
  exact ⟨q, mem, high, by simpa [reply] using negative⟩

/-- The natural-number transform used in Section 4. -/
def pack (y mask : Nat) := 2 ^ y + mask % 2 ^ y

theorem pack_lt {x y : Nat} (lt : x < y) (u v : Nat) :
    pack x u < pack y v := by
  have step : 2 ^ (x + 1) ≤ 2 ^ y :=
    Nat.pow_le_pow_right (by decide) lt
  rw [Nat.pow_succ] at step
  have rem := Nat.mod_lt u (show 0 < 2 ^ x from Nat.two_pow_pos x)
  unfold pack
  omega

theorem unpack {y mask : Nat} (fits : mask < 2 ^ y) :
    pack y mask - 2 ^ y = mask := by
  simp [pack, Nat.mod_eq_of_lt fits]

#print axioms high_negative
#print axioms pack_lt
#print axioms unpack
#print axioms replay
#print axioms count_exact
#print axioms insufficient
#print axioms rounds

end BoundedUse

#print axioms band
#print axioms singleton_image
#print axioms erasure
#print axioms position_cost
#print axioms overhead
#print axioms readout

end Q10Records
