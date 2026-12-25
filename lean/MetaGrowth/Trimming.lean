import MetaGrowth.PAEmbed

/-!
# Paper III, Appendix C. Trimming PA proofs

This ports the standalone syntactic argument in paper3/Q83Syntax.lean to the
formulas used by the infinitary embedding. The same list of depths controls
all lines, so equal premises still match after trimming.
-/

namespace MetaGrowth.Hardy.PA.Quadratic
open Fm
theorem sat_shift_aux (a : Fm) (σ : ℕ → Tm) (ρ τ : ℕ → ℕ) (h : ∀ v, (σ v).eval ρ = τ v) :
    sat (a.subst σ) ρ = sat a τ := by rw [sat_subst, funext h]

def ht : Fm → ℕ
  | .eq _ _ | .lt _ _ => 0
  | .neg a | .all a | .ball _ a => ht a + 1
  | .imp a b => max (ht a) (ht b) + 1

theorem ht_sub (a : Fm) (σ : ℕ → Tm) : ht (a.subst σ) = ht a := by
  induction a generalizing σ <;> simp_all [subst,ht]

theorem tc (a : Tm) (σ τ : ℕ → Tm) :
    (a.subst σ).subst τ = a.subst (fun i => (σ i).subst τ) := by
  induction a <;> simp_all [Tm.subst]

theorem fc (a : Fm) (σ τ : ℕ → Tm) :
    (a.subst σ).subst τ = a.subst (fun i => (σ i).subst τ) := by
  have ll (f g : ℕ → Tm) : (fun i => (lift f i).subst (lift g)) = lift (fun i => (f i).subst g) := by
    funext i; cases i with
    | zero => rfl
    | succ i =>
      change ((f i).shift.subst (lift g)) = ((f i).subst g).shift
      unfold Tm.shift
      rw [tc,tc]; rfl
  induction a generalizing σ τ <;> simp only [subst,tc, *]

theorem sc (a : Fm) (σ : ℕ → Tm) :
    a.shift.subst (lift σ) = (a.subst σ).shift := by
  unfold Fm.shift
  rw [fc,fc]; rfl

def boxF (a : Fm) : Fm := if a.isB then ball Tm.one a.shift else Fm.eq Tm.zero Tm.zero
def wrap (S : List ℕ) (a b : Fm) := if ht a ∈ S then b else boxF a
def trim (S : List ℕ) : Fm → Fm
  | .eq t u => .eq t u
  | .lt t u => .lt t u
  | .neg a => wrap S (.neg a) (.neg (trim S a))
  | .imp a b => wrap S (.imp a b) (.imp (trim S a) (trim S b))
  | .all a => wrap S (.all a) (.all (trim S a))
  | .ball t a => wrap S (.ball t a) (.ball t (trim S a))

theorem ws (S : List ℕ) (a b : Fm) (σ : ℕ → Tm) :
    (wrap S a b).subst σ = wrap S (a.subst σ) (b.subst σ) := by
  simp only [wrap,boxF,ht_sub,isB_subst];split <;> try rfl
  split <;> simp [subst,Tm.subst,sc]

theorem ts (S : List ℕ) (a : Fm) (σ : ℕ → Tm) :
    (trim S a).subst σ = trim S (a.subst σ) := by
  induction a generalizing σ <;> simp only [trim,ws,subst, *]

variable (S : List ℕ)
theorem trim_b (a : Fm) (ha : a.isB) : (trim S a).isB := by
  have hb (a : Fm) : (boxF a).isB := by
    unfold boxF;split <;> simp_all [isB,Fm.shift,isB_subst]
  induction a <;> simp_all only [trim,wrap,isB,Bool.and_eq_true] <;>
    first | contradiction | (split <;> simp_all [isB])

theorem trim_sat (a : Fm) (ha : a.isB) (ρ : ℕ → ℕ) : sat (trim S a) ρ ↔ sat a ρ := by
  have hb (b : Fm) (h : b.isB) (r : ℕ → ℕ) : sat (boxF b) r ↔ sat b r := by
    simp only [boxF,h,ite_true,sat,Tm.eval,Fm.shift,fun i => sat_shift_aux b (fun v => Tm.var (v+1)) (scons i r) r (fun _ => rfl)]
    simp
  induction a generalizing ρ with
  | eq | lt => rfl
  | all => contradiction
  | neg a ih =>
    rw [trim,wrap];split
    · simp only [sat,ih ha]
    · exact hb _ ha _
  | imp a b ia ib =>
    rw [trim,wrap];split
    · simp only [isB,Bool.and_eq_true] at ha
      simp only [sat,ia ha.1,ib ha.2]
    · exact hb _ ha _
  | ball t a ih =>
    rw [trim,wrap];split
    · simp only [sat,ih ha]
    · exact hb _ ha _


def visible (S : List ℕ) : Nat → Fm → Prop
  | 0, _ => True
  | k+1, imp a b => ht (imp a b) ∈ S ∧ visible S k a ∧ visible S k b
  | k+1, neg a => ht (neg a) ∈ S ∧ visible S k a
  | k+1, all a => ht (all a) ∈ S ∧ visible S k a
  | k+1, ball t a => ht (ball t a) ∈ S ∧ visible S k a
  | _+1, _ => True

theorem logical {a : Fm} (h : LogAx a) (v : visible S 4 a) : LogAx (trim S a) := by
  cases h with
  | a1 a b =>
    have goal := LogAx.a1 (trim S a) (trim S b)
    simp only [visible] at v
    simp only [trim,wrap,ite_eq_left (v.1),ite_eq_left (v.2.2.1)]
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal
  | a2 a b c =>
    have goal := LogAx.a2 (trim S a) (trim S b) (trim S c)
    simp only [visible] at v
    simp only [trim,wrap,ite_eq_left (v.1),ite_eq_left (v.2.1.1),ite_eq_left (v.2.1.2.2.1),ite_eq_left (v.2.2.1),ite_eq_left (v.2.2.2.1.1),ite_eq_left (v.2.2.2.2.1)]
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal
  | a3 a b =>
    have goal := LogAx.a3 (trim S a) (trim S b)
    simp only [visible] at v
    simp only [trim,wrap,ite_eq_left (v.1),ite_eq_left (v.2.1.1),ite_eq_left (v.2.1.2.1.1),ite_eq_left (v.2.1.2.2.1),ite_eq_left (v.2.2.1),ite_eq_left (v.2.2.2.1.1)]
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal
  | a4 a t =>
    have goal := LogAx.a4 (trim S a) t
    simp only [visible] at v
    simp only [trim,wrap,ite_eq_left (v.1),ite_eq_left (v.2.1.1)]
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal
  | a5 a b =>
    have goal := LogAx.a5 (trim S a) (trim S b)
    simp only [visible] at v
    simp only [trim,wrap,ite_eq_left (v.1),ite_eq_left (v.2.1.1),ite_eq_left (v.2.1.2.1),ite_eq_left (v.2.2.1),ite_eq_left (v.2.2.2.2.1)]
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal
  | e1 t =>
    have goal := LogAx.e1 t
    simp only [visible] at v
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal
  | e2 a s t =>
    have goal := LogAx.e2 (trim S a) s t
    simp only [visible] at v
    simp only [trim,wrap,ite_eq_left (v.1),ite_eq_left (v.2.2.1)]
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal
  | b1 t a =>
    have goal := LogAx.b1 t (trim S a)
    simp only [visible] at v
    simp only [trim,wrap,ite_eq_left (v.1),ite_eq_left (v.2.1.1),ite_eq_left (v.2.2.1),ite_eq_left (v.2.2.2.1)]
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal
  | b2 t a =>
    have goal := LogAx.b2 t (trim S a)
    simp only [visible] at v
    simp only [trim,wrap,ite_eq_left (v.1),ite_eq_left (v.2.1.1),ite_eq_left (v.2.1.2.1),ite_eq_left (v.2.2.1)]
    simpa only [Fm.inst,Fm.shift,ts,trim] using goal

theorem induction_ok (a : Fm) (v : visible S 4 (ind a)) :
    trim S (ind a) = ind (trim S a) := by
  simp only [ind,visible,Fm.inst] at v
  simp only [ind,trim,wrap,ite_eq_left v.1,ite_eq_left v.2.2.1,
    ite_eq_left v.2.2.2.1.1,ite_eq_left v.2.2.2.1.2.1,ite_eq_left v.2.2.2.2.1,Fm.inst,ts]

theorem mp_ok (a b : Fm) (v : visible S 4 (imp a b)) :
    trim S (imp a b) = imp (trim S a) (trim S b) := by
  simp only [visible] at v
  simp only [trim,wrap,ite_eq_left v.1]

theorem gen_ok (a : Fm) (v : visible S 4 (all a)) :
    trim S (all a) = all (trim S a) := by
  simp only [visible] at v
  simp only [trim,wrap,ite_eq_left v.1]

theorem end_ok (a : Fm) (v : visible S 4 (exs a)) (ha : a.isB) :
    trim S (exs a) = exs (trim S a) ∧ (trim S a).isB ∧
      ∀ ρ, sat (trim S a) ρ ↔ sat a ρ := by
  refine ⟨?_, trim_b S a ha, trim_sat S a ha⟩
  simp only [exs,visible] at v
  simp only [exs,trim,wrap,ite_eq_left v.1,ite_eq_left v.2.1,ite_eq_left v.2.2.1]

def marks : ℕ → Fm → List ℕ
  | 0, _ => []
  | k+1, imp a b => ht (imp a b) :: (marks k a ++ marks k b)
  | k+1, neg a => ht (neg a) :: marks k a
  | k+1, all a => ht (all a) :: marks k a
  | k+1, ball t a => ht (ball t a) :: marks k a
  | _+1, _ => []

theorem marks_ok (k : ℕ) (a : Fm) (h : ∀ m ∈ marks k a, m ∈ S) : visible S k a := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    cases a <;> simp only [marks, visible, List.mem_cons,List.mem_append] at *
    all_goals refine ⟨h _ (.inl rfl), ?_⟩
    all_goals first
      | exact ih _ (fun m hm => h m (.inr hm))
      | exact ⟨ih _ (fun m hm => h m (.inr (.inl hm))),ih _ (fun m hm => h m (.inr (.inr hm)))⟩

theorem ht_size (a : Fm) : ht a ≤ a.size := by
  induction a <;> simp only [ht,size] <;> omega

theorem marks_weight (a : Fm) (k : ℕ) : (marks k a).sum ≤ k * a.size := by
  induction k generalizing a with
  | zero => simp [marks]
  | succ k ih =>
    have h := ht_size a
    rw [Nat.succ_mul]
    cases a with
    | eq | lt => simp [marks]
    | neg a | all a | ball _ a =>
      have := ih a
      simp only [marks,List.sum_cons,size,Nat.mul_add,Nat.mul_one] at *
      omega
    | imp a b =>
      have := ih a
      have := ih b
      simp only [marks,List.sum_cons,List.sum_append,size,Nat.mul_add,Nat.mul_one] at *
      omega

def cnt (S : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cnt S n + if n+1 ∈ S then 1 else 0

theorem smaller {m n : ℕ} (h : m < n) (hn : n ∈ S) : cnt S m < cnt S n := by
  have mono (i j : ℕ) (le : i ≤ j) : cnt S i ≤ cnt S j := by
    induction j with
    | zero => have : i = 0 := by omega
              subst i; omega
    | succ j ih =>
      by_cases e : i = j+1
      · rw [e]
      · have := ih (by omega); simp only [cnt]; omega
  cases n with
  | zero => omega
  | succ n =>
    have := mono m n (by omega)
    rw [cnt,ite_eq_left hn];omega

def rank : Fm → ℕ
  | .eq _ _ | .lt _ _ => 0
  | .neg a => rank a
  | .all a => rank a + 1
  | .ball _ a => if a.isB then 0 else rank a + 2
  | .imp a b => max (rank a) (rank b) + 1

theorem box_rank (a : Fm) : rank (boxF a) = 0 := by
  unfold boxF;split <;> simp_all [rank,Fm.shift,isB_subst]

theorem rank_ok (a : Fm) : rank (trim S a) ≤ 2 * cnt S (ht a) := by
  induction a with
  | eq | lt => simp [trim,rank]
  | neg a ih | all a ih | ball _ a ih =>
    rw [trim,wrap];split
    · rename_i h
      have := smaller S (m:=ht a) (by simp [ht]) h
      simp only [rank];try split
      all_goals omega
    · rw [box_rank];omega
  | imp a b ia ib =>
    rw [trim,wrap];split
    · rename_i h
      have := smaller S (m:=ht a) (by simp only [ht];omega) h
      have := smaller S (m:=ht b) (by simp only [ht];omega) h
      simp only [rank];omega
    · rw [box_rank];omega

def mass (S : List ℕ) (n : ℕ) := (S.filter (fun x => decide (x ≤ n))).sum

theorem mass_step (n : ℕ) : mass S n + (if n+1 ∈ S then n+1 else 0) ≤ mass S (n+1) := by
  induction S with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass,List.filter_cons,List.mem_cons,decide_eq_true_eq] at *
    by_cases hy : n+1 ∈ xs <;> simp only [hy,or_true,or_false,ite_true,ite_false] at *
    · split <;> split <;> (try simp only [List.sum_cons]) <;> omega
    · split <;> split <;> split <;> (try simp only [List.sum_cons]) <;> omega

theorem mass_bound (n : ℕ) : mass S n ≤ S.sum := by
  induction S with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass,List.filter_cons,List.sum_cons] at *
    split <;> (try simp only [List.sum_cons]) <;> omega

theorem square (n : ℕ) : cnt S n * cnt S n ≤ 2 * mass S n ∧ cnt S n ≤ n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    have h := mass_step S n
    simp only [cnt]
    split at h <;> rename_i hmem <;> simp only [hmem,ite_true,ite_false,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] <;> omega

theorem rank_square (a : Fm) : rank (trim S a) * rank (trim S a) ≤ 8 * S.sum := by
  have h := rank_ok S a
  have t := Nat.mul_le_mul h h
  rw [Nat.mul_mul_mul_comm] at t
  have := (square S (ht a)).1
  have := mass_bound S (ht a)
  omega


/-- Total node count for a list of proof lines. -/
def budget : List Fm → Nat
  | [] => 0
  | a :: l => a.size + budget l

/-- Mark the first four layers of each line, retaining repeated depths. -/
def support : List Fm → List Nat
  | [] => []
  | a :: l => marks 4 a ++ support l

theorem support_cost (l : List Fm) : (support l).sum ≤ 4 * budget l := by
  induction l with
  | nil => simp [support,budget]
  | cons a l ih =>
    simp only [support,budget,List.sum_append]
    have := marks_weight a 4
    omega

theorem support_ok {a : Fm} {l : List Fm} (ha : a ∈ l) : visible (support l) 4 a := by
  apply marks_ok
  intro i hi
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [support,List.mem_append]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Or.inl hi
    · exact Or.inr (ih h)

theorem global_rank (l : List Fm) (a : Fm) :
    rank (trim (support l) a) * rank (trim (support l) a) ≤ 32 * budget l := by
  have := support_cost l
  have := rank_square (support l) a
  omega

end MetaGrowth.Hardy.PA.Quadratic
