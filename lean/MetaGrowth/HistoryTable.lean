import MetaGrowth.HistorySound

/-! Encoding any finite set of records by divisibility on a fixed box. -/
namespace MetaGrowth.Hardy.PA.History

inductive Fact
  | copy (e j t c : ℕ)
  | pred (a x c : ℕ)
  | eval (a x y : ℕ)
  deriving DecidableEq

def index (k a x y z : ℕ) := key k (key a (key x (key y z))) + 1

def Fact.idx : Fact → ℕ
  | .copy e j t c => index 2 e j t c
  | .pred a x c => index 1 a x c 0
  | .eval a x y => index 0 a x y 0

def recorded (d w : ℕ) : Fact → Prop
  | .copy e j t c => row d w 2 e j t c
  | .pred a x c => row d w 1 a x c 0
  | .eval a x y => row d w 0 a x y 0

private theorem key_eq {a b c d : ℕ} : key a b = key c d ↔ a = c ∧ b = d :=
  ⟨key_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem idx_inj {f g : Fact} (h : f.idx = g.idx) : f = g := by
  cases f <;> cases g <;> simp [Fact.idx,index,key_eq] at h <;> simp [h]

theorem idx_pos (f : Fact) : 0 < f.idx := by
  cases f <;> exact Nat.succ_pos _

private def modulus (d i : ℕ) := d*i+1

private theorem coprime_lt {d i j M : ℕ} (hd : M.factorial ∣ d)
    (h : i < j) (hj : j ≤ M) : Nat.Coprime (modulus d i) (modulus d j) := by
  let g := Nat.gcd (modulus d i) (modulus d j)
  have hi : g ∣ d*i+1 := Nat.gcd_dvd_left _ _
  have hj' : g ∣ d*j+1 := Nat.gcd_dvd_right _ _
  have h1 := Nat.dvd_sub (dvd_mul_of_dvd_left hi j) (dvd_mul_of_dvd_left hj' i)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,Nat.mul_right_comm d i j,
    Nat.add_sub_add_left] at h1
  have h2 : g ∣ d := h1.trans ((Nat.dvd_factorial (by omega) (by omega : j-i ≤ M)).trans hd)
  have h3 := Nat.dvd_sub hi (dvd_mul_of_dvd_left h2 i)
  rw [Nat.add_sub_cancel_left] at h3
  exact Nat.eq_one_of_dvd_one h3

private theorem coprime_prod {d i M : ℕ} (hd : M.factorial ∣ d) (hi : i ≤ M)
    (s : Finset Fact) (hs : ∀ f ∈ s, f.idx ≤ M ∧ i ≠ f.idx) :
    Nat.Coprime (modulus d i) (∏ f ∈ s, modulus d f.idx) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert f s hf ih =>
    rw [Finset.prod_insert hf]
    obtain ⟨h1,h2⟩ := hs f (Finset.mem_insert_self _ _)
    refine Nat.Coprime.mul_right ?_ (ih (fun a ha => hs _ (Finset.mem_insert_of_mem ha)))
    rcases lt_or_gt_of_ne h2 with h|h
    · exact coprime_lt hd h h1
    · exact (coprime_lt hd h hi).symm

theorem recorded_iff (d w : ℕ) (hw : 0 < w) (f : Fact) :
    recorded d w f ↔ modulus d f.idx ∣ w := by
  have h (k a x y z : ℕ) : row d w k a x y z ↔ modulus d (index k a x y z) ∣ w := by
    constructor
    · rintro ⟨q,_,e⟩; exact ⟨q,e⟩
    · rintro ⟨q,e⟩
      exact ⟨q,Nat.lt_succ_of_le (Nat.le_of_dvd hw ⟨_, by rw [Nat.mul_comm]; exact e⟩),e⟩
  cases f <;> exact h _ _ _ _ _

/-- Every requested entry is present. No spurious entries occur through
index N. The extra factor d² guarantees that the code is large enough. -/
theorem encode (s : Finset Fact) (N b : ℕ) :
    ∃ d w : ℕ, b < w ∧ d < w ∧ (∀ f ∈ s, recorded d w f) ∧
      (∀ f, f.idx ≤ N → recorded d w f → f ∈ s) := by
  let M := N + s.sup Fact.idx
  let d := M.factorial * (b+2)
  let w := (d*d) * (∏ f ∈ s, modulus d f.idx)
  have hd : M.factorial ∣ d := dvd_mul_right _ _
  have hd' : b < d := by
    have := Nat.mul_le_mul_right (b+2) (Nat.factorial_pos M)
    rw [Nat.one_mul] at this
    unfold d; omega
  have hp (u : Finset Fact) : 0 < ∏ f ∈ u, modulus d f.idx := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert f u hf ih => rw [Finset.prod_insert hf]; exact Nat.mul_pos (Nat.succ_pos _) ih
  have hdp : 0 < d := by omega
  have hw : 0 < w := Nat.mul_pos (Nat.mul_pos hdp hdp) (hp s)
  have hh : d*d ≤ w := Nat.le_of_dvd hw (dvd_mul_right _ _)
  have hlarge : d < w := by
    have : 2 ≤ d := by
      unfold d
      have := Nat.factorial_pos M
      nlinarith
    nlinarith
  refine ⟨d,w,by omega,hlarge,?_,?_⟩
  · intro f hf
    rw [recorded_iff _ _ hw]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hf) _
  · intro f hf hr
    rw [recorded_iff _ _ hw] at hr
    by_contra hnot
    have hm : f.idx ≤ M := by unfold M; omega
    have hcop : Nat.Coprime (modulus d f.idx) d := by
      let g := Nat.gcd (modulus d f.idx) d
      have h1 : g ∣ d*f.idx+1 := Nat.gcd_dvd_left _ _
      have h2 : g ∣ d := Nat.gcd_dvd_right _ _
      have h3 := Nat.dvd_sub h1 (dvd_mul_of_dvd_left h2 f.idx)
      rw [Nat.add_sub_cancel_left] at h3
      exact Nat.eq_one_of_dvd_one h3
    have hprod := coprime_prod hd hm s (by
      intro a ha
      exact ⟨(Finset.le_sup (f := Fact.idx) ha).trans (Nat.le_add_left _ _),
        fun he => hnot ((idx_inj he).symm ▸ ha)⟩)
    have he := ((hcop.mul_right hcop).mul_right hprod).eq_one_of_dvd hr
    unfold modulus at he
    have := Nat.mul_pos hdp (idx_pos f)
    omega

end MetaGrowth.Hardy.PA.History
