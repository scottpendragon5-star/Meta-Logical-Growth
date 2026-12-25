import MetaGrowth.HistoryFormula

/-! Soundness of the bounded checker, including noncanonical encodings.
No assumptions about which rows the integer w can represent are needed.
-/
namespace MetaGrowth.Hardy.PA.History
open CE Upper

private theorem key_lt {x y u v : ℕ} (h : x+y < u+v) : key x y < key u v := by
  have := Nat.mul_le_mul (show x+y+1 ≤ u+v by omega) (show x+y+1 ≤ u+v by omega)
  unfold key
  nlinarith

theorem key_inj {x y u v : ℕ} (h : key x y = key u v) : x = u ∧ y = v := by
  have hs : x+y = u+v := by
    rcases lt_trichotomy (x+y) (u+v) with e|e|e
    · exact (ne_of_lt (key_lt e) h).elim
    · exact e
    · exact (ne_of_lt (key_lt e) h.symm).elim
  unfold key at h
  rw [hs] at h
  omega

theorem no_cell {e t : ℕ} : ¬ node 1 e t := by
  rintro (h | ⟨_,h,_⟩ | h) <;> omega

theorem unique {c e t f u : ℕ} (h : node c e t) (g : node c f u) :
    e = f ∧ t = u := by
  rcases h with ⟨_,_,_⟩ | ⟨⟨_,_,_⟩,_,_⟩ | h <;>
    rcases g with ⟨_,_,_⟩ | ⟨⟨_,_,_⟩,_,_⟩ | g <;> try omega
  exact key_inj (by omega)

inductive Den : ℕ → CE → Prop
  | nil : Den 1 (mk [])
  | cell {c e t : ℕ} {α : CE} {r : List CE} :
      node c e t → Den e α → Den t (mk r) → Den c (mk (α :: r))

theorem tower_code (i : ℕ) : Den (i+i) (tower i) := by
  induction i with
  | zero => exact .cell (.inl ⟨rfl,rfl,rfl⟩) .nil .nil
  | succ i ih =>
    exact .cell (.inr (.inl ⟨⟨i+1,by omega,rfl⟩,by omega,rfl⟩)) ih .nil

theorem at_nil {α : CE} (d : Den 1 α) : α = mk [] := by
  cases d with
  | nil => rfl
  | cell h _ _ => exact (no_cell h).elim

theorem nonempty {c : ℕ} {α : CE} (d : Den c α) (h : c ≠ 1) :
    ∃ x xs, α = mk (x :: xs) := by
  cases d with
  | nil => contradiction
  | cell _ _ _ => exact ⟨_,_,rfl⟩

theorem split_cell {c e t : ℕ} {α : CE} (d : Den c α) (h : node c e t) :
    ∃ β r, α = mk (β :: r) ∧ Den e β ∧ Den t (mk r) := by
  cases d with
  | nil => exact (no_cell h).elim
  | cell g he ht =>
    obtain ⟨rfl,rfl⟩ := unique h g
    exact ⟨_,_,rfl,he,ht⟩

variable {b d w : ℕ}

theorem copies_sound (hc : copies b d w) {e j t c : ℕ} {α : CE} {r : List CE}
    (he : e < b) (hj : j < b) (ht : t < b) (hc' : c < b)
    (de : Den e α) (dt : Den t (mk r)) (h : row d w 2 e j t c) :
    Den c (mk (List.replicate j α ++ r)) := by
  induction j generalizing c with
  | zero =>
    rcases hc _ he _ hj _ ht _ hc' h with ⟨_,rfl⟩|⟨_,_,_,_,e,_⟩
    · exact dt
    · omega
  | succ j ih =>
    rcases hc _ he _ hj _ ht _ hc' h with ⟨e,_⟩|⟨k,hk,u,hu,hk',hn,hr⟩
    · omega
    obtain rfl : k = j := by omega
    rw [List.replicate_succ,List.cons_append]
    exact .cell hn de (ih hk hu hr)

theorem steps_sound (hc : copies b d w) (hs : steps b d w)
    {a x c : ℕ} {α : CE} (ha : a < b) (hx : x < b) (hc' : c < b)
    (da : Den a α) (h : row d w 1 a x c 0) : Den c (P x α) := by
  induction da generalizing c with
  | nil =>
    obtain ⟨_,_,_,_,hn,_⟩ := hs _ ha _ hx _ hc' h
    exact (no_cell hn).elim
  | @cell a e t β r hn de dt ih _ =>
    obtain ⟨f,hf,u,hu,hf',g⟩ := hs _ ha _ hx _ hc' h
    obtain ⟨rfl,rfl⟩ := unique hn hf'
    rcases g with ⟨rfl,rfl⟩ | ⟨s,hs',hn',hx',hr⟩ | ⟨j,_,s,_,v,hv,hn',hj,hv',hr⟩
    · rw [at_nil de,P]
      exact dt
    · obtain ⟨γ,l,rfl,dγ,ds⟩ := split_cell de hn'
      rw [at_nil dγ,P]
      exact copies_sound hc hs' hx' hu hc' ds dt hr
    · obtain ⟨γ,l,hβ,dγ,_⟩ := split_cell de hn'
      obtain ⟨z,zs,rfl⟩ := nonempty dγ hj
      have hvd := ih hf hv hv'
      rw [hβ] at hvd ⊢
      rw [P]
      exact .cell hr hvd dt

theorem runs_sound (hc : copies b d w) (hs : steps b d w) (hr : runs b d w)
    {a x y : ℕ} {α : CE} (ha : a < b) (hx : x < b) (hy : y < b)
    (da : Den a α) (h : row d w 0 a x y 0) : y = H α x := by
  induction ho : val α using WellFoundedLT.induction generalizing α a x with
  | ind o ih =>
    rcases hr _ ha _ hx _ hy h with ⟨rfl,rfl⟩|⟨e,_,t,ht,hn,g⟩
    · rw [at_nil da,H_zero]
    obtain ⟨β,r,rfl,de,dt⟩ := split_cell da hn
    have hlt : val (P x (mk (β :: r))) < o := ho ▸ val_P_lt x β r
    rcases g with ⟨rfl,hx',h'⟩|⟨c,hc',he,hp,h'⟩
    · rw [at_nil de,P] at hlt
      rw [at_nil de,H_succ]
      exact ih _ hlt ht hx' dt h' rfl
    · obtain ⟨z,zs,rfl⟩ := nonempty de he
      rw [H_lim]
      exact ih _ hlt hc' hx (steps_sound hc hs ha hx hc' da hp) h' rfl

theorem sound {i x y w : ℕ} (h : check (i+i) x y w) : y = F (tower i) x := by
  obtain ⟨b,_,d,_,c,hc,hx,hy,hn,hrow,hcopies,hsteps,hruns⟩ := h
  rw [F_eq_H]
  exact runs_sound hcopies hsteps hruns hc hx hy (.cell hn (tower_code i) .nil) hrow

def language (domain left right : Fm) : Language where
  trace := checkFm (.var 0) (.var 1) (.var 2) (.var 3)
  domain := domain
  left := left
  right := right
  traceB := check_bounded _ _ _ _

theorem correct (domain left right : Fm) : Correct (language domain left right) := by
  constructor
  intro i x y w h
  unfold run language at h
  simp only [check_sem,Tm.eval,scons_zero,scons_succ] at h
  exact sound h

end MetaGrowth.Hardy.PA.History
