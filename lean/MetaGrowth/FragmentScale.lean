import MetaGrowth.Fragments
import MetaGrowth.DagBounded

/-! Two independent parameters for the target F_{ω_k}(n).
On the strip j ≤ n ≤ 2^(j+1) the cost scale for k=j+1 is j,
provided induction up to a constant times j is available. -/
namespace MetaGrowth.Hardy.PA.Fragment
open Fm Quadratic Build CE

def Large (k n : ℕ) (δ : Fm) :=
  ∀ m, sat δ (scons m (fun _ => 0)) → F (tower k) n ≤ m

theorem diagonal_le {j n : ℕ} (h : j ≤ n) : Fe0 j ≤ F (tower (j+1)) n := by
  rw [Fe0,F_eq_H,F_eq_H]
  exact (H_strictMono _).monotone h

theorem below_next {j n : ℕ} (hj : 1 ≤ j) (hn : n ≤ 2^(j+1)) :
    F (tower (j+1)) n < Fe0 (j+1) := by
  rw [Fe0,F_eq_H,F_eq_H]
  change H (tower (j+2)) n < H (tower (j+3)) (j+1)
  have hw : Reach (j+1) W2 (tower 2) :=
    reach_opow (fin_reach _ (by omega) _ (by simp [tower,opow,IsFin,one,zero]))
  have hm : n < H (tower (j+2)) (j+1) := by
    have u := H_reach (hw.trans (reach_tower_le _ (show 2 ≤ j+2 by omega)))
    have v := H_W2 (j+1)
    have w := Nat.le_mul_of_pos_right (2^(j+1+1)) (show 1 ≤ j+1+1 by omega)
    rw [pow_succ 2 (j+1)] at v w
    have := Nat.one_le_two_pow (n := j)
    omega
  refine lt_of_lt_of_le (H_strictMono _ hm) ?_
  rw [← H_add]
  exact H_reach (reach_double (by omega) (j+1))

def treeCosts (l k n : ℕ) : Set ℕ := {c | ∃ (δ : Fm) (p : Proof (ax l)),
    Dag.Eligible δ (forget p) ∧ p.len = c ∧ Large k n δ}

def graphCosts (l k n : ℕ) : Set ℕ := {c | ∃ (δ : Fm) (p : Proof (ax l)) (s : List Dag.Node),
    Dag.Eligible δ (forget p) ∧ Dag.Covers s (forget p) ∧
    Dag.structural s (forget p) = c ∧ Large k n δ}

theorem tree_lower {c l j n : ℕ} (hj : 32 ≤ j) (hn : j ≤ n)
    (e : c ∈ treeCosts l (j+1) n) : j*j < 128*c := by
  obtain ⟨δ,p,⟨hb,_,hp,he⟩,rfl,h⟩ := e
  by_contra! bad
  obtain ⟨m,u,w⟩ := quadratic_lower (forget p) δ hb hp he j hj bad
  exact u.not_ge ((diagonal_le hn).trans (h m w))

theorem graph_lower {c l j n : ℕ} (hn : j ≤ n) (e : c ∈ graphCosts l (j+1) n) :
    j < 2*c+4 := by
  obtain ⟨δ,p,s,⟨hb,_,hp,he⟩,hs,rfl,h⟩ := e
  have := Dag.linear_lower hs δ hb hp he j (fun z hz => (diagonal_le hn).trans (h z hz))
  have := Dag.cost_le s (forget p)
  omega

/-- Uniform bound without any relation between k and n. -/
theorem tree_tradeoff {c l k n : ℕ} (hn : 2 ≤ n) (e : c ∈ treeCosts l k n) :
    (k-1)*(k-1) ≤ 32*c+168 ∨ 2^(n+1) ≤ 8*c+12 := by
  obtain ⟨δ,q,⟨hb,_,hp,he⟩,rfl,h⟩ := e
  by_contra! bad
  let p := forget q
  change 0 < p.L at hp
  let r := k-2
  have hr : 32*p.len+168 < (r+1)*(r+1) := by
    have hk : 2 ≤ k := by
      by_contra! v
      rw [show k-1 = 0 by omega] at bad
      simp at bad
    rw [show r+1 = k-1 by unfold r; omega]
    exact bad.1
  have v := vis p (p.L-1) (by omega)
  rw [he] at v
  obtain ⟨w,u,z⟩ := end_ok _ δ v hb
  have d := embed_of_rank PAax_ok (trimmed p) (len_trim p)
    (r := r) (fun i _ ρ => (tr_rank _ _).mono (trim_rank p r hr i)) (p.L-1)
    (show p.L-1 < p.L by omega) (2*(4*p.len)+12) le_rfl (fun _ => 0) (fun _ => Nat.zero_le _)
  change Der _ _ _ {tr (trim (depths p) (p.line (p.L-1))) _} at d
  rw [he,w,show p.L-1+1 = p.L by omega] at d
  have hk : r+2 ≤ k := by
    by_contra! small
    have e : k-1 = 0 := by unfold r at small; omega
    rw [e] at bad
    simp at bad
  have hz : 2*(4*p.len)+12 < 2^(n+1) := by
    have b : 8*p.len+12 < 2^(n+1) := bad.2
    omega
  obtain ⟨m,a,b⟩ := extract_at u hn (by have := L_le_len p; omega) hk hz d
  exact a.not_ge (h m ((z _).mp b))

end MetaGrowth.Hardy.PA.Fragment
