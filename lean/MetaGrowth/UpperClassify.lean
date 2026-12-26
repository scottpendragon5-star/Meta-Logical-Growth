import MetaGrowth.UpperRouteModel

/-!
# Standard-model verification of the classification premise

The only computation used to produce a lower edge is a single
fundamental step. This does not use totality of the Hardy hierarchy.
-/
namespace MetaGrowth.Hardy.PA.Upper.Routes.Standard
open Build Fm Compact Peak Segments History
open Base

theorem den_of_dom {a : ℕ} (ha : Dom a) : ∃ α, Den a α := by
  rcases (domain_iff a).mp ha with rfl|rfl|⟨i,rfl⟩|h
  · exact ⟨_,.nil⟩
  · exact ⟨_,tower_code 0⟩
  · exact ⟨_,tower_code i⟩
  obtain ⟨s,k,closed⟩ := (domain_sem a).mp h
  clear h ha
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hz : a = 0
    · subst a; exact ⟨_,tower_code 0⟩
    rcases closed a k with rfl|⟨e,b,hn,he,hb⟩
    · exact ⟨_,.nil⟩
    have sm : e < a ∧ b < a := by
      rcases hn with h|h|h
      · omega
      · omega
      · unfold key at h
        have hsq : e+b ≤ (e+b)*(e+b) := by
          by_cases hz' : e+b = 0
          · simp [hz']
          · simpa using Nat.mul_le_mul (show 1 ≤ e+b by omega) (le_refl (e+b))
        omega
    obtain ⟨β,de⟩ := ih e sm.1 he
    obtain ⟨⟨r⟩,db⟩ := ih b sm.2 hb
    exact ⟨_,.cell hn de db⟩

theorem step_iff (a x y : ℕ) :
    read3 limitStep a x y ↔
    ∃ B d w e t, a < B ∧ x < B ∧ y < B ∧ t < B ∧ e < B ∧
      node a e t ∧ e ≠ 1 ∧ row d w 1 a x y 0 ∧
      copies B d w ∧ steps B d w ∧ runs B d w := by
  simp only [read3,limitStep,inside,List.foldr,box,sat_exs,sat_conj,node_sem,row_sem,
    copies_sem,steps_sem,runs_sem,sat,Tm.eval,v,scons_zero,scons_succ]

theorem limit_witness {a e b : ℕ} {α : CE} (da : Den a α) (hn : node a e b)
    (he : e ≠ 1) (x : ℕ) : ∃ y, Below y a ∧ read3 limitStep a x y := by
  obtain ⟨y,_,pred⟩ := build_pred da x (bounds hn).1
  obtain ⟨B,d,w,hm,_,_,hr,hc,hs,hg⟩ := pack_fact pred (a+e+b+x+y)
  have lo := step_below hc hs (a := a) (x := x) (y := y)
    (by omega) (by omega) (by omega) da hr
  exact ⟨y,lo,(step_iff _ _ _).mpr
    ⟨B,d,w,e,b,by omega,by omega,by omega,by omega,by omega,hn,he,hr,hc,hs,hg⟩⟩

theorem classify (a : ℕ) (ha : Dom a) :
    a = 1 ∨ (∃ t, node a 1 t ∧ Below t a) ∨
      ∀ x, ∃ y, Below y a ∧ read3 limitStep a x y := by
  obtain ⟨α,d⟩ := den_of_dom ha
  cases d with
  | nil => exact .inl rfl
  | @cell a e b β r hn de db =>
    by_cases he : e = 1
    · subst e
      exact .inr (.inl ⟨b,hn,below_of_good (tail_good hn (dom_den db))⟩)
    · exact .inr (.inr (limit_witness (.cell hn de db) hn he))

/-- Truth of the actual syntax of the first local obligation.
This result does not inhabit PAProves. -/
theorem splitCases_sat (ρ : ℕ → ℕ) :
    sat ((splitCases (lang records)).val p₀) ρ := by
  have hn (a b : ℕ) : read3 records.node a 1 b ↔ node a 1 b := by
    change sat (nodeFm _ _ _) _ ↔ _
    rw [node_sem]; rfl
  simp only [splitCases,successor,limit,stepAt,succAt,sat_both,sat_either,sat_some,
    Form.arr,Form.univ,D,E,L,fixed,sat_plug,hn,sat,Tm.eval,v,scons_zero,scons_succ]
  exact classify (ρ 0)

end MetaGrowth.Hardy.PA.Upper.Routes.Standard
