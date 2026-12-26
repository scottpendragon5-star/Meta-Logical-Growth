import MetaGrowth.HistoryBuild

/-! Every standard computation has a bounded certificate. -/
namespace MetaGrowth.Hardy.PA.History
open CE Upper

private theorem key_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    key a b ≤ key c d :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add ha hb) (Nat.add_le_add ha hb)) ha

private theorem index_bound {b k a x y z : ℕ} (hk : k ≤ 2) (ha : a ≤ b)
    (hx : x ≤ b) (hy : y ≤ b) (hz : z ≤ b) :
    index k a x y z ≤ index 2 b b b b :=
  Nat.succ_le_succ (key_mono hk (key_mono ha (key_mono hx (key_mono hy hz))))

/-- Pack any finite certificate, allowing the caller to choose a
strict lower bound on the box size for external operands. -/
theorem pack_fact {f : Fact} (h : Can f) (m : ℕ) :
    ∃ b d w, m < b ∧ b < w ∧ d < w ∧ recorded d w f ∧
      copies b d w ∧ steps b d w ∧ runs b d w := by
  obtain ⟨s,n,hroot,hs⟩ := h
  let b := n+m+1
  obtain ⟨d,w,hb,hd,hr,he⟩ := encode s (index 2 b b b b) b
  have good (f : Fact) (hi : f.idx ≤ index 2 b b b b) (h : recorded d w f) :
      justified b d w f := hs b (by unfold b; omega) d w hr f (he f hi h)
  have hc : copies b d w := by
    intro e h1 j h2 t h3 v h4 r
    exact good (.copy e j t v) (index_bound le_rfl h1.le h2.le h3.le h4.le) r
  have hstep : steps b d w := by
    intro u h1 i h2 v h3 r
    exact good (.pred u i v) (index_bound (by decide) h1.le h2.le h3.le (Nat.zero_le _)) r
  have hrun : runs b d w := by
    intro u h1 i h2 v h3 r
    exact good (.eval u i v) (index_bound (by decide) h1.le h2.le h3.le (Nat.zero_le _)) r
  exact ⟨b,d,w,by unfold b; omega,hb,hd,hr _ hroot,hc,hstep,hrun⟩

theorem complete {a : ℕ} {α : CE} (ha : Den a α) (x : ℕ) :
    ∃ w, check a x (F α x) w := by
  let c := consCode a 1
  have hnode : node c a 1 := cons_node _ _
  have dc : Den c (opow α) := .cell hnode ha .nil
  rw [F_eq_H]
  let y := H (opow α) x
  obtain ⟨b,d,w,hm,hb,hd,hr,hc,hstep,hrun⟩ := pack_fact (build_eval dc x) (c+x+y)
  exact ⟨w,b,hb,d,hd,c,by omega,by omega,
    by change y < b; omega,hnode,hr,hc,hstep,hrun⟩

theorem graph_iff (i x y : ℕ) : (∃ w, check (i+i) x y w) ↔ y = F (tower i) x := by
  constructor
  · rintro ⟨w,h⟩
    exact sound h
  · rintro rfl
    exact complete (tower_code i) x

/-- The conclusion uses none of the three ordinal guard formulas. -/
def concrete : Language := language (.eq .zero .zero) (.eq .zero .zero) (.eq .zero .zero)

def delta (n : ℕ) := output concrete n

theorem sat_run (a x y w : ℕ) : run concrete a x y w ↔ check a x y w := by
  simp only [run,concrete,language,check_sem,Tm.eval,scons_zero,scons_succ]

theorem delta_iff (n z : ℕ) :
    Fm.sat (delta n) (scons z (fun _ => 0)) ↔
      ∃ y < z, ∃ w < z, check ((n+1)+(n+1)) n y w := by
  simp only [delta,output_iff,scons_zero,sat_run]

/-- Non-vacuity and the strict threshold, without any PA proof assumptions. -/
theorem witnesses (n : ℕ) :
    (∃ z, Fm.sat (delta n) (scons z (fun _ => 0))) ∧
    ∀ z, Fm.sat (delta n) (scons z (fun _ => 0)) → Fe0 n < z := by
  obtain ⟨w,hw⟩ := complete (tower_code (n+1)) n
  constructor
  · refine ⟨Fe0 n + w + 1,(delta_iff _ _).mpr ?_⟩
    exact ⟨Fe0 n,by omega,w,by omega,hw⟩
  · exact output_large (correct _ _ _) n

end MetaGrowth.Hardy.PA.History
