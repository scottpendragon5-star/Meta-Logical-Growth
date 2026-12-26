import MetaGrowth.DagSeed

/-!
# Hilbert scripts with shared syntax

The initial and final scripts use their ordinary tree bounds. The three
repeated scripts use uniform residual bounds against the same fixed bank.
Every emitted line still pays for a root even when its formula is cached.
-/
namespace MetaGrowth.Hardy.PA.Dag
open Node Fm Build Upper

theorem charge_push (s : List Node) (p : Book) (a : Fm) (h : Build.Ready p a) :
    charge s (push p a h) = charge s p + (fcst s a + 1) := by
  simp only [charge,push,Finset.sum_range_succ,ite_eq_right (Nat.lt_irrefl _)]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.mp hi)]

theorem end_at (s : List Node) {p : Book} {a : Fm} (h : Seen p a) :
    ∃ q : Book, 0 < q.L ∧ q.line (q.L-1) = a ∧ charge s q ≤ charge s p := by
  obtain ⟨j,hj,rfl⟩ := h
  refine ⟨⟨j+1,p.line,fun i hi => p.valid i (by omega)⟩, Nat.succ_pos _, rfl, ?_⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

variable {X : Type} [Sharing X] {w b : X → ℕ} {Γ : X → Fm → Prop} {a : X → Fm}
  {R : Domain X}

def Bound (w b : X → ℕ) (R : Domain X) :=
  ∀ f : X → Fm, Linear w f →
    ∃ c : ℕ, ∀ x s, R x s → fcst s (f x) + 1 ≤ c * b x

/-- The compiler appends lines without changing earlier indices. -/
structure Extends (p q : Book) : Prop where
  len : p.L ≤ q.L
  old : ∀ i < p.L, q.line i = p.line i

theorem Extends.refl (p : Book) : Extends p p := ⟨le_rfl,fun _ _ => rfl⟩

theorem Extends.trans {p q r : Book} (a : Extends p q) (b : Extends q r) : Extends p r :=
  ⟨a.len.trans b.len,fun i hi => (b.old i (hi.trans_le a.len)).trans (a.old i hi)⟩

theorem extends_push (p : Book) (a : Fm) (h : Build.Ready p a) :
    Extends p (push p a h) := ⟨Nat.le_succ _,fun _ e => ite_eq_left e⟩

def Run (b : X → ℕ) (R : Domain X) (Γ : X → Fm → Prop) (a : X → Fm) :=
  ∃ c : ℕ, ∀ x s, R x s → ∀ p : Book, (∀ ⦃u⦄, Γ x u → Seen p u) →
    ∃ q : Book, Keeps p q ∧ Seen q (a x) ∧ charge s q ≤ charge s p + c * b x ∧ Extends p q

private theorem emit (u : Bound w b R) (hl : Linear w a)
    (h : ∃ c : ℕ, ∀ x s, R x s → ∀ p : Book, (∀ ⦃z⦄, Γ x z → Seen p z) →
      ∃ q : Book, Keeps p q ∧ Build.Ready q (a x) ∧ charge s q ≤ charge s p + c * b x ∧ Extends p q) :
    Run b R Γ a := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := u _ hl
  refine ⟨c+d, fun x s r p hp => ?_⟩
  obtain ⟨q,hq,hr,he,ex⟩ := hc x s r p hp
  refine ⟨push q _ hr, fun _ h => push_keeps _ _ _ (hq h), push_seen _ _ _, ?_,ex.trans (extends_push _ _ _)⟩
  rw [charge_push,Nat.add_mul]
  have := hd x s r
  omega

theorem run (u : Bound w b R) (t : Script w Γ a) : Run b R Γ a := by
  induction t with
  | ref h => exact ⟨0,fun x _ _ p hp => ⟨p,fun _ h => h,hp (h x),by simp,.refl _⟩⟩
  | pa hl h => exact emit u hl ⟨0,fun x _ _ p _ => ⟨p,fun _ h => h,.pa (h x),by simp,.refl _⟩⟩
  | logic hl h => exact emit u hl ⟨0,fun x _ _ p _ => ⟨p,fun _ h => h,.logic (h x),by simp,.refl _⟩⟩
  | gen _ hl ih =>
    obtain ⟨c,hc⟩ := ih
    refine emit u hl ⟨c,fun x s r p hp => ?_⟩
    obtain ⟨q,hq,ha,he,ex⟩ := hc x s r p hp
    exact ⟨q,hq,.gen ha,he,ex⟩
  | mp _ _ hl ih₁ ih₂ =>
    obtain ⟨c,hc⟩ := ih₁
    obtain ⟨d,hd⟩ := ih₂
    refine emit u hl ⟨c+d,fun x s r p hp => ?_⟩
    obtain ⟨q,hq,ha,he,ex⟩ := hc x s r p hp
    obtain ⟨z,hz,hi,hf,ez⟩ := hd x s r q (fun _ h => hq (hp h))
    refine ⟨z,fun _ h => hz (hq h),.mp (hz ha) hi,?_,ex.trans ez⟩
    rw [Nat.add_mul]; omega

theorem run_once (t : Script w Γ a) : Run w (fun _ _ => True) Γ a := by
  refine run ?_ t
  intro f hf
  obtain ⟨c,hc⟩ := hf.1
  exact ⟨c,fun x s _ => (Nat.succ_le_succ (tree_formula s _)).trans (hc x)⟩

theorem run_shared (h : Sharing.good R) (t : Script w Γ a) :
    Run (fun _ => 1) R Γ a := by
  refine run ?_ t
  intro f hf
  obtain ⟨c,hc⟩ := hf.2 R h Tm.var
  refine ⟨c+1,fun x s r => ?_⟩
  have hh := hc x s r
  dsimp only at hh
  rw [identity_sub] at hh
  simpa using Nat.succ_le_succ hh

theorem round_trip {l : Language} (t : Templates l) :
    ∃ c : ℕ, ∀ N s, Bank l N s → ∀ k i, k+i ≤ N →
      ∀ p : Book, Seen p (state l (predAt l k)) →
        ∃ q : Book, Keeps p q ∧ Seen q (down l (predAt l k) i) ∧
          charge s q ≤ charge s p + (2*i+1)*c := by
  obtain ⟨u,up⟩ := run_shared (level_good l) t.rise
  obtain ⟨v,peak⟩ := run_shared (level_good l) t.peak
  obtain ⟨w,fall⟩ := run_shared (pair_good l) t.fall
  refine ⟨u+v+w,fun N s hs k i => ?_⟩
  induction i generalizing k with
  | zero =>
    intro hk p hp
    obtain ⟨q,hq,hd,he,_⟩ := peak (predAt l k) s (hs.level k hk) p (fun _ e => e.symm ▸ hp)
    simp only [Nat.mul_one] at he
    exact ⟨q,hq,hd,by simp; omega⟩
  | succ i ih =>
    intro hk p hp
    have ha := hs.level k (by omega)
    obtain ⟨q,hq,hsq,he,_⟩ := up (predAt l k) s ha p (fun _ e => e.symm ▸ hp)
    obtain ⟨r,hr,hd,hf⟩ := ih (k+1) (by omega) q hsq
    obtain ⟨z,hz,hd',hg,_⟩ := fall (predAt l k,i) s ⟨ha,(hs.2 i (by omega)).2⟩ r (by
      intro a h
      rcases h with rfl|rfl
      · exact hr (hq hp)
      · exact hd)
    simp only [Nat.mul_one] at he hg
    refine ⟨z,fun _ h => hz (hr (hq h)),hd',?_⟩
    rw [show 2*(i+1)+1 = (2*i+1)+2 by omega,Nat.add_mul]
    omega

theorem build_table {l : Language} (t : Templates l) :
    ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ (s : List Node) (p : Book), Covers s p ∧
      0 < p.L ∧ p.line (p.L-1) = exs (output l n) ∧ structural s p ≤ A*n := by
  obtain ⟨d,bank⟩ := seed l
  obtain ⟨a,init⟩ := run_once t.initial
  obtain ⟨c,trip⟩ := round_trip t
  obtain ⟨b,packing⟩ := run_once (pack l)
  refine ⟨3*d + 2*(a+5*c+2*b),fun n hn => ?_⟩
  obtain ⟨s,hs,es⟩ := bank (n+1)
  obtain ⟨p,_,hi,hp,_⟩ := init () s trivial empty (fun _ h => False.elim h)
  have ep : charge s p ≤ a := by simpa [charge,empty] using hp
  obtain ⟨q,_,hd,hq⟩ := trip (n+1) s hs 0 (n+1) (by omega) p hi
  obtain ⟨r,_,hf,hr,_⟩ := packing n s trivial q (fun _ h => by rw [h]; exact hd)
  change charge s r ≤ charge s q + b * (n+1) at hr
  obtain ⟨z,hz,hl,he⟩ := end_at s hf
  obtain ⟨u,hu,eu⟩ := materialize hs.1 z
  refine ⟨u,z,hu,hz,hl,?_⟩
  have h1 := Nat.mul_le_mul_left d (show n+1+1 ≤ 3*n by omega)
  have h2 := Nat.mul_le_mul_right c (show 2*(n+1)+1 ≤ 5*n by omega)
  have h3 := Nat.mul_le_mul_left b (show n+1 ≤ 2*n by omega)
  have h4 := Nat.le_mul_of_pos_right a hn
  calc
    structural u z ≤ d*(3*n) + 2*(a*n + 5*n*c + b*(2*n)) := by omega
    _ = _ := by ring

end MetaGrowth.Hardy.PA.Dag
