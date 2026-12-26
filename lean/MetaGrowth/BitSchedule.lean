import MetaGrowth.BitTable

/-!
# A physical schedule for the actual PA lines

A block of C lines per script invocation gives a simple clock. Short
invocations are completed by equality reflexivity. Truncate at the desired
conclusion. The clock folds back at the peak, bringing ascent and descent
together without reordering any Hilbert inference.
-/
namespace MetaGrowth.Hardy.PA.Dag.Bits
open Node Build Upper Fm Finset
noncomputable section

def level (n r : ℕ) := min r (2*n+4-r)
def cache (l : Language) (n k : ℕ) :=
  [formula (predAt l (k-2)).val,term (num (n-(k-1)))]

structure Clock (l : Language) (n C r : ℕ) (p : Book) : Prop where
  len : p.L = r*C
  localCost : ∀ j < p.L, fcst (cache l n (level n (j/C))) (p.line j) ≤ C

variable {l : Language} {p q : Book} {n C r : ℕ}

private theorem delta {s : List Node} (h : Extends p q)
    (he : charge s q ≤ charge s p + C) :
    q.L ≤ p.L+C ∧ ∀ j, p.L ≤ j → j < q.L → fcst s (q.line j) ≤ C := by
  let f := fun i => fcst s (q.line i) + 1
  have e : (∑ i ∈ range p.L, f i) = charge s p :=
    sum_congr rfl fun i hi => by unfold f; rw [h.old _ (mem_range.mp hi)]
  have a : (∑ i ∈ range (q.L-p.L), f (p.L+i)) ≤ C := by
    have v := sum_range_add f p.L (q.L-p.L)
    rw [e,Nat.add_sub_of_le h.len] at v
    change (∑ i ∈ range q.L, f i) ≤ _ at he
    omega
  constructor
  · have b : q.L-p.L ≤ ∑ i ∈ range (q.L-p.L), f (p.L+i) := by
      simpa using (sum_le_sum (s := range (q.L-p.L)) (f := fun _ => 1)
        (g := fun i => f (p.L+i)) (fun _ _ => Nat.succ_pos _))
    omega
  · intro j hj hq
    have u := (single_le_sum (f := fun i => f (p.L+i)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show j-p.L < q.L-p.L by omega))).trans a
    rw [Nat.add_sub_of_le hj] at u
    unfold f at u
    omega

private theorem pad (p : Book) (k : ℕ) :
    ∃ q : Book, Extends p q ∧ q.L = p.L+k ∧ ∀ j, p.L ≤ j → j < q.L → q.line j = test := by
  induction k with
  | zero => exact ⟨p,.refl _,rfl,by intros; omega⟩
  | succ k ih =>
    obtain ⟨q,e,a,h⟩ := ih
    refine ⟨push q test (.logic (.e1 _)),e.trans (extends_push _ _ _),by simp [push,a,Nat.add_assoc],?_⟩
    intro j hj _
    simp only [push]
    split
    · exact h j hj (by assumption)
    · rfl

theorem keep {p q : Book} (h : Extends p q) : Keeps p q := by
  rintro a ⟨i,hi,rfl⟩
  exact ⟨i,hi.trans_le h.len,h.old _ hi⟩

theorem Clock.advance (hp : Clock l n C r p) (hC : 3 ≤ C) {a : Fm}
    {s : List Node} (hs : s = cache l n (level n r))
    (run : ∃ q : Book, Keeps p q ∧ Seen q a ∧ charge s q ≤ charge s p + C ∧ Extends p q) :
    ∃ z : Book, Clock l n C (r+1) z ∧ Keeps p z ∧ Seen z a := by
  obtain ⟨q,_,ha,he,eq⟩ := run
  obtain ⟨u,v⟩ := delta eq he
  obtain ⟨z,ez,w,f⟩ := pad q (p.L+C-q.L)
  have e := eq.trans ez
  refine ⟨z,⟨by rw [Nat.succ_mul,← hp.len]; omega,?_⟩,keep e,keep ez ha⟩
  intro j hj
  by_cases a : j < p.L
  · rw [e.old j a]; exact hp.localCost j a
  have b : j/C = r := Nat.div_eq_of_lt_le (by rw [← hp.len]; omega)
    (by rw [Nat.succ_mul,← hp.len]; omega)
  rw [b,← hs]
  by_cases c : j < q.L
  · rw [ez.old j c]; exact v j (by omega) c
  rw [f j (by omega) hj]
  exact (tree_formula _ _).trans (show 3 ≤ C from hC)

def EndCache : Domain ℕ := fun n s => term (num n) ∈ s

theorem end_good : Sharing.good EndCache :=
  show BT EndCache num from ⟨0,fun _ _ h => (term_hit h).le⟩

theorem schedule (t : Templates l) :
    ∃ C : ℕ, 3 ≤ C ∧ ∀ n : ℕ, ∃ p : Book, 0 < p.L ∧
      p.line (p.L-1) = exs (output l n) ∧ p.L ≤ (2*n+5)*C ∧
      ∀ j < p.L, fcst (cache l n (level n (j/C))) (p.line j) ≤ C := by
  obtain ⟨a,init⟩ := run_once t.initial
  obtain ⟨u,up⟩ := run_shared (level_good l) t.rise
  obtain ⟨v,peak⟩ := run_shared (level_good l) t.peak
  obtain ⟨w,fall⟩ := run_shared (pair_good l) t.fall
  obtain ⟨d,packEnd⟩ := run_shared end_good (pack l)
  let C := a+u+v+w+d+3
  have hc : 3 ≤ C := by unfold C; omega
  refine ⟨C,hc,fun n => ?_⟩
  have entry (k : ℕ) : AtLevel l (predAt l k) (cache l n (k+1)) := by
    cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨predAt l k,rfl,List.mem_cons_self⟩
  have trip (i k : ℕ) (h : k+i = n+1) (p : Book) (hp : Clock l n C (k+1) p)
      (start : Seen p (state l (predAt l k))) :
      ∃ q : Book, Clock l n C (2*n+4-k) q ∧ Keeps p q ∧ Seen q (down l (predAt l k) i) := by
    induction i generalizing k p with
    | zero =>
      have a1 : 2*n+4-k = k+1+1 := by omega
      rw [a1]
      apply hp.advance hc (s := cache l n (k+1)) (by rw [show level n (k+1) = k+1 by unfold level; omega])
      obtain ⟨q,b,c,e,f⟩ := peak _ _ (entry k) p (fun _ g => g.symm ▸ start)
      exact ⟨q,b,c,by rw [Nat.mul_one] at e; unfold C; omega,f⟩
    | succ i ih =>
      obtain ⟨q,b,c,st⟩ := hp.advance hc (a := state l (next l (predAt l k)))
        (s := cache l n (k+1)) (by rw [show level n (k+1) = k+1 by unfold level; omega]) (by
          obtain ⟨q,b,c,e,f⟩ := up _ _ (entry k) p (fun _ g => g.symm ▸ start)
          exact ⟨q,b,c,by rw [Nat.mul_one] at e; unfold C; omega,f⟩)
      obtain ⟨z,g,m,ds⟩ := ih (k+1) (by omega) q b st
      have pair : AtPair l (predAt l k,i) (cache l n (k+1)) :=
        ⟨entry k,by simp [cache,show n-k = i by omega]⟩
      obtain ⟨y,r,s,e,f⟩ := fall _ _ pair z (by
        intro x hx
        rcases hx with rfl|rfl
        · exact m (c start)
        · exact ds)
      obtain ⟨o,b',c',t'⟩ := g.advance hc (a := down l (predAt l k) (i+1))
        (s := cache l n (k+1)) (by rw [show level n (2*n+4-(k+1)) = k+1 by unfold level; omega])
        ⟨y,r,s,by rw [Nat.mul_one] at e; unfold C; omega,f⟩
      rw [show 2*n+4-(k+1)+1 = 2*n+4-k by omega] at b'
      exact ⟨o,b',fun _ x => c' (m (c x)),t'⟩
  have start : Clock l n C 0 Build.empty := ⟨by simp [Build.empty],by simp [Build.empty]⟩
  obtain ⟨p,hp,_,st⟩ := start.advance hc (a := state l (origin l)) rfl (by
    obtain ⟨p,b,c,e,f⟩ := init () (cache l n (level n 0)) trivial Build.empty (fun _ g => False.elim g)
    exact ⟨p,b,c,by rw [Nat.mul_one] at e; unfold C; omega,f⟩)
  obtain ⟨q,hq,_,ds⟩ := trip (n+1) 0 (by omega) p hp st
  have ec : EndCache n (cache l n (level n (2*n+4-0))) := by simp [EndCache,cache,level]
  obtain ⟨z,hz,_,⟨j,hj,ej⟩⟩ := hq.advance hc (a := exs (output l n)) rfl (by
    obtain ⟨z,b,c,e,f⟩ := packEnd _ _ ec q (fun _ g => by rw [g]; exact ds)
    exact ⟨z,b,c,by rw [Nat.mul_one] at e; unfold C; omega,f⟩)
  refine ⟨⟨j+1,z.line,fun i hi => z.valid i (by omega)⟩,Nat.succ_pos _,ej,?_,?_⟩
  · exact hj.trans_le hz.len.le
  · exact fun i hi => hz.localCost i (lt_of_lt_of_le hi hj)

end
end MetaGrowth.Hardy.PA.Dag.Bits
