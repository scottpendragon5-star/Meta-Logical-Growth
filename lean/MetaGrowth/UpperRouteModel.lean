import MetaGrowth.UpperBaseCases

/-!
# Testing the route language in the standard model

These semantic lemmas are not used as PA proofs. They make it possible
to check the route construction against the concrete Hardy step rule.
-/
namespace MetaGrowth.Hardy.PA.Upper.Routes.Standard
open Build Fm Compact Peak Segments History

def Dom (a : ℕ) := read3 (lang records).domain a 0 0
def Below (y a : ℕ) := read3 (lang records).left y a 0
def Low (u y a : ℕ) :=
  a ≠ 1 ∧ (a = 0 → 1 = y) ∧ (a ≠ 0 → entry u y a 0)

def Path (u s y b a : ℕ) : Prop :=
  ((∀ c, entry s c 0 0 → c = b) ∧ (∀ z, ¬entry s z 0 1)) ∧
  (∀ i z, entry s z (i+1) 0 → ∃ e c, Low u e a ∧ entry s c i 0 ∧ node z e c) ∧
  (∀ i z, entry s z (i+1) 1 → ∃ e c, Low u e a ∧ entry s c i 0 ∧ Dom c ∧ c = z) ∧
  ∃ i, entry s y i 1

def Accept (u y n : ℕ) := ∀ a b, node n a b →
  (Dom b ∧ b = y) ∨ ∃ s, Path u s y b a

theorem domain_iff (a : ℕ) :
    Dom a ↔ a = 1 ∨ a = 0 ∨ (∃ i, a = i+i) ∨ read3 domainFm a 0 0 := by
  change sat (domainGuard (v 0) domainFm) _ ↔ _
  simp only [domainGuard,evenCode,sat_disj,sat_exs,sat,Tm.eval,v,scons_zero]
  rfl

theorem dom_den {a : ℕ} {α : CE} (d : Den a α) : Dom a :=
  (domain_iff a).mpr (.inr (.inr (.inr (domain_of_den d))))

theorem dom_sat (b : ℕ) (ρ : ℕ → ℕ) :
    sat ((domT records b).val p₀) ρ ↔ Dom (ρ b) := by
  simp only [domT,D,fixed,sat_plug,Tm.eval,v]; rfl

theorem link_sat (n a b : ℕ) (ρ : ℕ → ℕ) :
    sat ((link records n a b).val p₀) ρ ↔ node (ρ n) (ρ a) (ρ b) := by
  have hn (x y z : ℕ) : read3 records.node x y z ↔ node x y z := by
    change sat (nodeFm _ _ _) _ ↔ _
    rw [node_sem]; rfl
  change sat (conj _ (disj (conj _ (exs (conj _ _))) _)) _ ↔ _
  simp only [sat_conj,sat_disj,sat_exs,sat_plug,hn,E,Form.arr,fixed,sat,v,twice,after,Tm.eval,
    scons_zero,scons_succ]
  constructor
  · rintro ⟨_,⟨h,i,k,r⟩|h⟩
    · exact .inr (.inl ⟨⟨i+1,by omega,r⟩,by omega,h⟩)
    · exact h
  · exact fun h => ⟨fun e => by rcases h with h|h|h <;> omega,.inr h⟩

theorem sat_both (a b : Segments.F) (ρ : ℕ → ℕ) :
    sat ((a.both b).val p₀) ρ ↔ sat (a.val p₀) ρ ∧ sat (b.val p₀) ρ :=
  sat_conj _ _ _
theorem sat_either (a b : Segments.F) (ρ : ℕ → ℕ) :
    sat ((a.either b).val p₀) ρ ↔ sat (a.val p₀) ρ ∨ sat (b.val p₀) ρ :=
  sat_disj _ _ _
theorem sat_some (a : Segments.F) (ρ : ℕ → ℕ) :
    sat (a.someF.val p₀) ρ ↔ ∃ i, sat (a.val p₀) (scons i ρ) :=
  sat_exs _ _

theorem check_iff (u : ℕ) :
    read3 (checker records) u 0 0 ↔ ∀ y n, entry u y n 0 → Accept u y n := by
  have e : ∀ x i s, read3 records.edge x i s ↔ entry s x i 0 :=
    entry_sem .zero 0 (fun _ => rfl)
  have c : ∀ x i s, read3 records.cut x i s ↔ entry s x i 0 := e
  have p : ∀ x i s, read3 records.point x i s ↔ entry s x i 1 :=
    entry_sem .one 1 (fun _ => rfl)
  unfold read3 checker
  simp only [test,plan,route,moves,cause,moveTo,lower,seed,cut,point,lastPoint,
    sat_both,sat_either,sat_some,Form.arr,Form.not,Form.univ,link_sat,dom_sat,E,tag,C,
    fixed,sat_plug,e,c,p,sat,Tm.eval,v,scons_zero,scons_succ,Bool.false_eq_true,
    ↓reduceIte]
  unfold Accept Path Low
  exact ⟨fun h y n k a b => h y n a b k,fun h y n a b k => h y n k a b⟩

def Good (y n : ℕ) : Prop :=
  n ≠ 1 ∧ (n = 0 → 1 = y) ∧ ∃ S : Finset Fact, Fact.pred y n 0 ∈ S ∧
    ∀ u, (∀ z c, Fact.pred z c 0 ∈ S → entry u z c 0) →
      ∀ z c, Fact.pred z c 0 ∈ S → Accept u z c

theorem below_of_good {y n : ℕ} (h : Good y n) : Below y n := by
  obtain ⟨ne,eq0,S,root,ok⟩ := h
  obtain ⟨u,hu⟩ := exact_table S
  have k := ok u (fun z c => (hu z c 0).mpr)
  have accept := (check_iff u).mpr (fun z c r => k _ _ ((hu _ _ _).mp r))
  have rawOK : read3 (raw records) y n 0 := by
    have e : ∀ x i s, read3 records.edge x i s ↔ entry s x i 0 :=
      entry_sem .zero 0 (fun _ => rfl)
    unfold read3 raw certified
    simp only [sat_some,sat_both,valid,tag,fixed,sat_plug,e,Tm.eval,v,scons_zero,scons_succ]
    exact ⟨u,accept,(hu _ _ _).mpr root⟩
  change sat (leftGuard (v 0) (v 1) (raw records)) _
  simp only [leftGuard,sat_conj,sat,Tm.eval,v,scons_zero,scons_succ]
  exact ⟨ne,eq0,fun _ => rawOK⟩

theorem bounds {n a b : ℕ} (h : node n a b) :
    n ≠ 1 ∧ (n = 0 → a = 1 ∧ b = 1) := by
  rcases h with h|h|h <;> omega

theorem tail_good {n b : ℕ} (h : node n 1 b) (d : Dom b) : Good b n := by
  refine ⟨(bounds h).1,fun e => ((bounds h).2 e).2.symm,
    {.pred b n 0},by simp,?_⟩
  intro u _ z c k a t link
  simp only [Finset.mem_singleton,Fact.pred.injEq] at k
  obtain ⟨rfl,rfl,_⟩ := k
  obtain ⟨rfl,rfl⟩ := unique link h
  exact .inl ⟨d,rfl⟩

/-- A finite list of cuts with an explicit last position. -/
def Chain (e b y j : ℕ) : Prop :=
  ∃ S : Finset Fact, Fact.pred y j 0 ∈ S ∧
    (∀ z, Fact.pred z 0 0 ∈ S → z = b) ∧
    (∀ i z, Fact.pred z (i+1) 0 ∈ S → ∃ c, Fact.pred c i 0 ∈ S ∧ node z e c) ∧
    (∀ z i, Fact.pred z i 1 ∉ S)

theorem first (e b : ℕ) : Chain e b b 0 := by
  refine ⟨{.pred b 0 0},by simp,?_⟩; simp

theorem more {e b y j z : ℕ} (old : Chain e b y j) (h : node z e y) :
    Chain e b z (j+1) := by
  obtain ⟨S,endpt,ini,step,clean⟩ := old
  refine ⟨insert (.pred z (j+1) 0) S,by simp,?_,?_,?_⟩
  · simpa using ini
  · intro i x k
    simp only [Finset.mem_insert,Fact.pred.injEq,Nat.succ.injEq] at k
    rcases k with ⟨rfl,rfl,_⟩|k
    · exact ⟨y,Finset.mem_insert_of_mem endpt,h⟩
    obtain ⟨c,hc,g⟩ := step i x k
    exact ⟨c,Finset.mem_insert_of_mem hc,g⟩
  · simpa using clean

theorem follow {u e a b y j : ℕ} (lo : Low u e a) (ch : Chain e b y j) (d : Dom y) :
    ∃ s, Path u s y b a := by
  obtain ⟨S,endpt,ini,step,clean⟩ := ch
  obtain ⟨s,hs⟩ := exact_table (insert (.pred y (j+1) 1) S)
  refine ⟨s,?_⟩
  simp [Path,hs,clean]
  exact ⟨ini,fun i z k => ⟨e,lo,step i z k⟩,⟨⟨e,lo⟩,endpt,d⟩⟩

theorem cons_good {n a b e y j : ℕ} (h : node n a b) (g : Good e a)
    (ch : Chain e b y j) (d : Dom y) : Good y n := by
  obtain ⟨ne,h0,S,root,ok⟩ := g
  refine ⟨(bounds h).1,fun k => (ne ((bounds h).2 k).1).elim,
    insert (.pred y n 0) S,by simp,?_⟩
  intro u store z c k
  have old := fun x t f => store x t (Finset.mem_insert_of_mem f)
  simp only [Finset.mem_insert,Fact.pred.injEq] at k
  rcases k with ⟨rfl,rfl,_⟩|k
  · intro f t link
    obtain ⟨rfl,rfl⟩ := unique link h
    exact .inr (follow ⟨ne,h0,fun _ => old _ _ root⟩ ch d)
  · exact ok u old z c k

theorem copies_chain {B d w e j b y : ℕ} (hc : copies B d w)
    (he : e < B) (hj : j < B) (hb : b < B) (hy : y < B)
    (hr : row d w 2 e j b y) : Chain e b y j := by
  induction j generalizing y with
  | zero =>
    rcases hc _ he _ hj _ hb _ hy hr with ⟨_,rfl⟩|⟨k,_,_,_,e,_⟩
    · exact first _ _
    · omega
  | succ j ih =>
    rcases hc _ he _ hj _ hb _ hy hr with ⟨e,_⟩|⟨k,hk,c,hc,r,g,q⟩
    · omega
    obtain rfl : k = j := by omega
    exact more (ih hk hc q) g

/-- Every actual step row at a denoting input has a finite comparison
certificate, including the repeated-copy and nested-step branches. -/
theorem step_good {B d w a x y : ℕ} {α : CE} (hc : copies B d w) (hs : steps B d w)
    (ha : a < B) (hx : x < B) (hy : y < B) (da : Den a α)
    (hr : row d w 1 a x y 0) : Good y a := by
  induction da generalizing y with
  | nil =>
    obtain ⟨_,_,_,_,hn,_⟩ := hs _ ha _ hx _ hy hr
    exact (no_cell hn).elim
  | @cell a e b β r h de db ih _ =>
    have dy := dom_den (steps_sound hc hs ha hx hy (.cell h de db) hr)
    obtain ⟨f,hf,t,ht,hn,k⟩ := hs _ ha _ hx _ hy hr
    obtain ⟨rfl,rfl⟩ := unique hn h
    rcases k with ⟨rfl,rfl⟩|⟨s,hs',head,hx',copy⟩|⟨z,_,s,_,u,hu,_,_,step,cell⟩
    · exact tail_good h dy
    · obtain ⟨_,_,_,_,ds⟩ := split_cell de head
      exact cons_good h (tail_good head (dom_den ds))
        (copies_chain hc hs' hx' ht hy copy) dy
    · exact cons_good h (ih hf hu step) (more (first _ _) cell) dy

theorem step_below {B d w a x y : ℕ} {α : CE} (hc : copies B d w) (hs : steps B d w)
    (ha : a < B) (hx : x < B) (hy : y < B) (da : Den a α)
    (hr : row d w 1 a x y 0) : Below y a :=
  below_of_good (step_good hc hs ha hx hy da hr)

end MetaGrowth.Hardy.PA.Upper.Routes.Standard
