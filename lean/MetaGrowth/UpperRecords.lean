import MetaGrowth.UpperRouteCover

/-!
# Instantiating the guards by finite divisibility tables

The same pairing and row formulas as for the Hardy checker are used.
Each table includes a cutoff on the row index, so the encoding theorem
controls every queried record. The two stage tags share a table.
-/
namespace MetaGrowth.Hardy.PA.Upper.Routes
open Build Fm Compact Peak Segments History

def entry (s x i j : ℕ) : Prop :=
  ∃ N d w, s = key N (key d w) ∧ index 1 x i j 0 < N ∧ row d w 1 x i j 0

def entryFm (j : Tm) : Fm :=
  let idx := Tm.add (keyFm .one (keyFm (v 3) (keyFm (v 4) (keyFm j .zero)))) .one
  exs (exs (exs (conj (eq (v 5) (keyFm (v 2) (keyFm (v 1) (v 0))))
    (conj (lt idx (v 2)) (rowFm (v 1) (v 0) .one (v 3) (v 4) j .zero)))))

theorem entry_sem (j : Tm) (k : ℕ) (h : ∀ ρ, j.eval ρ = k) (x i s : ℕ) :
    read3 (entryFm j) x i s ↔ entry s x i k := by
  simp only [read3,entryFm,entry,index,sat_exs,sat_conj,row_sem,sat,key_sem,h,
    Tm.eval,v,scons_zero,scons_succ]

theorem exact_table (S : Finset Fact) :
    ∃ s, ∀ x i j, entry s x i j ↔ Fact.pred x i j ∈ S := by
  let N := S.sup Fact.idx + 1
  obtain ⟨d,w,_,_,yes,no⟩ := encode S N 0
  refine ⟨key N (key d w),fun x i j => ?_⟩
  constructor
  · rintro ⟨m,d',w',h,lt,r⟩
    obtain ⟨rfl,h'⟩ := key_inj h
    obtain ⟨rfl,rfl⟩ := key_inj h'
    exact no (.pred x i j) lt.le r
  · intro h
    exact ⟨N,d,w,rfl,Nat.lt_succ_of_le (Finset.le_sup (f := Fact.idx) h),yes _ h⟩

def item (x s : ℕ) := plug (entryFm .zero) (v x) .zero (v s)
def domainFm := exs (conj (item 1 0) (all (imp (item 0 1)
  (disj (eq (v 0) .one) (exs (exs (conj (nodeFm (v 2) (v 1) (v 0))
    (conj (item 1 3) (item 0 3)))))))))

def records : Tables where
  domain := domainFm
  node := nodeFm (v 0) (v 1) (v 2)
  edge := entryFm .zero
  cut := entryFm .zero
  point := entryFm .one

def ClosedSet (S : ℕ → Prop) : Prop :=
  ∀ c, S c → c = 1 ∨ ∃ e b, node c e b ∧ S e ∧ S b

theorem domain_sem (a : ℕ) :
    read3 domainFm a 0 0 ↔ ∃ s, entry s a 0 0 ∧ ClosedSet (fun c => entry s c 0 0) := by
  have h := entry_sem .zero 0 (fun _ => rfl)
  unfold read3 domainFm ClosedSet
  simp only [item,sat_exs,sat_conj,sat_disj,sat_plug,h,node_sem,sat,Tm.eval,v,
    scons_zero,scons_succ]

theorem finite_domain {a : ℕ} {α : CE} (d : Den a α) :
    ∃ S : Finset Fact, Fact.pred a 0 0 ∈ S ∧ ClosedSet (fun x => Fact.pred x 0 0 ∈ S) := by
  induction d with
  | nil =>
    refine ⟨{.pred 1 0 0},by simp,?_⟩
    intro c h; exact .inl (by simpa using h)
  | @cell c e b _ _ hn _ _ he hb =>
    obtain ⟨U,ue,hu⟩ := he
    obtain ⟨V,vb,hv⟩ := hb
    refine ⟨insert (.pred c 0 0) (U ∪ V), by simp, ?_⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_union,Fact.pred.injEq] at hx ⊢
    rcases hx with ⟨rfl,_,_⟩|h|h
    · exact .inr ⟨e,b,hn,.inr (.inl ue),.inr (.inr vb)⟩
    · rcases hu x h with k|⟨f,g,k,p,q⟩
      · exact .inl k
      · exact .inr ⟨f,g,k,.inr (.inl p),.inr (.inl q)⟩
    · rcases hv x h with k|⟨f,g,k,p,q⟩
      · exact .inl k
      · exact .inr ⟨f,g,k,.inr (.inr p),.inr (.inr q)⟩

theorem domain_of_den {a : ℕ} {α : CE} (d : Den a α) : read3 domainFm a 0 0 := by
  obtain ⟨S,h,k⟩ := finite_domain d
  obtain ⟨s,hs⟩ := exact_table S
  apply (domain_sem a).mpr
  exact ⟨s,(hs _ _ _).mpr h,by simpa only [ClosedSet,hs] using k⟩

theorem coverage_records : PAProves (coverage (lang records) (stages records)) :=
  coverage_pa records

end MetaGrowth.Hardy.PA.Upper.Routes
