import MetaGrowth.UpperBaseCases

/-! # Countertheories for the exact PA Hilbert system -/
namespace MetaGrowth.Hardy.PA.Henkin
open Build Fm Compact Quadratic Upper Upper.Peak Upper.Routes

private def codeT : Tm → ℕ
  | .var n => Nat.pair 0 n
  | .zero => Nat.pair 1 0
  | .one => Nat.pair 2 0
  | .add s t => Nat.pair 3 (Nat.pair (codeT s) (codeT t))
  | .mul s t => Nat.pair 4 (Nat.pair (codeT s) (codeT t))

private def code : Fm → ℕ
  | eq s t => Nat.pair 0 (Nat.pair (codeT s) (codeT t))
  | lt s t => Nat.pair 1 (Nat.pair (codeT s) (codeT t))
  | neg a => Nat.pair 2 (code a)
  | imp a b => Nat.pair 3 (Nat.pair (code a) (code b))
  | all a => Nat.pair 4 (code a)
  | ball t a => Nat.pair 5 (Nat.pair (codeT t) (code a))

private theorem codeT_eq (a b : Tm) : codeT a = codeT b ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp [codeT, *]

theorem countTm : Countable Tm := Function.Injective.countable (f := codeT)
  (fun x y => (codeT_eq x y).mp)

private theorem code_eq (a b : Fm) : code a = code b ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp [code,codeT_eq, *]

abbrev Der (a : Fm) := ND Base.G [] (fixed a)
def Ent (a b : Fm) := Der (imp a b)

variable {a b c : Fm}

theorem tm_id (t : Tm) : t.subst Tm.var = t := by induction t <;> simp_all [Tm.subst]

theorem bound_tm (t : Tm) : ∃ n, ∀ i, t.occ i → i < n := by
  induction t with
  | var v => exact ⟨v+1,fun i h => by simp only [Tm.occ] at h; omega⟩
  | zero | one => exact ⟨0,fun _ h => h.elim⟩
  | add _ _ f g | mul _ _ f g =>
    obtain ⟨m,f⟩ := f; obtain ⟨n,g⟩ := g
    exact ⟨m+n,fun i h => h.elim (fun k => by have := f i k; omega)
      (fun k => by have := g i k; omega)⟩

theorem bound (a : Fm) : ∃ n, ∀ i, a.occ i → i < n := by
  induction a with
  | eq s t | lt s t =>
    obtain ⟨m,f⟩ := bound_tm s; obtain ⟨n,g⟩ := bound_tm t
    exact ⟨m+n,fun i h => h.elim (fun k => by have := f i k; omega)
      (fun k => by have := g i k; omega)⟩
  | neg _ ih => exact ih
  | imp _ _ f g =>
    obtain ⟨m,f⟩ := f; obtain ⟨n,g⟩ := g
    exact ⟨m+n,fun i h => h.elim (fun k => by have := f i k; omega)
      (fun k => by have := g i k; omega)⟩
  | all _ f =>
    obtain ⟨n,f⟩ := f; exact ⟨n,fun i h => by have := f (i+1) h; omega⟩
  | ball t _ g =>
    obtain ⟨m,f⟩ := bound_tm t; obtain ⟨n,g⟩ := g
    exact ⟨m+n,fun i h => h.elim (fun k => by have := f i k; omega)
      (fun k => by have := g (i+1) k; omega)⟩

theorem sub_inst (a : Fm) (σ : ℕ → Tm) (t : Tm) :
    (a.subst (lift σ)).inst t = a.subst (tcons t σ) := by
  rw [inst,fc]
  congr 1; funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).subst _).subst _ = σ i
    rw [tc]; exact tm_id _

theorem specializeDer (h : Der a) (σ : ℕ → Tm) : Der (a.subst σ) := by
  obtain ⟨n,hn⟩ := bound a
  induction n generalizing a σ with
  | zero =>
    rw [Fm.subst_congr a (σ' := Tm.var) (fun i k => (Nat.not_lt_zero _ (hn i k)).elim),
      identity_sub]; exact h
  | succ n ih =>
    have g : Der a.all := ND.gen (Δ := []) (a := fixed a) h
    let τ := fun i => σ (i+1)
    have f : ND Base.G [] (fixed (a.subst (lift τ))).univ :=
      ih g τ (fun i k => by have := hn (i+1) k; omega)
    apply f.spec (fun _ => σ 0)
    intro _
    change (a.subst (lift τ)).inst _ = a.subst σ
    rw [sub_inst]
    congr 1; funext i; cases i <;> rfl

theorem generalize_fresh (c a : Fm) :
    ∃ i, Ent c (a.inst (.var i)) → Ent c a.all := by
  obtain ⟨m,hm⟩ := bound c
  obtain ⟨n,hn⟩ := bound a
  let k := m+n
  let σ := fun i => if i = k then Tm.var 0 else Tm.var (i+1)
  refine ⟨k,fun h => ?_⟩
  have r := specializeDer h σ
  have hc : c.subst σ = c.shift :=
    Fm.subst_congr _ (fun i hi => ite_eq_right (by have := hm i hi; unfold k; omega))
  have ha : (a.inst (.var k)).subst σ = a := by
    rw [inst,fc]
    conv => rhs; rw [← identity_sub a]
    apply Fm.subst_congr
    intro i hi
    cases i with
    | zero => simp [tcons,Tm.subst,σ]
    | succ i =>
      change σ i = _
      exact ite_eq_right (by have := hn (i+1) hi; unfold k; omega)
  unfold Ent Der at r ⊢
  rw [subst,hc,ha] at r
  have u : ND Base.G [] ((fixed c).up.arr (fixed a)).univ :=
    ND.gen (Δ := []) (a := (fixed c).up.arr (fixed a)) r
  exact (ND.logic (a := ((fixed c).up.arr (fixed a)).univ.arr
    ((fixed c).arr (fixed a).univ)) (fun _ => .a5 _ _)).mp u

theorem Ent.get (h : Ent a b) : ND Base.G [fixed a] (fixed b) :=
  ND.mp (p := fixed a) (ND.more h) ND.here

theorem Ent.of (h : ND Base.G [fixed a] (fixed b)) : Ent a b := ND.introH h

theorem Ent.refl (a : Fm) : Ent a a := of ND.here
theorem Ent.trans (h : Ent a b) (k : Ent b c) : Ent a c :=
  of (ND.mp (p := fixed b) (ND.more k) h.get)

theorem Ent.mp (h : Ent c (imp a b)) (k : Ent c a) : Ent c b :=
  of (ND.mp (p := fixed a) h.get k.get)

theorem Ent.explode (h : Ent c a) (g : Ent c (neg a)) : Der (neg c) :=
  ND.notIntro (a := fixed c) h.get g.get

theorem extendNeg (h : ¬Ent c a) : ¬Der (neg (conj c (neg a))) := by
  intro k
  apply h
  apply Ent.of
  exact ND.byContra (a := (fixed c).both (fixed a).not)
    (ND.pair ND.here.more ND.here) (ND.more (ND.more k))

structure Condition where
  fm : Fm
  ok : ¬Der fm.neg

namespace Condition

def Below (d c : Condition) := Ent d.fm c.fm

theorem decide (c : Condition) (a : Fm) :
    ∃ d, Below d c ∧ (Ent d.fm a ∨ Ent d.fm a.neg) := by
  by_cases ha : Ent c.fm a
  · exact ⟨c,.refl _,.inl ha⟩
  let d := mk _ (extendNeg ha)
  have k : ND Base.G [fixed d.fm] ((fixed c.fm).both (fixed a).not) := ND.here
  exact ⟨d,Ent.of k.left,.inr (Ent.of k.right)⟩

theorem witness (c : Condition) (a : Fm) :
    ∃ d, Below d c ∧ (Ent d.fm a.all ∨ ∃ t, Ent d.fm (a.inst t).neg) := by
  by_cases ha : Ent c.fm a.all
  · exact ⟨c,.refl _,.inl ha⟩
  obtain ⟨i,hi⟩ := generalize_fresh c.fm a
  let d := mk _ (extendNeg (mt hi ha))
  have k : ND Base.G [fixed d.fm] ((fixed c.fm).both (fixed (a.inst (.var i))).not) := ND.here
  exact ⟨d,Ent.of k.left,.inr ⟨_,Ent.of k.right⟩⟩

theorem next (c : Condition) (a : Fm) :
    ∃ d, Below d c ∧ (Ent d.fm a ∨ Ent d.fm a.neg) ∧
      (Ent d.fm a.all ∨ ∃ t, Ent d.fm (a.inst t).neg) := by
  obtain ⟨b,g,h⟩ := decide c a
  obtain ⟨d,k,w⟩ := witness b a
  exact ⟨d,Ent.trans k g,h.imp (Ent.trans k) (Ent.trans k),w⟩

end Condition

structure Theory where
  T : Fm → Prop
  closed : ∀ {a}, Der a → T a
  app : ∀ {a b}, T (imp a b) → T a → T b
  neg_iff : ∀ a : Fm, T a.neg ↔ ¬T a
  all_iff : ∀ a : Fm, T a.all ↔ ∀ t, T (a.inst t)

theorem countertheory (ha : ¬PAProves a) : ∃ H : Theory, ¬H.T a := by
  classical
  let : Nonempty Fm := ⟨a⟩
  let : Countable Fm := Function.Injective.countable (f := code)
    (fun x y => (code_eq x y).mp)
  obtain ⟨enum,sur⟩ := exists_surjective_nat Fm
  let c : Condition := ⟨a.neg,fun h => ha (export_pa (a := fixed a) p₀
    (ND.dne (a := fixed a) h))⟩
  let seq : ℕ → Condition := Nat.rec c (fun i d => (d.next (enum i)).choose)
  have step (i : ℕ) := ((seq i).next (enum i)).choose_spec
  have down (i j : ℕ) (le : i ≤ j) : Ent (seq j).fm (seq i).fm := by
    induction j,le using Nat.le_induction with
    | base => exact .refl _
    | succ j _ ih => exact Ent.trans (step j).1 ih
  let T (f : Fm) := ∃ i, Ent (seq i).fm f
  have closed : ∀ {f}, Der f → T f := fun {_} hf => ⟨0,Ent.of (ND.more hf)⟩
  have app {f g} : T (imp f g) → T f → T g := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j,((down i _ (by omega)).trans hi).mp ((down j _ (by omega)).trans hj)⟩
  have negI (f : Fm) : T f.neg ↔ ¬T f := by
    constructor
    · rintro ⟨i,hi⟩ ⟨j,hj⟩
      exact (seq (i+j)).ok (((down j _ (by omega)).trans hj).explode
        ((down i _ (by omega)).trans hi))
    · intro hn
      obtain ⟨i,rfl⟩ := sur f
      exact ⟨i+1,(step i).2.1.resolve_left (fun k => hn ⟨i+1,k⟩)⟩
  have allI (f : Fm) : T f.all ↔ ∀ t, T (f.inst t) := by
    constructor
    · exact fun hf t => app (closed (ND.logic (fun _ => LogAx.a4 f t))) hf
    · intro h
      obtain ⟨i,rfl⟩ := sur f
      rcases (step i).2.2 with k|⟨t,k⟩
      · exact ⟨i+1,k⟩
      · exact ((negI _).mp ⟨i+1,k⟩ (h t)).elim
  exact ⟨⟨T,closed,app,negI,allI⟩,(negI a).mp ⟨0,Ent.refl _⟩⟩

end MetaGrowth.Hardy.PA.Henkin
