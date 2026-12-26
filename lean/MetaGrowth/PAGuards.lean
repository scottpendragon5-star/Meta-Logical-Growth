import MetaGrowth.PAExtend

/-! # Meaning of the route guards in PA models -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

open Upper.Routes Upper.Routes.Base Upper.Segments Upper.Peak Build
open Upper

theorem tower_node (i : M) : node (i+1+(i+1)) (i+i) 1 :=
  .inr (.inl ⟨⟨i+1,lt_step.mpr (le_plus _ _),rfl⟩,by ring,rfl⟩)

section
omit [IsStrictOrderedRing M] [Peano M]
theorem entry_sem (j : Tm) (k : M) (h : ∀ ρ : ℕ → M, value ρ j = k) (x i s : M) :
    read (entryFm j) x i s ↔ entry s x i k := by
  simp only [read,entryFm,entry,index,hex,hand,row_sem,Holds,key_sem,h,value,v,push]

def Dom (a : M) := read (lang records).domain a 0 0
def Below (y a : M) := read (lang records).left y a 0
def Low (u y a : M) :=
  a ≠ 1 ∧ (a = 0 → 1 = y) ∧ (a ≠ 0 → entry u y a 0)

def Path (u s y b a : M) : Prop :=
  ((∀ c, entry s c 0 0 → c = b) ∧ (∀ z, ¬entry s z 0 1)) ∧
  (∀ i z, entry s z (i+1) 0 → ∃ e c, Low u e a ∧ entry s c i 0 ∧ node z e c) ∧
  (∀ i z, entry s z (i+1) 1 → ∃ e c, Low u e a ∧ entry s c i 0 ∧ Dom c ∧ c = z) ∧
  ∃ i, entry s y i 1

def Accept (u y n : M) := ∀ a b, node n a b →
  (Dom b ∧ b = y) ∨ ∃ s, Path u s y b a

theorem domain_iff (a : M) :
    Dom a ↔ a = 1 ∨ a = 0 ∨ (∃ i, a = i+i) ∨ read domainFm a 0 0 := by
  change Holds _ (domainGuard (v 0) domainFm) ↔ _
  simp only [domainGuard,evenCode,hor,hex,Holds,value,v,push]
  rfl

theorem dom_sat (b : Nat) (ρ : Nat → M) :
    Holds ρ ((domT records b).val p₀) ↔ Dom (ρ b) := by
  simp only [domT,D,fixed,hplug,value,v]; rfl

end
theorem link_sat (n a b : Nat) (ρ : Nat → M) :
    Holds ρ ((link records n a b).val p₀) ↔ node (ρ n) (ρ a) (ρ b) := by
  have hn := @node_read M _ _
  change Holds _ (conj _ (disj (conj _ (exs (conj _ _))) _)) ↔ _
  simp only [hand,hor,hex,hplug,hn,E,Form.arr,fixed,Holds,v,twice,after,value,
    push]
  constructor
  · rintro ⟨_,⟨h,i,k,r⟩|h⟩
    · rw [r,k,h]; exact tower_node i
    · exact h
  · exact fun h => ⟨fun e => (node_zero (e ▸ h)).2,.inr h⟩

section
omit [IsStrictOrderedRing M] [Peano M]
theorem sat_both (a b : Segments.F) (ρ : Nat → M) :
    Holds ρ ((a.both b).val p₀) ↔ Holds ρ (a.val p₀) ∧ Holds ρ (b.val p₀) :=
  hand _ _ _
theorem sat_either (a b : Segments.F) (ρ : Nat → M) :
    Holds ρ ((a.either b).val p₀) ↔ Holds ρ (a.val p₀) ∨ Holds ρ (b.val p₀) :=
  hor _ _ _
theorem sat_some (a : Segments.F) (ρ : Nat → M) :
    Holds ρ (a.someF.val p₀) ↔ ∃ i, Holds (push i ρ) (a.val p₀) :=
  hex _ _

end
theorem check_iff (u : M) :
    read (checker records) u 0 0 ↔ ∀ y n, entry u y n 0 → Accept u y n := by
  have e : ∀ x i s : M, read records.edge x i s ↔ entry s x i 0 :=
    entry_sem .zero 0 (fun _ => rfl)
  have c : ∀ x i s : M, read records.cut x i s ↔ entry s x i 0 := e
  have p : ∀ x i s : M, read records.point x i s ↔ entry s x i 1 :=
    entry_sem .one 1 (fun _ => rfl)
  unfold read checker
  simp only [Routes.test,plan,route,moves,cause,moveTo,Routes.lower,seed,cut,point,lastPoint,
    sat_both,sat_either,sat_some,Form.arr,Form.not,Form.univ,link_sat,dom_sat,E,tag,C,
    fixed,hplug,e,c,p,Holds,value,v,push,Bool.false_eq_true,
    ↓reduceIte]
  unfold Accept Path Low
  exact ⟨fun h y n k a b => h y n a b k,fun h y n a b k => h y n k a b⟩


def Valid (u : M) := read (checker records) u 0 0

omit [IsStrictOrderedRing M] [Peano M] in
theorem below_iff (y a : M) : Below y a ↔
    a ≠ 1 ∧ (a = 0 → 1 = y) ∧ (a ≠ 0 → ∃ u, Valid u ∧ entry u y a 0) := by
  have e : ∀ x i s : M, read records.edge x i s ↔ entry s x i 0 :=
    entry_sem .zero 0 (fun _ => rfl)
  change Holds (push y (push a (push 0 (fun _ => 0)))) (leftGuard (v 0) (v 1) (raw records)) ↔ _
  simp only [leftGuard,hand,Holds,value,v,push,raw,certified,sat_some,sat_both,valid,tag,
    fixed,hplug,e,Valid]

omit [IsStrictOrderedRing M] [Peano M] in
theorem Def.read {I : Type} {r : Env I M} (a : Fm) {x y z : I → M}
    (h : Term r x) (g : Term r y) (k : Term r z) :
    Def r (fun i => Henkin.read a (x i) (y i) (z i)) := by
  obtain ⟨s,hs⟩ := h; obtain ⟨t,ht⟩ := g; obtain ⟨u,hu⟩ := k
  exact ⟨plug a s t u,fun i => by rw [hplug,hs,ht,hu]⟩

def Closed (s : M) := ∀ c, entry s c 0 0 → c = 1 ∨
  ∃ e b, node c e b ∧ entry s e 0 0 ∧ entry s b 0 0
def Named (a : M) := ∃ s, entry s a 0 0 ∧ Closed s

omit [IsStrictOrderedRing M] [Peano M] in
theorem named_iff (a : M) : read domainFm a 0 0 ↔ Named a := by
  have h := entry_sem .zero (0:M) (fun _ => rfl)
  unfold read domainFm Named Closed
  simp only [item,hex,hand,hor,hplug,h,node_sem,Holds,value,v,push]

variable {a b e t : M}

theorem named_one : Named (1:M) := by
  obtain ⟨s,h⟩ := put (0:M) 1 0 0
  refine ⟨s,(h _ _ _).mpr (.inl ⟨rfl,rfl,rfl⟩),?_⟩
  intro c k
  exact .inl (((h _ _ _).mp k).resolve_right
    (fun f => (nn c).not_gt (entry_bound f).1)).1

theorem named_node (k : node a e t) (p : Named e) (q : Named t) : Named a := by
  obtain ⟨s,he,f⟩ := p
  obtain ⟨u,ht,g⟩ := q
  obtain ⟨v,hv⟩ := combine s u
  obtain ⟨w,hw⟩ := put v a 0 0
  have left (z) (h : entry s z 0 0) := (hw z 0 0).mpr (.inr ((hv _ _ _).mpr (.inl h)))
  have right (z) (h : entry u z 0 0) := (hw z 0 0).mpr (.inr ((hv _ _ _).mpr (.inr h)))
  refine ⟨w,(hw _ _ _).mpr (.inl ⟨rfl,rfl,rfl⟩),?_⟩
  intro c h
  rcases (hw _ _ _).mp h with ⟨rfl,_,_⟩|m
  · exact .inr ⟨e,t,k,left _ he,right _ ht⟩
  rcases (hv _ _ _).mp m with y|y
  · rcases f _ y with j|⟨r,b,j,x,z⟩
    · exact .inl j
    · exact .inr ⟨r,b,j,left _ x,left _ z⟩
  · rcases g _ y with j|⟨r,b,j,x,z⟩
    · exact .inl j
    · exact .inr ⟨r,b,j,right _ x,right _ z⟩

theorem named_even (i : M) : Named (i+i) := by
  have h : Unary (fun j : M => read domainFm (j+j) 0 0) := by
    apply Def.read; defin
  simp only [named_iff] at h
  apply induction h _ _ i
  · rw [zero_add]
    exact named_node (.inl ⟨rfl,rfl,rfl⟩) named_one named_one
  · exact fun j p => named_node (tower_node j) p named_one

theorem named_dom (a : M) : Dom a ↔ Named a := by
  rw [domain_iff,named_iff]
  constructor
  · rintro (rfl|rfl|⟨i,rfl⟩|h)
    · exact named_one
    · simpa using named_even (0:M)
    · exact named_even i
    · exact h
  · exact fun h => .inr (.inr (.inr h))

theorem dom_node (k : node a e t) (p : Dom e) (q : Dom t) : Dom a :=
  (named_dom a).mpr (named_node k ((named_dom _).mp p) ((named_dom _).mp q))

theorem split_dom (h : Dom a) (ne : a ≠ 1) : ∃ e t, node a e t ∧ Dom e ∧ Dom t := by
  obtain ⟨s,k,f⟩ := (named_dom _).mp h
  obtain ⟨e,t,n,l,r⟩ := (f a k).resolve_left ne
  exact ⟨e,t,n,(named_dom _).mpr ⟨s,l,f⟩,(named_dom _).mpr ⟨s,r,f⟩⟩

end
end MetaGrowth.Hardy.PA.Henkin
