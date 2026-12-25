import Std

/- Semantic checks for Paper III Appendix A. These are logical equivalences, not
   Hilbert proof codes. D represents the nonempty domain of ordinal notations. -/
namespace MetaGrowth.Polar
variable {D : Type}

theorem selector [Nonempty D] (p : Prop) (R : D → Prop) :
    (∀ a : D, ∃ b x : D, ((p ∧ x = a) ∨ (¬p ∧ x = b)) ∧ R x) ↔
    ((p → ∀ x, R x) ∧ (¬p → ∃ x, R x)) := by
  obtain ⟨d⟩ := ‹Nonempty D›
  constructor
  · intro h; constructor
    · intro hp a
      obtain ⟨b,x,hx,hr⟩ := h a
      rcases hx with ⟨_,rfl⟩ | ⟨hne,_⟩
      · exact hr
      · contradiction
    · intro _
      obtain ⟨_,x,_,hr⟩ := h d
      exact ⟨x,hr⟩
  · intro h a
    by_cases hp : p
    · exact ⟨d,a,.inl ⟨hp,rfl⟩,h.1 hp a⟩
    · obtain ⟨x,hx⟩ := h.2 hp
      exact ⟨x,x,.inr ⟨hp,rfl⟩,hx⟩

variable (P : Nat → D → Prop) (L T : D → D → Prop)
def jump := ∀ b : D, (∀ z, T z b → P 0 z) → ∀ y, L y b → P 0 y
def sel (i k : Nat) (y z b : D) (j : Nat) (d : D) :=
  (j = i ∧ d = y) ∨ (j = k ∧ d = z ∧ T z b)

theorem pos (hyp : ∀ x, P 1 x ↔ ¬P 0 x) :
    jump P L T ↔ ∀ b y, ∃ z j d, ¬ L y b ∨ (sel T 0 1 y z b j d ∧ P j d) := by
  classical
  constructor
  · intro h b y
    by_cases hl : L y b
    · by_cases ha : ∀ z, T z b → P 0 z
      · exact ⟨y,0,y,.inr ⟨.inl ⟨rfl,rfl⟩,h b ha y hl⟩⟩
      · have ⟨z,hz⟩ := Classical.not_forall.mp ha
        have ⟨ht,hp⟩ := Classical.not_imp.mp hz
        exact ⟨z,1,z,.inr ⟨.inr ⟨rfl,rfl,ht⟩,(hyp z).mpr hp⟩⟩
    · exact ⟨y,0,y,.inl hl⟩
  · intro h b ha y hl
    obtain ⟨z,j,d,hn|⟨⟨rfl,rfl⟩|⟨rfl,rfl,ht⟩,hp⟩⟩ := h b y
    · contradiction
    · exact hp
    · exact ((hyp d).mp hp (ha d ht)).elim

theorem neg (hyp : ∀ x, P 1 x ↔ ¬P 0 x) :
    (¬jump P L T) ↔ ∃ b y, ∀ z j d,
      (L y b ∧ ¬ sel T 1 0 y z b j d) ∨ (L y b ∧ P j d) := by
  classical
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Classical.not_forall.mp h
    obtain ⟨ha,hy⟩ := Classical.not_imp.mp hb
    obtain ⟨y,hy'⟩ := Classical.not_forall.mp hy
    obtain ⟨hl,hp⟩ := Classical.not_imp.mp hy'
    refine ⟨b,y,fun z j d => ?_⟩
    by_cases hs : sel T 1 0 y z b j d
    · right; refine ⟨hl,?_⟩
      rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl,ht⟩
      · exact (hyp _).mpr hp
      · exact ha _ ht
    · exact .inl ⟨hl,hs⟩
  · rintro ⟨b,y,h⟩ hj
    have ha : ∀ z, T z b → P 0 z := by
      intro z ht
      rcases h z 0 z with ⟨_,hh⟩|⟨_,hh⟩
      · exact (hh (.inr ⟨rfl,rfl,ht⟩)).elim
      · exact hh
    rcases h y 1 y with ⟨_,hh⟩|⟨hl,hh⟩
    · exact hh (.inl ⟨rfl,rfl⟩)
    · exact (hyp y).mp hh (hj b ha y hl)

end MetaGrowth.Polar
