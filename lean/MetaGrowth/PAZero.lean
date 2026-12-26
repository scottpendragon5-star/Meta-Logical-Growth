import MetaGrowth.PACert

/-! # The empty notation, including the PA proof of leafRun -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

open Upper.Routes Upper.Routes.Base Upper.Segments Upper.Peak Build

def Run (a x : M) := ∃ y w, check a x y w
abbrev Lg := lang records

omit [IsStrictOrderedRing M] [Peano M] in
theorem below_sem (ρ : ℕ → M) (i : ℕ) (f : Fm) :
    Holds ρ (Upper.below i f) ↔ ∃ j < ρ i, Holds (push j ρ) f := by
  simp [Upper.below,Holds,value]

omit [IsStrictOrderedRing M] [Peano M] in
theorem trace_sem (ρ : ℕ → M) (a x y w : Tm) :
    Holds ρ (Upper.traceAt Lg a x y w) ↔ check (value ρ a) (value ρ x) (value ρ y) (value ρ w) := by
  unfold Upper.traceAt
  rw [hsub]
  change Holds _ (History.checkFm _ _ _ _) ↔ _
  rw [check_sem]; rfl

omit [Peano M] in
theorem request_sem (a x : M) : read (request Lg) a x 0 ↔ Run a x := by
  simp only [read,request,Upper.matrix,hex,below_sem,trace_sem,value,push,v]
  constructor
  · rintro ⟨_,y,_,w,_,k⟩; exact ⟨y,w,k⟩
  · rintro ⟨y,w,k⟩
    exact ⟨max y w+1,y,(le_max_left _ _).trans_lt (lt_add_one _),w,
      (le_max_right _ _).trans_lt (lt_add_one _),k⟩

omit [Peano M] in
theorem run_sem (ρ : ℕ → M) (a x : Tm) :
    Holds ρ ((runAt Lg a x).val p₀) ↔ Run (value ρ a) (value ρ x) := by
  simp only [runAt,fixed,hplug,value,request_sem]

variable {a b e t x y z c : M}

theorem eval_empty (x : M) : Can (.eval 1 x x) :=
  (Cert.empty M).insert _ 0 (fun _ _ _ _ _ => .inl ⟨rfl,rfl⟩)

theorem eval_succ (hn : node a 1 t) (h : Can (.eval t (x+1) y)) :
    Can (.eval a x y) := by
  obtain ⟨s,r⟩ := h
  apply s.insert _ (max 1 (max t (x+1)))
  intro b hb d w g
  obtain ⟨i,k,j⟩ := show 1 < b ∧ t < b ∧ x+1 < b by simpa only [max_lt_iff] using hb
  exact .inr ⟨1,i,t,k,hn,.inl ⟨rfl,j,g _ r⟩⟩

theorem eval_limit (hn : node a e t) (he : e ≠ 1)
    (pr : Can (.pred a x c)) (val : Can (.eval c x y)) : Can (.eval a x y) := by
  obtain ⟨s,r⟩ := pr
  obtain ⟨u,q⟩ := val
  apply (s.merge u).insert _ (max e (max t c))
  intro b hb d w g
  simp only [max_lt_iff] at hb
  exact .inr ⟨e,hb.1,t,hb.2.1,hn,.inr ⟨c,hb.2.2,he,g _ (.inl r),g _ (.inr q)⟩⟩

theorem run_of_eval (hn : node c a 1) (h : Can (.eval c x y)) : Run a x := by
  obtain ⟨b,d,w,_,hb,hd,g,sm,r⟩ := h.pack 0
  obtain ⟨hc,hx,hy⟩ := sm
  exact ⟨y,w,b,hb,d,hd,c,hc,hx,hy,hn,r,g⟩

theorem run_one (x : M) : Run 1 x := by
  have f : node (0:M) 1 1 := .inl ⟨rfl,rfl,rfl⟩
  exact run_of_eval f (eval_succ f (eval_empty (x+1)))

/-- The zero field of Base.Closure, with no proof hypotheses. -/
theorem leaf_pa : arithmetic (leafRun Lg) := by
  apply proof
  intro A _ _ _ _ ρ
  change Holds ρ (all ((runAt Lg .one (v 0)).val p₀))
  rw [Holds]
  exact fun x => (run_sem _ _ _).mpr (run_one x)

end
end MetaGrowth.Hardy.PA.Henkin
