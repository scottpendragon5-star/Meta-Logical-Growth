import MetaGrowth.PAImage

/-! # PA proof of the iteration step by appending the final run -/
namespace MetaGrowth.Hardy.PA.Henkin
open Fm Compact
noncomputable section
variable {M : Type} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [Peano M]

open Upper.Routes Upper.Routes.Base Upper.Segments Upper.Peak Build
variable {e a t c i x : M}

theorem copy_zero (e t : M) : Can (.copy e 0 t t) :=
  (Cert.empty M).insert _ 0 (fun _ _ _ _ _ => .inl ⟨rfl,rfl⟩)

theorem copy_more (h : Can (.copy e i t a)) (k : node c e a) :
    Can (.copy e (i+1) t c) := by
  obtain ⟨s,g⟩ := h
  apply s.insert _ (max i a)
  intro b hb d w u
  exact .inr ⟨i,(max_lt_iff.mp hb).1,a,(max_lt_iff.mp hb).2,rfl,k,u _ g⟩

theorem next_copy (run : ∀ x, Run t x) (h : i = 0 ∨ Copied t x i) :
    Copied t x (i+1) := by
  rcases h with rfl|⟨c,y,⟨s,f⟩,⟨v,j⟩⟩
  · obtain ⟨r,z,k,l⟩ := eval_of_run (run x)
    exact ⟨r,z,copy_more (copy_zero _ _) k,l⟩
  · let u := s.merge v
    let b := u.cap+1
    obtain ⟨d,w,_,_,src,ok⟩ := u.pack b (lt_add_one _)
    have hc := ok (.copy t i 1 c) (.inl f)
    have hv := ok (.eval c x y) (.inr j)
    obtain ⟨r,z,k,l⟩ := eval_of_run (run y)
    obtain ⟨m,g⟩ := graph r b
    obtain ⟨C,p⟩ := g.2.2.2.1 c hv.1.1
    let params : Data M := ⟨b,d,w,m,t,y,z⟩
    exact ⟨C,z,params.realize src g k l _ (.count hc p),
      params.realize src g k l _ (.eval hv p)⟩

theorem extend_pa : arithmetic (addCopy Lg) := by
  apply proof
  intro A _ _ _ _ ρ
  simp only [addCopy,Form.arr,Holds,total,Form.univ,run_sem,rep_sem,v,value,push]
  exact fun run h => .inr (next_copy run h)

end
end MetaGrowth.Hardy.PA.Henkin
