import MetaGrowth.UpperRoutes

/-!
# Turning local cut and endpoint records into PA segment steps

In particular, an exponent edge is promoted to a global predecessor
by reusing the very same table. There is no induction on proof codes.
-/
namespace MetaGrowth.Hardy.PA.Upper.Routes
open Build Fm Compact Peak Segments
variable {Γ : Ctx} {Δ : List Segments.F}

theorem promote (t : Tables) (e a u : ℕ) (ok : ND Γ Δ (valid t u))
    (h : ND Γ Δ (lower t e a u)) : ND Γ Δ (L (lang t) e a) := by
  rw [left_eq]
  unfold lower at h
  refine h.left.pair (h.right.left.pair ?_)
  apply ND.introH
  apply ND.witness (ok.more.pair (h.right.right.more.mp ND.here)) (fun _ => v u)
  intro x; route_simp

theorem include_cut (t : Tables) (c i s : ℕ) :
    ND Γ [] ((cut t c (v i) s).arr (included (lang t) (stages t) c i s)) := by
  apply ND.introH
  apply ND.gen
  apply ND.introH
  rw [stage_eq]
  apply ND.inr
  have h : ND Γ [L (lang t) 0 (c+1),(cut t c (v i) s).up]
      (cut t (c+1) (v (i+1)) (s+1)) := by route_at 1
  apply ND.witness (h.pair ND.here) (fun _ => v (c+1))
  intro x; route_simp

theorem zero_stage (t : Tables) (s b : ℕ) :
    ND Γ [] ((seed t s b).arr (Segments.start (lang t) (stages t) s b)) := by
  apply ND.introH
  apply ND.gen
  apply ND.introH
  rw [stage_eq]
  let S := (seed t s b).up
  have h : ND Γ [stage t 0 .zero (s+1),S] (stage t 0 .zero (s+1)) := ND.here
  unfold stage at h
  apply h.switch
  · have k : ND Γ [point t 0 .zero (s+1),stage t 0 .zero (s+1),S]
        (seed t (s+1) (b+1)) := by unfold S; route_at 2
    have n : ND Γ [point t 0 .zero (s+1),stage t 0 .zero (s+1),S]
        (point t 0 .zero (s+1)).not := by
      apply k.right.spec (fun _ => v 0)
      intro x; route_simp
    exact ND.absurd ND.here n _
  · apply ND.unpack ND.here
    let A := (cut t 0 Tm.zero (s+2)).both (L (core t) 1 0)
    let B := A :: [(L (lang t) 0 (b+1)).not,A.someF,stage t 0 .zero (s+1),S].map Form.up
    have k : ND Γ B (seed t (s+2) (b+2)) := by unfold B S; route_at 4
    have f : ND Γ B ((cut t 0 .zero (s+2)).arr (E (v 0) (v (b+2)))) := by
      apply k.left.spec (fun _ => v 0)
      intro x; route_simp
    have a : ND Γ B A := ND.here
    apply a.right.substitute (f.mp a.left)
      (fun _ => plug (core t).left (v 2) (v 0) .zero) (fun _ => v 0) (fun _ => v (b+2))
      (fun _ => rfl) <;> intro x <;> route_simp

def member (t : Tables) (last : Bool) (z n : ℕ) :=
  if last then E (v n) (v z) else L (core t) z n

theorem move_right (t : Tables) (last : Bool) (z n e c : ℕ)
    (h : ND Γ Δ (moveTo t last n e c))
    (lo : ND Γ Δ (member t last z n)) : ND Γ Δ (R (lang t) z c e) := by
  rw [right_eq]
  apply ND.inr
  cases last
  · apply ND.inr
    apply ND.witness (h.pair lo) (fun _ => v n)
    intro x; simp only [member,Bool.false_eq_true,↓reduceIte]; route_simp
  · have f : ND Γ Δ (lastPoint t n c) := h
    apply ND.inl
    apply f.substitute lo
      (fun _ => (lastPoint t 0 (c+1)).val p₀) (fun _ => v n) (fun _ => v z)
      (fun _ => rfl) <;> intro x <;> route_simp

theorem noEx {a : Segments.F} (h : ND Γ (Δ.map Form.up) a.not) :
    ND Γ Δ a.someF.not := ND.notIntro (ND.gen h).more ND.here

theorem blocked (t : Tables) (last : Bool) (s i z n a u : ℕ) :
    ND Γ [] ((valid t u).arr ((member t last z n).arr
      ((uncovered (lang t) (stages t) s i z a).arr (cause t last s i n a u).not))) := by
  apply ND.introH
  apply ND.introH
  apply ND.introH
  apply noEx
  apply noEx
  let A := (lower t 1 (a+2) (u+2)).both
    ((cut t 0 (v (i+2)) (s+2)).both (moveTo t last (n+2) 1 0))
  let B := A :: [(uncovered (lang t) (stages t) s i z a).up.up,
    (member t last z n).up.up,(valid t u).up.up]
  have h : ND Γ B A := ND.here
  have ok : ND Γ B (valid t (u+2)) := by unfold B; route_at 3
  have m : ND Γ B (member t last (z+2) (n+2)) := by
    unfold B
    cases last <;> unfold member <;> route_at 2
  have bad : ND Γ B (uncovered (lang t) (stages t) (s+2) (i+2) (z+2) (a+2)) := by
    unfold B; route_at 1
  have f : ND Γ B ((L (lang t) 2 (a+3)).arr
      ((included (lang t) (stages t) 0 (i+3) (s+3)).arr
        (R (lang t) (z+3) 0 2).not)).univ := by
    apply bad.spec (fun _ => v 1)
    intro x; route_simp
  have g : ND Γ B ((L (lang t) 1 (a+2)).arr
      ((included (lang t) (stages t) 0 (i+2) (s+2)).arr
        (R (lang t) (z+2) 0 1).not)) := by
    apply f.spec (fun _ => v 0)
    intro x; route_simp
  have lo := promote t 1 (a+2) (u+2) ok h.left
  have inc := (include_cut t 0 (i+2) (s+2)).closed.mp h.right.left
  exact ND.notIntro (move_right t last (z+2) (n+2) 1 0 h.right.right m) ((g.mp lo).mp inc)

def mark (t : Tables) (last : Bool) (n : ℕ) (i : Tm) (s : ℕ) :=
  C (if last then t.point else t.cut) n i s

theorem moves_at (t : Tables) (last : Bool) (s a u i n : ℕ)
    (h : ND Γ Δ (moves t last s a u)) :
    ND Γ Δ ((mark t last n (.add (v i) .one) s).arr (cause t last s i n a u)) := by
  have k : ND Γ Δ ((mark t last 0 (.add (v (i+1)) .one) (s+1)).arr
      (cause t last (s+1) (i+1) 0 (a+1) (u+1))).univ := by
    apply h.spec (fun _ => v i)
    intro x; cases last <;> unfold mark <;> route_simp
  apply k.spec (fun _ => v n)
  intro x; cases last <;> unfold mark <;> route_simp

theorem next_stage (t : Tables) (s a u : ℕ) :
    ND Γ [] ((valid t u).arr ((moves t false s a u).arr
      ((moves t true s a u).arr (advance (lang t) (stages t) s a)))) := by
  apply ND.introH
  apply ND.introH
  apply ND.introH
  apply ND.gen
  apply ND.gen
  apply ND.introH
  apply ND.introH
  let W := stages t
  let A := C W 0 (.add (v 1) .one) (s+2)
  let U := uncovered (lang t) W (s+2) 1 0 (a+2)
  let B := [U,A,(moves t true s a u).up.up,(moves t false s a u).up.up,(valid t u).up.up]
  have h : ND Γ B A := ND.here.more
  unfold A W at h
  rw [stage_eq] at h
  unfold stage at h
  apply h.switch
  · let P := point t 0 (.add (v 1) .one) (s+2)
    have ok : ND Γ (P::B) (valid t (u+2)) := by unfold B; route_at 5
    have m : ND Γ (P::B) (moves t true (s+2) (a+2) (u+2)) := by unfold B; route_at 3
    have r : ND Γ (P::B) (member t true 0 0) := ND.logic (fun _ => .e1 _)
    have n := (((blocked t true (s+2) 1 0 0 (a+2) (u+2)).closed.mp ok).mp r).mp ND.here.more
    exact ND.absurd ((moves_at t true (s+2) (a+2) (u+2) 1 0 m).mp ND.here) n _
  · apply ND.unpack ND.here
    let H := (cut t 0 (.add (v 2) .one) (s+3)).both (L (core t) 1 0)
    let J := H :: ((C W 0 (v 1) (s+2)).not :: H.someF :: B).map Form.up
    have ok : ND Γ J (valid t (u+3)) := by unfold J B; route_at 7
    have m : ND Γ J (moves t false (s+3) (a+3) (u+3)) := by unfold J B; route_at 6
    have k : ND Γ J (uncovered (lang t) W (s+3) 2 1 (a+3)) := by
      unfold J B U; route_at 3
    have g : ND Γ J H := ND.here
    have n := (((blocked t false (s+3) 2 1 0 (a+3) (u+3)).closed.mp ok).mp g.right).mp k
    exact ND.absurd ((moves_at t false (s+3) (a+3) (u+3) 2 0 m).mp g.left) n _

theorem use_route (t : Tables) (s y b a u : ℕ) (ok : ND Γ Δ (valid t u))
    (h : ND Γ Δ (route t s y b a u)) (no : ND Γ Δ (reject (lang t) (stages t) y b a))
    (goal : Segments.F) : ND Γ Δ goal := by
  have ini := (zero_stage t s b).closed.mp h.left
  have ad := (((next_stage t s a u).closed.mp ok).mp h.right.left).mp h.right.right.left
  have f : ND Γ Δ ((Segments.start (lang t) (stages t) s b).arr
      ((advance (lang t) (stages t) s a).arr
        (C (stages t) (y+1) (v 0) (s+1)).not.univ)) := by
    apply no.spec (fun _ => v s)
    intro x; route_simp
  have neg := (f.mp ini).mp ad
  have k : ND Γ [] (((C (stages t) (y+1) (v 0) (s+1)).not.univ).arr
      ((point t (y+1) (v 0) (s+1)).not.univ)) := by
    apply ND.introH
    apply ND.gen
    rw [stage_eq]
    have j : ND Γ [(stage t (y+1) (v 0) (s+1)).not.univ.up]
        (stage t (y+1) (v 0) (s+1)).not := ND.reopen ND.here
    exact ND.notIntro ND.here.inl j.more
  exact ND.absurd (k.closed.mp neg) h.right.right.right goal

end MetaGrowth.Hardy.PA.Upper.Routes
