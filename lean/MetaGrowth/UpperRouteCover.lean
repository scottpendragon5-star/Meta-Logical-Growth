import MetaGrowth.UpperRouteSteps

/-!
# An unconditional PA proof of the arithmetic coverage formula

The proof works for any interpretation of the record tables. It
certifies the implication from accepted comparisons to coverage.
Existence of enough accepted comparisons is a separate issue for
base progressiveness.
-/
namespace MetaGrowth.Hardy.PA.Upper.Routes
open Build Fm Compact Peak Segments
variable {Γ : Ctx} {Δ : List Segments.F}

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem valid_at (t : Tables) (u y n a b : ℕ) (h : ND Γ Δ (valid t u)) :
    ND Γ Δ (test t y n a b u) := by
  have he : valid t u = (test t 3 2 1 0 (u+4)).univ.univ.univ.univ := by
    apply Form.ext; intro x
    unfold valid fixed checker plug
    route_simp
  rw [he] at h
  have f : ND Γ Δ (test t (y+3) 2 1 0 (u+3)).univ.univ.univ := by
    apply h.spec (fun _ => v y)
    intro x; route_simp
  have g : ND Γ Δ (test t (y+2) (n+2) 1 0 (u+2)).univ.univ := by
    apply f.spec (fun _ => v n)
    intro x; route_simp
  have k : ND Γ Δ (test t (y+1) (n+1) (a+1) 0 (u+1)).univ := by
    apply g.spec (fun _ => v a)
    intro x; route_simp
  apply k.spec (fun _ => v b)
  intro x; route_simp

def denied (t : Tables) (y b a : ℕ) := reject (lang t) (stages t) y b a
def base (t : Tables) (y b : ℕ) := baseCase (lang t) y b

theorem use_plan (t : Tables) (y b a u : ℕ) :
    ND Γ [] ((valid t u).arr ((denied t y b a).arr
      ((plan t y b a u).arr (base t y b)))) := by
  apply ND.introH
  apply ND.introH
  apply ND.introH
  let B := [plan t y b a u,denied t y b a,valid t u]
  have h : ND Γ B (plan t y b a u) := ND.here
  unfold plan at h
  apply h.switch
  · exact ND.here.inr
  · apply ND.unpack ND.here
    let A := route t 0 (y+1) (b+1) (a+1) (u+1)
    let J := A :: ((base t y b).not :: A.someF :: B).map Form.up
    have ok : ND Γ J (valid t (u+1)) := by unfold J B; route_at 5
    have no : ND Γ J (denied t (y+1) (b+1) (a+1)) := by unfold J B denied; route_at 4
    exact use_route t 0 (y+1) (b+1) (a+1) (u+1) ok ND.here no _

theorem use_certificate (t : Tables) (y n a b : ℕ) :
    ND Γ [] ((link t n a b).arr ((denied t y b a).arr
      ((certified t y n).arr (base t y b)))) := by
  apply ND.introH
  apply ND.introH
  apply ND.introH
  let B := [certified t y n,denied t y b a,link t n a b]
  have h : ND Γ B (certified t y n) := ND.here
  unfold certified at h
  apply h.unpack
  let A := (valid t 0).both (tag t (y+1) (n+1) 0)
  let J := A :: ((base t y b).not :: B).map Form.up
  have g : ND Γ J A := ND.here
  have edge : ND Γ J (link t (n+1) (a+1) (b+1)) := by unfold J B; route_at 4
  have no : ND Γ J (denied t (y+1) (b+1) (a+1)) := by unfold J B denied; route_at 3
  have p := ((valid_at t 0 (y+1) (n+1) (a+1) (b+1) g.left).mp g.right).mp edge
  have r := (((use_plan t (y+1) (b+1) (a+1) 0).closed.mp g.left).mp no).mp p
  have he : base t (y+1) (b+1) = (base t y b).up := by
    apply Form.ext; intro x; unfold base; route_simp
  rw [he] at r
  exact r

theorem under_zero (t : Tables) (b y : ℕ) (hb : ND Γ Δ (E (v b) .one))
    (hy : ND Γ Δ (E .one (v y))) : ND Γ Δ (base t y b) := by
  have d : ND Γ Δ (D (lang t) b) := by
    let rest := fixed (disj (eq (v b) .zero)
      (disj (evenCode (v b)) (plug t.domain (v b) .zero .zero)))
    exact hb.inl (b := rest)
  have e : ND Γ Δ (E (v b) (v y)) := by
    apply hb.substitute hy (fun _ => eq (v (b+1)) (v 0))
      (fun _ => .one) (fun _ => v y) (fun _ => rfl) <;> intro x <;> rfl
  exact (d.pair e).inr

theorem use_link (t : Tables) (y n a b : ℕ) (decomp : ND Γ Δ (link t n a b))
    (lo : ND Γ Δ (L (lang t) y n)) (no : ND Γ Δ (denied t y b a)) :
    ND Γ Δ (base t y b) := by
  rw [left_eq] at lo
  have f := ((use_certificate t y n a b).closed.mp decomp).mp no
  have g : ND Γ Δ ((E (v n) .zero).arr (base t y b)) := by
    apply ND.introH
    exact under_zero t b y (decomp.left.more.mp ND.here) (lo.right.left.more.mp ND.here)
  have h : ND Γ ((base t y b).not::Δ) (E (v n) .zero).not :=
    ND.notIntro (g.more.more.mp ND.here) ND.here.more
  exact ND.byContra (f.more.mp (lo.right.right.more.mp h)) ND.here

theorem use_reach (t : Tables) (y b a : ℕ) :
    ND Γ [] ((denied t y b a).arr ((reach t y b a).arr (base t y b))) := by
  apply ND.introH
  apply ND.introH
  let B := [reach t y b a,denied t y b a]
  have h : ND Γ B (reach t y b a) := ND.here
  unfold reach at h
  apply h.switch
  · exact ND.here.inr
  · apply ND.unpack ND.here
    let A := (link t 0 (a+1) (b+1)).both (L (core t) (y+1) 0)
    let J := A :: ((base t y b).not :: A.someF :: B).map Form.up
    have k : ND Γ J A := ND.here
    have no : ND Γ J (denied t (y+1) (b+1) (a+1)) := by unfold J B denied; route_at 4
    have he : (base t y b).up = base t (y+1) (b+1) := by
      apply Form.ext; intro x; unfold base; route_simp
    rw [he]
    exact use_link t (y+1) 0 (a+1) (b+1) k.left k.right no

theorem tower_link (t : Tables) (a b : ℕ)
    (hb : ND Γ Δ (E (v b) .one))
    (ha : ND Γ Δ (E (v a) (twice (v 1))))
    (hn : ND Γ Δ (E (v 0) (after (v 1)))) : ND Γ Δ (link t 0 a b) := by
  refine hb.const.pair (ND.inl (hb.pair ?_))
  apply ND.witness (ha.pair hn) (fun _ => v 1)
  intro x; route_simp

theorem use_branch (t : Tables) (y b a : ℕ) :
    ND Γ [] ((denied t y b a).arr ((branch t y b a).arr (base t y b))) := by
  apply ND.introH
  apply ND.introH
  let B := [branch t y b a,denied t y b a]
  have h : ND Γ B (branch t y b a) := ND.here
  unfold branch at h
  apply h.right.unpack
  let A := (E (v 0) (after (v 1))).both (L (core t) (y+2) 0)
  let H := (E (v (a+1)) (twice (v 0))).both A.someF
  let J := H :: ((base t y b).not :: B).map Form.up
  have k : ND Γ J H := ND.here
  apply k.right.unpack
  let K := A :: ((base t y b).up.not :: J).map Form.up
  have g : ND Γ K A := ND.here
  have no : ND Γ K (denied t (y+2) (b+2) (a+2)) := by
    unfold K J B denied; route_at 5
  have hb : ND Γ K (branch t (y+2) (b+2) (a+2)) := by
    unfold K J B branch; route_at 4
  have ha : ND Γ K (E (v (a+2)) (twice (v 1))) := by
    have f : ND Γ K H.up := ND.here.more.more
    have he : H.up = ((E (v (a+2)) (twice (v 1))).both A.someF.up) := by
      apply Form.ext; intro x; unfold H; route_simp
    rw [he] at f
    exact f.left
  have he : (base t y b).up.up = base t (y+2) (b+2) := by
    apply Form.ext; intro x; unfold base; route_simp
  rw [he]
  exact use_link t (y+2) 0 (a+2) (b+2)
    (tower_link t (a+2) (b+2) hb.left ha g.left) g.right no

theorem cover_nd (t : Tables) : ND Γ [] (cover (lang t) (stages t)) := by
  apply ND.introH
  apply ND.introH
  apply ND.introH
  have r : ND Γ [denied t 0 1 2,R (lang t) 0 1 2,D (lang t) 2]
      (R (lang t) 0 1 2) := ND.here.more
  rw [right_eq] at r ⊢
  apply r.switch
  · exact ((use_branch t 0 1 2).closed.mp ND.here.more).mp ND.here
  · exact ((use_reach t 0 1 2).closed.mp ND.here.more).mp ND.here

theorem export_pa {a : Segments.F} (p : Pred2)
    (h : ND (fun _ _ => False) [] a) : PAProves (a.val p) := by
  obtain ⟨_,run⟩ := compile h.exportScript
  obtain ⟨_,_,seen,_⟩ := run p empty (fun _ h => h.elim)
  obtain ⟨q,hq,eqn,_⟩ := finish seen
  exact ⟨q,hq,eqn⟩

/-- No PA hypotheses, including for the extra tower disjunct. -/
theorem coverage_pa (t : Tables) : PAProves (coverage (lang t) (stages t)) :=
  export_pa (origin (lang t)) (cover_nd t)

theorem minimum_of_base (t : Tables) (h : PAProves (baseProgress (lang t))) :
    ∃ A : ℕ, ∀ n : ℕ, 32 ≤ n → ∃ k, IsLeast (costs n) k ∧
      n*n < 128*k ∧ k ≤ A*n*n :=
  minimum_of_cover h (coverage_pa t)

theorem upper_of_base (t : Tables) (h : PAProves (baseProgress (lang t))) :
    UpperBound := upper_of_cover h (coverage_pa t)

end MetaGrowth.Hardy.PA.Upper.Routes
