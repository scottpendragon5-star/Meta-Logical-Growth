import MetaGrowth.UpperCosts
import Mathlib.Data.Nat.Find
import MetaGrowth.Quadratic
import MetaGrowth.HistoryComplete

/-!
# Paper III, Appendix C: reduction of the upper bound to fixed templates

The arithmetic history checker is concrete and verified. The growing
proof is assembled in PAEmbed's calculus given four PA scripts.
UpperCover reduces these script requirements to two arithmetic proofs.
UpperRouteCover supplies coverage. QuadraticBudget supplies base
progressiveness and proves the final two-sided estimate.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Fm Compact Build

def rate (l : Language) :=
  wt (start (syntaxData l)) + wt (accept (syntaxData l)) + wt (usePrev (syntaxData l)) + 124

theorem price_bound (l : Language) (k i N : ℕ) (h : k+i ≤ N) :
    price (predAt l k) + i ≤ rate l * (N+1) := by
  let g := syntaxData l
  let d := wt (accept g) + wt (usePrev g) + 123
  have h1 : d ≤ rate l := by unfold rate d g; omega
  have h2 : 1 ≤ rate l := by unfold rate; omega
  have h3 := Nat.mul_le_mul_right k h1
  have h4 := Nat.mul_le_mul_right i h2
  have h5 := Nat.mul_le_mul_left (rate l) h
  rw [Nat.mul_add] at h5
  change wt (iter g k) + 1 + i ≤ _
  rw [weight,Nat.mul_comm k,Nat.mul_succ]
  have h6 : wt (start g) + 1 ≤ rate l := by unfold rate g; omega
  unfold d at h3
  omega

/-- Recursive ascent followed by descent. Keeping all old lines makes
the state at the current level available after the recursive call. -/
theorem excursion {l : Language} (t : Templates l) :
    ∃ c : ℕ, ∀ N k i, k+i ≤ N → ∀ p : Book, Seen p (state l (predAt l k)) →
      ∃ q : Book, Keeps p q ∧ Seen q (down l (predAt l k) i) ∧
        cost q ≤ cost p + (2*i+1) * (c*(N+1)) := by
  obtain ⟨u,up⟩ := compile t.rise
  obtain ⟨v,peak⟩ := compile t.peak
  obtain ⟨w,fall⟩ := compile t.fall
  let c := (u+v+w) * rate l
  refine ⟨c,fun N => ?_⟩
  have cap (b k i : ℕ) (hb : b ≤ u+v+w) (h : k+i ≤ N) :
      b * (price (predAt l k) + i) ≤ c * (N+1) := by
    unfold c
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hb (price_bound _ _ _ _ h)
  intro k i
  induction i generalizing k with
  | zero =>
    intro hk p hp
    obtain ⟨q,hq,hd,he⟩ := peak (predAt l k) p (fun _ e => e.symm ▸ hp)
    have := cap v k 0 (by omega) hk
    rw [Nat.add_zero] at this
    exact ⟨q,hq,hd,by simp; omega⟩
  | succ i ih =>
    intro hk p hp
    obtain ⟨q,hq,hs,he⟩ := up (predAt l k) p (fun _ e => e.symm ▸ hp)
    obtain ⟨r,hr,hd,hf⟩ := ih (k+1) (by omega) q hs
    obtain ⟨s,hs',hd',hg⟩ := fall (predAt l k,i) r (by
      intro a ha
      rcases ha with rfl|rfl
      · exact hr (hq hp)
      · exact hd)
    refine ⟨s,fun _ h => hs' (hr (hq h)),hd',?_⟩
    have hu := cap u k 0 (by omega) (by omega)
    rw [Nat.add_zero] at hu
    have hw := cap w k i (by omega) (by omega)
    change cost s ≤ cost r + w * (price (predAt l k) + i) at hg
    rw [show 2*(i+1)+1 = (2*i+1)+2 by omega,Nat.add_mul]
    omega

def costOf (p : Book) (δ : Fm) := cost p + (wt δ + 1)

theorem final_cost {p : Book} {δ : Fm} (h : 0 < p.L)
    (hl : p.line (p.L-1) = exs δ) : costOf p δ ≤ 2 * cost p := by
  have h1 : wt (p.line (p.L-1)) + 1 ≤ cost p :=
    Finset.single_le_sum (f := fun i => wt (p.line i) + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : p.L-1 < p.L))
  rw [hl] at h1
  simp only [exs,wt] at h1
  unfold costOf
  omega

theorem assemble {l : Language} (t : Templates l) :
    ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ p : Book, 0 < p.L ∧
      p.line (p.L-1) = exs (output l n) ∧ costOf p (output l n) ≤ A*n*n := by
  obtain ⟨a,init⟩ := compile t.initial
  obtain ⟨c,roundTrip⟩ := excursion t
  obtain ⟨b,packing⟩ := compile (pack l)
  refine ⟨2*(a+15*c+2*b),fun n hn => ?_⟩
  obtain ⟨p,_,hi,hp⟩ := init () empty (fun _ h => False.elim h)
  have hp' : cost p ≤ a := by simpa [cost,empty] using hp
  obtain ⟨q,_,hd,hq⟩ := roundTrip (n+1) 0 (n+1) (by omega) p hi
  obtain ⟨r,_,hf,hr⟩ := packing n q (fun _ h => by rw [h]; exact hd)
  change cost r ≤ cost q + b * (n+1) at hr
  obtain ⟨s,hs,hl,he⟩ := finish hf
  refine ⟨s,hs,hl,(final_cost hs hl).trans ?_⟩
  have h1 := Nat.mul_le_mul (show 2*(n+1)+1 ≤ 5*n by omega)
    (Nat.mul_le_mul_left c (show n+1+1 ≤ 3*n by omega))
  have h2 := Nat.mul_le_mul_left b (show n+1 ≤ 2*n*n by nlinarith)
  have h3 := Nat.mul_le_mul_left a (show 1 ≤ n*n by nlinarith)
  calc
    2 * cost s ≤ 2 * (a * (n*n) + 5*n * (c * (3*n)) + b*(2*n*n)) := by omega
    _ = _ := by ring

/-- The intended goal has no proof templates, language or soundness
hypotheses. The implication below isolates the outstanding obligations. -/
def UpperBound : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ (δ : Fm) (p : Book),
    δ.isB ∧ (∀ v, δ.occ v → v = 0) ∧ 0 < p.L ∧ p.line (p.L-1) = exs δ ∧
    costOf p δ ≤ A*n*n ∧
    (∃ z, sat δ (scons z (fun _ => 0))) ∧
    ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z

theorem upper_of_templates {l : Language} (hc : Correct l) (t : Templates l) :
    UpperBound := by
  obtain ⟨A,h⟩ := assemble t
  refine ⟨A,fun n hn => ?_⟩
  obtain ⟨p,hp,hl,he⟩ := h n hn
  obtain ⟨z,_,hz⟩ := PA_upper p le_rfl hp _ (output_bounded l n) hl
  exact ⟨output l n,p,output_bounded l n,output_scope l n,hp,hl,he,
    ⟨z,hz⟩,fun m hm => (output_large hc n m hm).le⟩

/-- An explicit family of true bounded-existential sentences. The node
lower bound applies to ANY proof of its nth member. No ordinal guards
or local PA templates are assumed. -/
theorem explicit_family :
    (∃ C : ℕ, ∀ n, wt (exs (History.delta n)) + 1 ≤ C * (n+1)) ∧
    ∀ n : ℕ, (History.delta n).isB ∧ (∀ v, (History.delta n).occ v → v = 0) ∧
      (∃ z, sat (History.delta n) (scons z (fun _ => 0))) ∧
      (∀ z, sat (History.delta n) (scons z (fun _ => 0)) → Fe0 n < z) ∧
      (32 ≤ n → ∀ p : Book, 0 < p.L → p.line (p.L-1) = exs (History.delta n) →
        n*n < 128*p.len) := by
  refine ⟨(conclusion_linear History.concrete).1,fun n =>
    ⟨output_bounded _ n,output_scope _ n,(History.witnesses n).1,
      (History.witnesses n).2,?_⟩⟩
  intro hn p hp hl
  by_contra! hs
  obtain ⟨z,hz,ht⟩ := Quadratic.quadratic_lower p (History.delta n)
    (output_bounded _ n) hp hl n hn hs
  exact (Nat.not_lt_of_ge hz.le) ((History.witnesses n).2 z ht)

/-- Conditional on the four local proof scripts only. The formula
History.delta is independent of the chosen ordinal guards. -/
theorem quadratic_upper_of_scripts {domain left right : Fm}
    (t : Templates (History.language domain left right)) :
    UpperBound ∧ ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ p : Book,
      0 < p.L ∧ p.line (p.L-1) = exs (History.delta n) ∧
      costOf p (History.delta n) ≤ A*n*n :=
  ⟨upper_of_templates (History.correct domain left right) t,
    assemble (l := History.language domain left right) t⟩

/-- Costs of all PA descriptions reaching the threshold, with no
restriction to the particular family constructed above. -/
def costs (n : ℕ) : Set ℕ := {k | ∃ (δ : Fm) (p : Book),
    δ.isB ∧ (∀ v, δ.occ v → v = 0) ∧ 0 < p.L ∧ p.line (p.L-1) = exs δ ∧
    costOf p δ = k ∧ ∀ z, sat δ (scons z (fun _ => 0)) → Fe0 n ≤ z}

theorem costs_lower {n k : ℕ} (hn : 32 ≤ n) (hk : k ∈ costs n) :
    n*n < 128*k := by
  obtain ⟨δ,p,hb,_,hp,hl,rfl,hw⟩ := hk
  have hlen : p.len ≤ costOf p δ := (len_le p).trans (Nat.le_add_right _ _)
  by_contra! h
  obtain ⟨z,hz,ht⟩ := Quadratic.quadratic_lower p δ hb hp hl n hn (by omega)
  exact (Nat.not_lt_of_ge (hw z ht)) hz

/-- Two-sided estimate for the minimum in the weighted syntax model.
The lower inequality holds independently of the four scripts. -/
theorem minimum_of_scripts {domain left right : Fm}
    (t : Templates (History.language domain left right)) :
    ∃ A : ℕ, ∀ n : ℕ, 32 ≤ n → ∃ k, IsLeast (costs n) k ∧
      n*n < 128*k ∧ k ≤ A*n*n := by
  classical
  obtain ⟨A,hA⟩ := (quadratic_upper_of_scripts t).1
  refine ⟨A,fun n hn => ?_⟩
  obtain ⟨δ,p,hb,hv,hp,hl,hc,_,hw⟩ := hA n (by omega)
  have hm : costOf p δ ∈ costs n := ⟨δ,p,hb,hv,hp,hl,rfl,hw⟩
  have he : ∃ k, k ∈ costs n := ⟨_,hm⟩
  exact ⟨Nat.find he,⟨Nat.find_spec he,fun _ h => Nat.find_min' he h⟩,
    costs_lower hn (Nat.find_spec he),(Nat.find_min' he hm).trans hc⟩

end MetaGrowth.Hardy.PA.Upper
