import MetaGrowth.DagComplete
import MetaGrowth.DagBoolean

/-! The lattice gives a single comparison test for equality of degrees.
In particular the same uniformly computable family witnesses completeness
for both comparison and equivalence. -/
namespace MetaGrowth.Hardy.PA.Dag.Effective
open Algebra Inclusion
open Spectrum (Compare)

variable {X : Type} [Primcodable X]

theorem equality_sigma (s : Format) {f g : X → ℕ → ℕ}
    (hf : Computable₂ f) (hg : Computable₂ g)
    (h : ∀ x, General.Rule (f x)) (k : ∀ x, General.Rule (g x)) :
    SigmaTwo (fun x => degree (Smoothing.envelope s (h x)) =
      degree (Smoothing.envelope s (k x))) := by
  let a := fun x => (⟨f x,h x⟩ : Cap)
  let b := fun x => (⟨g x,k x⟩ : Cap)
  have u : Computable₂ (fun x => (joinCap (a x) (b x)).val) :=
    Primrec.nat_max.to_comp.comp₂ hf hg
  have v : Computable₂ (fun x => (meetCap (a x) (b x)).val) :=
    Primrec.nat_min.to_comp.comp₂ hf hg
  obtain ⟨p,hp,w⟩ := comparison_sigma s s u v
    (fun x => (joinCap (a x) (b x)).property) (fun x => (meetCap (a x) (b x)).property)
  refine ⟨p,hp,fun x => ?_⟩
  rw [← w]
  change (project s (a x)).val = (project s (b x)).val ↔
    project s (joinCap (a x) (b x)) ≤ project s (meetCap (a x) (b x))
  rw [project_join,project_meet,sup_le_iff,le_inf_iff,le_inf_iff]
  exact ⟨fun e => by simp [Subtype.ext e],
    fun e => congrArg Subtype.val (le_antisymm e.1.2 e.2.1)⟩

theorem equality_complete (s : Format) :
    Complete (fun p : Machine × Machine => degree (family s p.1) = degree (family s p.2)) := by
  have cl : Computable₂ (fun p : Machine × Machine => Smoothing.cap (changes p.1)) :=
    Computable₂.mk (family_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have cr : Computable₂ (fun p : Machine × Machine => Smoothing.cap (changes p.2)) :=
    Computable₂.mk (family_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  refine ⟨equality_sigma s cl cr (fun p => (Smoothing.cap_rule (changes p.1)).1)
    (fun p => (Smoothing.cap_rule (changes p.2)).1),fun P h => ?_⟩
  obtain ⟨z,empty⟩ := empty_machine
  obtain ⟨f,hf,v⟩ := (fixed_target s).2 P h
  refine ⟨_,hf.pair (Computable.const z),fun x => ?_⟩
  change P x ↔ degree (family s (f x)) = degree (family s z)
  rw [degree_eq,v]
  have u : Compare (family s z) (family s (f x)) := by
    rw [family,family,empty,Smoothing.comparison]
    exact ⟨⟨0,fun _ _ e => (Bool.false_ne_true e).elim⟩,le_rfl⟩
  rw [and_iff_left u]
  simp only [family,empty]

end MetaGrowth.Hardy.PA.Dag.Effective
