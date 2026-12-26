import MetaGrowth.UpperSelectors

/-! Base polarity and transfer of progressiveness. The arithmetic part
concerns the unpolarized totality formula only. -/
namespace MetaGrowth.Hardy.PA
open Fm Compact Build

namespace Build
variable {X : Type} [Dag.Sharing X] {w : X → ℕ} {Γ : X → Fm → Prop} {Δ : List (Form w)}

def fixedF (hw : ∀ x, 1 ≤ w x) (a : Fm) : Form w :=
  ⟨fun _ => a,Linear.const hw a⟩

theorem ND.distinct (hw : ∀ x, 1 ≤ w x) :
    ND Γ Δ (fixedF hw (eq .one .zero)).not := by
  let A := fixedF hw (lt .zero .one)
  let B := fixedF hw (lt .zero .zero)
  let E := fixedF hw (eq .one .zero)
  have ir : ND Γ Δ (fixedF hw (lt (.var 0) (.var 0))).not.univ := by
    apply ND.prior
    apply Script.pa (Form.cost _)
    intro _
    exact .inl (List.mem_of_getElem (l := PAbasic) (i := 8) (h := by decide) rfl)
  have n : ND Γ Δ B.not := ir.spec (fun _ => .zero) (fun _ => rfl)
  have p : ND Γ Δ A := by
    apply ND.prior
    apply Script.pa (Form.cost _)
    intro _
    exact .inl (List.mem_of_getElem (l := PAbasic) (i := 14) (h := by decide) rfl)
  have f : ND Γ Δ (E.arr (A.arr B)) :=
    .logic (fun _ => .e2 (lt .zero (.var 0)) .one .zero)
  exact ND.notIntro ((f.more.mp .here).mp p.more) n.more

def Form.branch (a b : Form w) := (b.arr a.not).arr (a.not.arr b).not

variable {a b : Form w}

theorem ND.encode_true (h : ND Γ Δ a) (p : ND Γ Δ b) : ND Γ Δ (a.branch b) :=
  ND.introH (ND.notIntro h.more.more (ND.here.more.mp p.more.more))

theorem ND.decode_true (h : ND Γ Δ (a.branch b)) (p : ND Γ Δ b) : ND Γ Δ a :=
  ND.byContra p.more.const (h.more.mp ND.here.const)

theorem ND.encode_false (h : ND Γ Δ a.not) (n : ND Γ Δ b.not) :
    ND Γ Δ (a.branch b) :=
  ND.introH (ND.notIntro (ND.here.mp h.more.more) n.more.more)

theorem ND.decode_false (h : ND Γ Δ (a.branch b)) (n : ND Γ Δ b.not) :
    ND Γ Δ a.not := by
  have f := h.mp (ND.introH (ND.absurd ND.here n.more _))
  exact ND.notIntro (ND.introH (ND.absurd ND.here.more ND.here _)) f.more

theorem ND.polarity (a : Form w) {c : Form w} (p : ND Γ Δ b) (n : ND Γ Δ c.not) :
    ND Γ Δ (((a.branch b).not.arr (a.branch c)).both
      ((a.branch c).arr (a.branch b).not)) := by
  apply ND.pair
  · apply ND.introH
    apply ND.encode_false _ n.more
    exact ND.notIntro (ND.encode_true ND.here p.more.more) ND.here.more
  · apply ND.introH
    have h : ND Γ (a.branch c :: Δ) a.not := ND.decode_false ND.here n.more
    exact ND.notIntro (ND.decode_true ND.here p.more.more) h.more

end Build

namespace Upper

def unpolarized (l : Language) : Fm := plug (syntaxData l).base (.var 0) .zero .zero

/-- The only arithmetic input needed at height zero. -/
def baseProgress (l : Language) :=
  all (imp (plug l.domain (.var 0) .zero .zero)
    (imp (all (imp (plug l.left (.var 0) (.var 1) .zero)
      (unpolarized l))) (unpolarized l)))

def unitCost (_ : Unit) := 1
def noRefs (_ : Unit) (_ : Fm) := False

def BaseProof (l : Language) : Prop :=
  Script unitCost noRefs (fun _ => baseProgress l)

namespace Initial

def fixed (a : Fm) := fixedF (w := unitCost) (fun _ => le_rfl) a
def A (l : Language) := fixed (unpolarized l)
def T := fixed (eq .zero .zero)
def U := fixed (eq .one .zero)
def P (l : Language) := (A l).branch T
def N (l : Language) := (A l).branch U

theorem as_pos (l : Language) (x : Unit) :
    posAt (origin l) (.var 0) = (P l).val x := by
  change (start (syntaxData l)).subst _ = _
  simp only [start,sign,subst,plug_sub,Tm.subst,tcons]
  rfl

theorem as_neg (l : Language) (x : Unit) :
    negAt (origin l) (.var 0) = (N l).val x := by
  change (start (syntaxData l)).subst _ = _
  simp only [start,sign,subst,plug_sub,Tm.subst,tcons]
  rfl

theorem polarity (l : Language) :
    ND noRefs [] (fixed (hyp (origin l))) := by
  have h : ND noRefs [] (((P l).not.arr (N l)).both ((N l).arr (P l).not)).univ :=
    ND.gen (Δ := []) (ND.polarity (A l) (.logic (fun _ => .e1 _))
      (.distinct (fun _ => le_rfl)))
  have e : fixed (hyp (origin l)) =
      (((P l).not.arr (N l)).both ((N l).arr (P l).not)).univ := by
    apply Form.ext
    intro x
    change hyp _ = _
    unfold hyp
    rw [as_pos l x,as_neg l x]
    rfl
  rw [e]; exact h

theorem progress (l : Language) (s : BaseProof l) :
    ND noRefs [] (fixed (prog l (origin l))) := by
  let D := fixed (plug l.domain (.var 0) .zero .zero)
  let L := fixed (plug l.left (.var 0) (.var 1) .zero)
  let H := (L.arr (P l)).univ
  have t : ND noRefs [] T := .logic (fun _ => .e1 _)
  have raw : ND noRefs [] (D.arr ((L.arr (A l)).univ.arr (A l))).univ := .prior s
  have cur : ND noRefs [] (D.arr ((L.arr (A l)).univ.arr (A l))) := by
    apply raw.spec (fun _ => .var 0)
    intro x
    simp only [D,L,A,unpolarized,fixed,fixedF,Form.arr,Form.univ,inst,subst,
      plug_sub,Tm.subst,tcons,lift,Tm.shift]
  have goal : ND noRefs [] (D.arr (H.arr (P l))).univ := by
    apply ND.gen
    apply ND.introH
    apply ND.introH
    apply ND.encode_true _ t.closed
    apply ND.mp (cur.closed.mp ND.here.more)
    -- Generalize below both assumptions. For the open variable z,
    -- the shift of the predecessor premise is specialized back at z.
    apply ND.gen
    apply ND.introH
    let B := L.arr (P l)
    let B' := fixed ((B.val ()).subst (lift (fun i => .var (i+1))))
    have z : ND noRefs (List.map Form.up [H,D]) B'.univ := ND.here
    have v : ND noRefs (List.map Form.up [H,D]) B := by
      apply z.spec (fun _ => .var 0)
      intro x
      exact inst_self (B.val x)
    exact ND.decode_true (v.more.mp .here) t.closed
  have e : fixed (prog l (origin l)) = (D.arr (H.arr (P l))).univ := by
    apply Form.ext
    intro x
    change prog _ _ = _
    unfold prog
    rw [as_pos l x]
    rfl
  rw [e]; exact goal

end Initial

theorem initial_script {l : Language} (h : BaseProof l) :
    Script (fun _ : Unit => 1) (fun _ _ => False) (fun _ => state l (origin l)) :=
  ((Initial.polarity l).pair (Initial.progress l h)).exportScript

end Upper
end MetaGrowth.Hardy.PA
