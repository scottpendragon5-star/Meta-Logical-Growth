import MetaGrowth.HilbertDeduction

/-!
# The peak of the Gentzen descent

Ordinal zero has code 1. Ordinal one has code 0. The guards below
expose the two minimal initial segments by cases. The rest of the
notation system can be chosen later. Every use of a local assumption
is compiled by HilbertDeduction into an ordinary Hilbert derivation.
-/
namespace MetaGrowth.Hardy.PA.Upper
open Build Fm Compact

def evenCode (a : Tm) := exs (eq a.shift (.add (.var 0) (.var 0)))

def domainGuard (a : Tm) (other : Fm) :=
  disj (eq a .one) (disj (eq a .zero) (disj (evenCode a) other))

def leftGuard (z b : Tm) (other : Fm) :=
  conj (neg (eq b .one)) (conj (imp (eq b .zero) (eq .one z))
    (imp (neg (eq b .zero)) other))

def frame (l : Language) : Language :=
  { l with
    domain := domainGuard (.var 0) l.domain
    left := leftGuard (.var 0) (.var 1) l.left }

theorem frame_domain (l : Language) (t : Tm) :
    plug (frame l).domain t .zero .zero = domainGuard t (plug l.domain t .zero .zero) := by
  rfl

theorem frame_left (l : Language) (z b : Tm) :
    plug (frame l).left z b .zero = leftGuard z b (plug l.left z b .zero) := by
  rfl

/- The script parameter is an arbitrary two-slot predicate. -/
namespace Peak

def fixed (u : Fm) : Form price :=
  ⟨fun _ => u, Linear.const (fun _ => Nat.succ_pos _) u⟩

def pos (t : Tm) (ht : tw t = 1) (hs : t.size = 1) : Form price :=
  ⟨fun p => posAt p t, by
    refine ⟨?_,at_local t .zero .zero⟩
    refine ⟨1,fun p => ?_⟩
    rw [Nat.one_mul]
    apply Nat.succ_le_succ
    apply light_weight
    intro i
    match i with
    | 0 | 1 | 2 | _+3 => simp [tcons,ht,hs,tw,Tm.size]⟩

def V := pos (.var 0) rfl rfl
def Z := pos .zero rfl rfl
def O := pos .one rfl rfl
def N : Form price :=
  ⟨fun p => negAt p (.var 0),
    ⟨⟨1,fun p => by rw [Nat.one_mul]; exact Nat.succ_le_succ (neg_cost p)⟩,at_local _ _ _⟩⟩

def pol := ((V.not.arr N).both (N.arr V.not)).univ
def dom (l : Language) (t : Tm) := fixed (plug l.domain t .zero .zero)
def ltAt (l : Language) (t : Tm) := fixed (plug l.left (.var 0) t .zero)
def segment (l : Language) (t : Tm) := ((ltAt l t).arr V).univ
def progBody (l : Language) :=
  (dom l (.var 0)).arr ((segment l (.var 1)).arr V)

def ctx (l : Language) (p : Pred2) (a : Fm) := a = state l p
abbrev Proves (l : Language) (a : Form price) := ND (ctx l) [] a

theorem progress (l : Language) : Proves l (progBody l).univ := by
  have s : Proves l (pol.both (progBody l).univ) := .prior (.ref (fun _ => rfl))
  exact s.right

theorem progress_at (l : Language) (t : Tm) (ht : tw t = 1) (hs : t.size = 1)
    (he : t.shift = t) (hd : Proves l (dom l t)) (h : Proves l (segment l t)) :
    Proves l (pos t ht hs) := by
  have spec : Proves l ((dom l t).arr ((segment l t).arr (pos t ht hs))) := by
    apply ND.spec (progress l) (fun _ => t)
    intro p
    simp only [progBody,Form.arr,Form.univ,segment,ltAt,dom,fixed,V,pos,posAt,inst,
      subst,plug_sub,Tm.subst,lift,tcons,he]
  exact (spec.mp hd).mp h

theorem zero_ordinal (l : Language) : Proves (frame l) O := by
  have E : Proves (frame l) (fixed (eq .one .one)) := .logic (fun _ => .e1 _)
  have hd : Proves (frame l) (dom (frame l) .one) := by
    exact E.inl (b := fixed (disj (eq .one .zero)
      (disj (evenCode .one) (plug l.domain .one .zero .zero))))
  apply progress_at _ .one rfl rfl rfl hd
  apply ND.gen
  apply ND.introH
  let a := fixed (eq .one .one)
  let b := fixed (conj (imp (eq .one .zero) (eq .one (.var 0)))
    (imp (neg (eq .one .zero)) (plug l.left (.var 0) .one .zero)))
  have h : ND (ctx (frame l)) [ltAt (frame l) .one] (a.not.both b) := ND.here
  exact ND.absurd E.more h.left V

theorem one_ordinal (l : Language) : Proves (frame l) Z := by
  have E : Proves (frame l) (fixed (eq .zero .zero)) := .logic (fun _ => .e1 _)
  have hd : Proves (frame l) (dom (frame l) .zero) := by
    exact (E.inl (b := fixed (disj (evenCode .zero) (plug l.domain .zero .zero .zero)))).inr
      (a := fixed (eq .zero .one))
  apply progress_at _ .zero rfl rfl rfl hd
  apply ND.gen
  apply ND.introH
  let a := fixed (eq .zero .one)
  let b := fixed (eq .zero .zero)
  let e := fixed (eq .one (.var 0))
  let c := fixed (imp (neg (eq .zero .zero)) (plug l.left (.var 0) .zero .zero))
  have h : ND (ctx (frame l)) [ltAt (frame l) .zero] (a.not.both ((b.arr e).both c)) :=
    ND.here
  have sub : Proves (frame l) (e.arr (O.arr V)) := by
    apply ND.logic
    intro p
    have he := LogAx.e2 (posAt p (.var 0)) .one (.var 0)
    simp only [posAt,inst,plug_sub,Tm.subst,tcons] at he
    exact he
  exact (sub.more.mp (h.right.left.mp E.more)).mp (zero_ordinal l).more

theorem at_address (l : Language) : Proves (frame l)
    ((fixed (eq (.var 0) (address 0))).arr V).univ := by
  let x := Tm.var 0
  let t := address 0
  let E := fun a b => fixed (eq a b)
  have ax : Proves (frame l) (fixed (eq (.add x .zero) x)).univ := by
    apply ND.prior
    apply Script.pa (Form.cost _)
    intro _
    exact .inl (List.mem_of_getElem (l := PAbasic) (i := 5) (h := by decide) rfl)
  have h : Proves (frame l) (E t .zero) := ax.spec (fun _ => .zero) (fun _ => rfl)
  have sym : Proves (frame l) ((E x t).arr ((E x x).arr (E t x))) :=
    .logic (fun _ => .e2 (eq (.var 0) (.var 1)) x t)
  have trans : Proves (frame l) ((E t .zero).arr ((E t x).arr (E .zero x))) :=
    .logic (fun _ => .e2 (eq (.var 0) (.var 1)) t .zero)
  have sub : Proves (frame l) ((E .zero x).arr (Z.arr V)) := by
    apply ND.logic
    intro p
    have he := LogAx.e2 (posAt p (.var 0)) .zero (.var 0)
    simp only [posAt,inst,plug_sub,Tm.subst,tcons] at he
    exact he
  apply ND.gen
  apply ND.introH
  have rev : ND (ctx (frame l)) [E x t] (E t x) :=
    (sym.more.mp .here).mp (.logic (fun _ => .e1 _))
  exact (sub.more.mp ((trans.mp h).more.mp rev)).mp (one_ordinal l).more

end Peak

theorem peak_script (l : Language) :
    Script price (fun p a => a = state (frame l) p) (fun p => down (frame l) p 0) :=
  (Peak.at_address l).exportScript

end MetaGrowth.Hardy.PA.Upper
