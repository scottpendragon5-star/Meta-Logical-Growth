import MetaGrowth.UpperCover

/-!
# Finite certificates for the comparison guards

A single table u lists proposed predecessor edges. Each listed edge must
supply a route for every decomposition of its upper endpoint. A route may
only cite smaller exponents via entries of this same table (with the two
bottom guards applied). Checking a route never invokes the resulting
comparison formula recursively.

A cut c at time i stands for the entire predecessor set of c. A point
is one additional element. Both are advanced from cuts, never from
points. The arithmetic interpretation of the tables is a parameter.
-/
namespace MetaGrowth.Hardy.PA.Upper.Routes
open Build Fm Compact Peak Segments

structure Tables where
  domain : Fm
  node : Fm
  edge : Fm
  cut : Fm
  point : Fm

def p₀ := origin History.concrete
def E (x y : Tm) := fixed (eq x y)
def tag (t : Tables) (y n u : ℕ) := fixed (plug t.edge (v y) (v n) (v u))
def lower (t : Tables) (e a u : ℕ) :=
  (E (v a) .one).not.both (((E (v a) .zero).arr (E .one (v e))).both
    ((E (v a) .zero).not.arr (tag t e a u)))
def domT (t : Tables) (b : ℕ) := D (system t.domain t.domain t.domain) b

def tower (n a b : ℕ) :=
  (E (v b) .one).both (((E (v (a+1)) (twice (v 0))).both
    (E (v (n+1)) (after (v 0)))).someF)

def link (t : Tables) (n a b : ℕ) :=
  ((E (v n) .zero).arr (E (v b) .one)).both
    ((tower n a b).either (fixed (plug t.node (v n) (v a) (v b))))

def cut (t : Tables) (c : ℕ) (i : Tm) (s : ℕ) := C t.cut c i s
def point (t : Tables) (z : ℕ) (i : Tm) (s : ℕ) := C t.point z i s
def lastPoint (t : Tables) (z c : ℕ) := (domT t c).both (E (v c) (v z))
def moveTo (t : Tables) (last : Bool) (z e c : ℕ) :=
  if last then lastPoint t z c else link t z e c

def seed (t : Tables) (s b : ℕ) :=
  (((cut t 0 .zero (s+1)).arr (E (v 0) (v (b+1)))).univ).both
    (point t 0 .zero (s+1)).not.univ

def cause (t : Tables) (last : Bool) (s i z a u : ℕ) :=
  ((lower t 1 (a+2) (u+2)).both
    ((cut t 0 (v (i+2)) (s+2)).both (moveTo t last (z+2) 1 0))).someF.someF

def moves (t : Tables) (last : Bool) (s a u : ℕ) :=
  let table := if last then t.point else t.cut
  ((C table 0 (.add (v 1) .one) (s+2)).arr
    (cause t last (s+2) 1 0 (a+2) (u+2))).univ.univ

def route (t : Tables) (s y b a u : ℕ) :=
  (seed t s b).both ((moves t false s a u).both ((moves t true s a u).both
    (point t (y+1) (v 0) (s+1)).someF))

def plan (t : Tables) (y b a u : ℕ) :=
  (lastPoint t y b).either (route t 0 (y+1) (b+1) (a+1) (u+1)).someF

def test (t : Tables) (y n a b u : ℕ) :=
  (tag t y n u).arr ((link t n a b).arr (plan t y b a u))

def checker (t : Tables) := ((test t 3 2 1 0 4).univ.univ.univ.univ).val p₀
def valid (t : Tables) (u : ℕ) := fixed (plug (checker t) (v u) .zero .zero)

def certified (t : Tables) (y n : ℕ) :=
  ((valid t 0).both (tag t (y+1) (n+1) 0)).someF

def raw (t : Tables) := (certified t 0 1).val p₀
def core (t : Tables) := system t.domain (raw t) t.node

def reach (t : Tables) (y b a : ℕ) :=
  (lastPoint t y b).either
    ((link t 0 (a+1) (b+1)).both (L (core t) (y+1) 0)).someF

def lang (t : Tables) := system t.domain (raw t) ((reach t 0 1 2).val p₀)

def stage (t : Tables) (z : ℕ) (i : Tm) (s : ℕ) :=
  (point t z i s).either
    ((cut t 0 i.shift (s+1)).both (L (core t) (z+1) 0)).someF

def stages (t : Tables) := (stage t 0 (v 1) 2).val p₀

scoped macro "route_simp" : tactic => `(tactic|
  (simp only [Form.up,Form.arr,Form.not,Form.both,Form.either,Form.someF,Form.univ,
    certified,valid,test,plan,route,seed,moves,cause,moveTo,lower,tag,lastPoint,domT,
    stage,reach,link,tower,twice,after,cut,point,E,D,L,R,C,fixed,v,inst,shift,subst,
    uncovered,included,baseCase,reject,Segments.start,advance,
    plug_sub,Tm.subst,lift,tcons,Tm.shift, Bool.false_eq_true,↓reduceIte,
    Nat.add_assoc] <;> try rfl))

scoped macro "route_at " n:num : tactic => `(tactic|
  (apply localAt $n (by simp)
   apply Form.ext
   intro x
   simp only [List.map_cons,List.map_nil,List.getElem_cons_zero,List.getElem_cons_succ] <;> route_simp))

theorem stage_eq (t : Tables) (z : ℕ) (i : Tm) (s : ℕ) :
    C (stages t) z i s = stage t z i s := by
  apply Form.ext; intro x
  unfold C stages fixed
  change plug _ _ _ _ = _
  unfold plug at *
  route_simp

theorem left_eq (t : Tables) (y n : ℕ) :
    L (lang t) y n =
    ((E (v n) .one).not.both (((E (v n) .zero).arr (E .one (v y))).both
      ((E (v n) .zero).not.arr (certified t y n)))) := by
  apply Form.ext; intro x
  change leftGuard (v y) (v n) (plug (raw t) (v y) (v n) .zero) = _
  have h : plug (raw t) (v y) (v n) .zero = (certified t y n).val x := by
    unfold raw plug
    route_simp
  rw [h]; rfl

def branch (t : Tables) (y b a : ℕ) :=
  (E (v b) .one).both (((E (v (a+1)) (twice (v 0))).both
    ((E (v 0) (after (v 1))).both (L (core t) (y+2) 0)).someF).someF)

theorem right_eq (t : Tables) (y b a : ℕ) :
    R (lang t) y b a = (branch t y b a).either (reach t y b a) := by
  apply Form.ext; intro x
  change disj _ (plug ((reach t 0 1 2).val p₀) (v y) (v b) (v a)) = _
  have h : plug ((reach t 0 1 2).val p₀) (v y) (v b) (v a) = (reach t y b a).val x := by
    unfold plug
    route_simp
  rw [h]
  unfold branch
  simp only [disj,conj,exs,Form.either,Form.arr,Form.not,Form.both,Form.someF,Form.univ,
    fixed,E,L,towerCase,subst,plug_sub,Tm.subst,lift,tcons,Tm.shift,twice,after,v]
  rfl

end MetaGrowth.Hardy.PA.Upper.Routes
