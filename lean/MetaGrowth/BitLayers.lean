import MetaGrowth.BitSchedule

/-! Bounded physical layers. Each fragment stops at raw cache hits.
The two chains of cache entries go in opposite physical directions. -/
namespace MetaGrowth.Hardy.PA.Dag.Bits
open Node Build Upper Compact Fm Finset
open scoped Classical
noncomputable section

def residual (s : List Node) : Node → ℕ
  | term t => tcst s t
  | formula a => fcst s a

theorem residual_step (s : List Node) (x : Node) (h : x ∉ s) :
    label x < residual s x + 1 ∧ 0 < residual s x ∧
    ∀ y ∈ args x, residual s y < residual s x := by
  cases x with
  | term t =>
    cases t with
    | var i =>
      have := Nat.log2_le_self i
      simp [args,label,residual,tcst,h]; omega
    | zero | one => simp [args,label,residual,tcst,h]
    | add | mul =>
      simp only [args,label,List.mem_cons,List.not_mem_nil,or_false,residual,tcst,ite_eq_right h]
      exact ⟨by omega,by omega,by rintro y (rfl|rfl) <;> dsimp only <;> omega⟩
  | formula a =>
    cases a with
    | neg | all =>
      simp only [args,label,List.mem_cons,List.not_mem_nil,or_false,residual,fcst,ite_eq_right h]
      exact ⟨by omega,by omega,by rintro y rfl; dsimp only; omega⟩
    | eq | lt | imp | ball =>
      simp only [args,label,List.mem_cons,List.not_mem_nil,or_false,residual,fcst,ite_eq_right h]
      exact ⟨by omega,by omega,by rintro y (rfl|rfl) <;> dsimp only <;> omega⟩

def frag (s : List Node) : ℕ → Node → Finset Node
  | 0, _ => ∅
  | k+1, x => if x ∈ s then ∅ else
      insert x ((args x).toFinset.biUnion (frag s k))

theorem frag_size (s : List Node) (k : ℕ) (x : Node) :
    (frag s k x).card ≤ 3^k := by
  induction k generalizing x with
  | zero => simp [frag]
  | succ k ih =>
    rw [frag,pow_succ]
    split
    · simp
    have u := (args x).toFinset_card_le.trans (arity x)
    have v := Nat.one_le_pow k 3 (by decide)
    refine (card_insert_le _ _).trans ?_
    have w := card_biUnion_le.trans (sum_le_card_nsmul (args x).toFinset (fun y => (frag s k y).card) (3^k)
      (fun y _ => ih y))
    change _ ≤ (args x).toFinset.card * 3^k at w
    have := Nat.mul_le_mul_right (3^k) u
    omega

theorem hit {s : List Node} {k : ℕ} {x : Node} (h : residual s x ≤ k) :
    x ∈ frag s k x ∨ x ∈ s := by
  by_cases e : x ∈ s
  · exact .inr e
  have := (residual_step s x e).2.1
  cases k with
  | zero => omega
  | succ k => simp [frag,e]

theorem frag_local {s : List Node} {k : ℕ} {x : Node} (h : residual s x ≤ k)
    (a : Node) (ha : a ∈ frag s k x) :
    label a ≤ k ∧ ∀ y ∈ args a, y ∈ frag s k x ∨ y ∈ s := by
  induction k generalizing x with
  | zero => simp [frag] at ha
  | succ k ih =>
    rw [frag] at ha ⊢
    split at ha
    · simp at ha
    rename_i e
    rw [ite_eq_right e]
    obtain ⟨l,_,b⟩ := residual_step s x e
    rcases mem_insert.mp ha with rfl|hm
    · refine ⟨by omega,fun y hy => ?_⟩
      exact (hit (show residual s y ≤ k by have := b y hy; omega)).imp_left fun m =>
        mem_insert_of_mem (mem_biUnion.mpr ⟨y,List.mem_toFinset.mpr hy,m⟩)
    · obtain ⟨z,hz,hv⟩ := mem_biUnion.mp hm
      have := b z (List.mem_toFinset.mp hz)
      obtain ⟨u,v⟩ := ih (by omega) hv
      exact ⟨by omega,fun y hy => (v y hy).imp_left fun m =>
        mem_insert_of_mem (mem_biUnion.mpr ⟨z,hz,m⟩)⟩

def here (n C j : ℕ) := level n (j/C)
def lane (n C j : ℕ) := (if j/C ≤ n+2 then 0 else C) + j%C

theorem lane_lt {C : ℕ} (hC : 0 < C) (n j : ℕ) : lane n C j < 2*C := by
  have := Nat.mod_lt j hC
  unfold lane; split <;> omega

theorem lane_inj {n C i j : ℕ} (hc : 0 < C) (hi : i < (2*n+5)*C) (hj : j < (2*n+5)*C)
    (h : here n C i = here n C j) (e : lane n C i = lane n C j) : i = j := by
  have := Nat.mod_lt i hc
  have := Nat.mod_lt j hc
  have := (Nat.div_lt_iff_lt_mul hc).mpr hi
  have := (Nat.div_lt_iff_lt_mul hc).mpr hj
  unfold here level at h
  unfold lane at e
  have u : i/C = j/C ∧ i%C = j%C := by split_ifs at e <;> omega
  have v := Nat.mod_add_div i C
  rw [u.1,u.2,Nat.mod_add_div] at v
  exact v.symm

def atLayer (p : Book) (n C k : ℕ) := (range p.L).filter (fun j => here n C j = k)

theorem line_count {n C : ℕ} {p : Book} (hc : 0 < C) (h : p.L ≤ (2*n+5)*C) (k : ℕ) :
    (atLayer p n C k).card ≤ 2*C := by
  rw [← card_range (2*C)]
  apply card_le_card_of_injOn (lane n C) (fun j _ => mem_range.mpr (lane_lt hc n j))
  intro i hi j hj e
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,d⟩ := mem_filter.mp hj
  exact lane_inj hc ((mem_range.mp a).trans_le h) ((mem_range.mp c).trans_le h) (b.trans d.symm) e

def pred (l : Language) (k : ℕ) := formula (predAt l (k-1)).val
def digit (n k : ℕ) := term (num (n+1-k))
def prev (l : Language) (k : ℕ) := if 2 ≤ k then [pred l (k-1)] else []
def after (n k : ℕ) := if k ≤ n then [digit n (k+1)] else []

theorem pred_bound (l : Language) :
    ∃ d, ∀ k, residual (prev l k) (pred l k) ≤ d ∧ pred l k ∉ prev l k := by
  obtain ⟨d,h⟩ := cached_step l Tm.var
  refine ⟨d+wt (origin l).val,fun k => ?_⟩
  match k with
  | 0 | 1 => exact ⟨(tree_formula [] (origin l).val).trans (Nat.le_add_left _ _),by simp [prev]⟩
  | k+2 =>
    have e : prev l (k+2) = [formula (predAt l k).val] := by simp [prev,pred]
    rw [e]
    have u := h (predAt l k) [formula (predAt l k).val] List.mem_cons_self
    dsimp only at u
    rw [identity_sub] at u
    refine ⟨u.trans (Nat.le_add_right _ _),?_⟩
    change formula (step (syntaxData l) (predAt l k).val) ∉ [_]
    simp only [List.mem_singleton,Node.formula.injEq]
    intro eq
    have v := congrArg Fm.size eq
    simp only [step,bind5,pick,exs,conj,disj,Fm.size] at v
    omega

theorem digit_bound (n k : ℕ) :
    residual (after n k) (digit n k) ≤ 2 ∧ digit n k ∉ after n k := by
  unfold after digit
  split
  · rw [show n+1-(k+1) = n-k by omega,show n+1-k = (n-k)+1 by omega]
    constructor
    · rw [residual,num,tcst]
      split
      · omega
      · rw [term_hit List.mem_cons_self]
        have := tree_term [term (num (n-k))] .one
        rw [tw] at this
        omega
    · simp only [List.mem_singleton,Node.term.injEq]
      intro e
      have := congrArg tw e
      rw [num_weight,num_weight] at this
      omega
  · rw [show n+1-k = 0 by omega]
    exact ⟨(tree_term _ _).trans (by rw [num_weight]; decide),by simp⟩


def Near (S : ℕ → Finset Node) (n k : ℕ) (x : Node) :=
  ∃ i ≤ n+2, gap k i ≤ 1 ∧ x ∈ S i

structure Layers (p : Book) (n C W : ℕ) (S : ℕ → Finset Node) : Prop where
  positive : 0 < C
  count : p.L ≤ (2*n+5)*C
  space : 2*C ≤ W
  bound : ∀ k ≤ n+2, (S k).card ≤ W
  labels : ∀ k ≤ n+2, ∀ x ∈ S k, label x ≤ W
  edges : ∀ k ≤ n+2, ∀ x ∈ S k, ∀ y ∈ args x, Near S n k y
  roots : ∀ j < p.L, Near S n (here n C j) (formula (p.line j))

theorem here_le (n C j : ℕ) : here n C j ≤ n+2 := by unfold here level; omega

theorem layers :
    ∃ C W : ℕ, ∀ n, ∃ (p : Book) (S : ℕ → Finset Node),
      Eligible (History.delta n) p ∧ Reaches (History.delta n) n ∧ Layers p n C W S := by
  let l := Upper.Routes.lang Upper.Routes.records
  obtain ⟨C,hC,run⟩ := schedule (l := l) Upper.verified_scripts
  obtain ⟨d,hd⟩ := pred_bound l
  let W := 2*C+d+(3^d+3^2+2*C*3^C)
  have big : 2*C+d ≤ W := Nat.le_add_right _ _
  refine ⟨C,W,fun n => ?_⟩
  obtain ⟨p,hp,last,cost,cs⟩ := run n
  let P := fun k => frag (prev l k) d (pred l k)
  let D := fun k => frag (after n k) 2 (digit n k)
  let F := fun k j => frag (cache l n k) C (formula (p.line j))
  let S := fun k => P k ∪ D k ∪ (atLayer p n C k).biUnion (F k)
  have pm (k) : pred l k ∈ S k := mem_union_left _ (mem_union_left _
    ((hit (hd k).1).resolve_right (hd k).2))
  have dm (k) : digit n k ∈ S k := mem_union_left _ (mem_union_right _
    ((hit (digit_bound n k).1).resolve_right (digit_bound n k).2))
  have cm (k) (hk : k ≤ n+2) (x) (hx : x ∈ cache l n k) : Near S n k x := by
    simp only [cache,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · refine ⟨k-1,by omega,by unfold gap; omega,?_⟩
      simpa only [pred,Nat.sub_sub] using pm (k-1)
    · refine ⟨max k 1,by omega,by unfold gap; omega,?_⟩
      simpa only [digit,show n+1-max k 1 = n-(k-1) by omega] using dm (max k 1)
  have localF (k j) (hj : j ∈ atLayer p n C k) :
      residual (cache l n k) (formula (p.line j)) ≤ C := by
    obtain ⟨u,e⟩ := mem_filter.mp hj
    rw [← e]
    exact cs _ (mem_range.mp u)
  have ok (k) (hk : k ≤ n+2) (x) (hx : x ∈ S k) :
      label x ≤ W ∧ ∀ y ∈ args x, Near S n k y := by
    have same (y) (hy : y ∈ S k) : Near S n k y := ⟨k,hk,by simp [gap],hy⟩
    rcases mem_union.mp hx with a|a
    · rcases mem_union.mp a with b|b
      · obtain ⟨u,v⟩ := frag_local (hd k).1 x b
        refine ⟨by omega,fun y hy => ?_⟩
        rcases v y hy with e|e
        · exact same y (mem_union_left _ (mem_union_left _ e))
        unfold prev at e
        split at e
        · rw [List.mem_singleton.mp e]
          exact ⟨k-1,by omega,by unfold gap; omega,pm _⟩
        · simp at e
      · obtain ⟨u,v⟩ := frag_local (digit_bound n k).1 x b
        refine ⟨by omega,fun y hy => ?_⟩
        rcases v y hy with e|e
        · exact same y (mem_union_left _ (mem_union_right _ e))
        unfold after at e
        split at e
        · rw [List.mem_singleton.mp e]
          exact ⟨k+1,by omega,by unfold gap; omega,dm _⟩
        · simp at e
    · obtain ⟨j,hj,b⟩ := mem_biUnion.mp a
      obtain ⟨u,v⟩ := frag_local (localF k j hj) x b
      refine ⟨by omega,fun y hy => ?_⟩
      exact (v y hy).elim (fun e => same y (mem_union_right _
        (mem_biUnion.mpr ⟨j,hj,e⟩))) (cm k hk y)
  obtain ⟨hδ,hv,_,hw,_⟩ := Upper.explicit_family.2 n
  refine ⟨p,S,⟨hδ,hv,hp,last⟩,fun z hz => (hw z hz).le,by omega,cost,by omega,?_,
    fun k hk x hx => (ok k hk x hx).1,fun k hk x hx => (ok k hk x hx).2,?_⟩
  · intro k _
    have a : (P k).card ≤ 3^d := frag_size _ _ _
    have b : (D k).card ≤ 3^2 := frag_size _ _ _
    have c : ((atLayer p n C k).biUnion (F k)).card ≤ (atLayer p n C k).card * 3^C :=
      card_biUnion_le.trans (sum_le_card_nsmul _ _ (3^C) (fun j _ => frag_size _ _ _))
    have := Nat.mul_le_mul_right (3^C) (line_count (by omega) cost k)
    refine (card_union_le _ _).trans ?_
    have := card_union_le (P k) (D k)
    unfold W; omega
  · intro j hj
    let k := here n C j
    have m : j ∈ atLayer p n C k := mem_filter.mpr ⟨mem_range.mpr hj,rfl⟩
    rcases hit (localF k j m) with e|e
    · exact ⟨k,here_le _ _ _,by simp [gap,k],mem_union_right _ (mem_biUnion.mpr ⟨j,m,e⟩)⟩
    · exact cm k (here_le _ _ _) _ e

end
end MetaGrowth.Hardy.PA.Dag.Bits
