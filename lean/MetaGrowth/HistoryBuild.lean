import MetaGrowth.HistoryTable

/-!
# Finite certificates for Hardy runs

Build the finite set of obligations first. Any sufficiently large box and
any table containing that set will justify its members. At the end we
choose a table with no further entries inside the box.
-/
namespace MetaGrowth.Hardy.PA.History
open CE

def justified (b d w : ℕ) : Fact → Prop
  | .copy e a t c =>
      (a = 0 ∧ t = c) ∨ ∃ j < b, ∃ u < b, a = j+1 ∧ node c e u ∧ row d w 2 e j t u
  | .pred a x c =>
      ∃ e < b, ∃ t < b, node a e t ∧
        ((e = 1 ∧ c = t) ∨
         (∃ r < b, node e 1 r ∧ x+1 < b ∧ row d w 2 r (x+1) t c) ∨
         (∃ f < b, ∃ r < b, ∃ v < b, node e f r ∧ f ≠ 1 ∧ row d w 1 e x v 0 ∧ node c v t))
  | .eval a x y =>
      (a = 1 ∧ x = y) ∨ ∃ e < b, ∃ t < b, node a e t ∧
        ((e = 1 ∧ x+1 < b ∧ row d w 0 t (x+1) y 0) ∨
         (∃ c < b, e ≠ 1 ∧ row d w 1 a x c 0 ∧ row d w 0 c x y 0))

def covers (s : Finset Fact) (d w : ℕ) := ∀ f ∈ s, recorded d w f

def Can (r : Fact) := ∃ (s : Finset Fact) (n : ℕ), r ∈ s ∧
  ∀ b ≥ n, ∀ d w, covers s d w → ∀ f ∈ s, justified b d w f

theorem leaf (r : Fact) (h : ∀ b d w, justified b d w r) : Can r := by
  refine ⟨{r},0,by simp,fun b _ d w _ f hf => ?_⟩
  rw [Finset.mem_singleton.mp hf]
  exact h b d w

theorem join {p q : Fact} (hp : Can p) (hq : Can q) (r : Fact) (m : ℕ)
    (h : ∀ b ≥ m, ∀ d w, recorded d w p → recorded d w q → justified b d w r) :
    Can r := by
  obtain ⟨s,n,hs,as⟩ := hp
  obtain ⟨t,k,ht,at'⟩ := hq
  refine ⟨insert r (s ∪ t),n+k+m,by simp,fun b hb d w hw f hf => ?_⟩
  have cs : covers s d w := fun u hu => hw u (by simp [hu])
  have ct : covers t d w := fun u hu => hw u (by simp [hu])
  simp only [Finset.mem_insert,Finset.mem_union] at hf
  rcases hf with rfl|hf|hf
  · exact h _ (by omega) d w (cs _ hs) (ct _ ht)
  · exact as b (by omega) _ _ cs f hf
  · exact at' b (by omega) _ _ ct f hf

theorem extend {p : Fact} (hp : Can p) (r : Fact) (m : ℕ)
    (h : ∀ b ≥ m, ∀ d w, recorded d w p → justified b d w r) :
    Can r := join hp hp r m (fun b hb d w a _ => h b hb d w a)

def consCode (e t : ℕ) := 2 * key e t + 3
theorem cons_node (e t : ℕ) : node (consCode e t) e t := .inr (.inr rfl)

theorem build_copy {e t : ℕ} {α : CE} {r : List CE}
    (de : Den e α) (dt : Den t (mk r)) (j : ℕ) :
    ∃ c, Den c (mk (List.replicate j α ++ r)) ∧ Can (.copy e j t c) := by
  induction j with
  | zero => exact ⟨t,dt,leaf _ (fun _ _ _ => Or.inl ⟨rfl,rfl⟩)⟩
  | succ j ih =>
    obtain ⟨u,du,hu⟩ := ih
    rw [List.replicate_succ,List.cons_append]
    exact ⟨consCode e u,.cell (cons_node _ _) de du,
      extend hu _ (j+u+1) fun _ _ _ _ h =>
        Or.inr ⟨j,by omega,u,by omega,rfl,cons_node _ _,h⟩⟩

theorem build_pred {a : ℕ} {α : CE} (da : Den a α) (x : ℕ) (ha : a ≠ 1) :
    ∃ c, Den c (P x α) ∧ Can (.pred a x c) := by
  induction da with
  | nil => contradiction
  | @cell a e t β r hn de dt ih _ =>
    cases de with
    | nil =>
      rw [P]
      refine ⟨t,dt,{.pred a x t},t+2,by simp,fun b hb _ _ _ q hq => ?_⟩
      rw [Finset.mem_singleton.mp hq]
      exact ⟨1,by omega,t,by omega,hn,Or.inl ⟨rfl,rfl⟩⟩
    | @cell e f s γ l he df ds =>
      by_cases hf : f = 1
      · subst f
        obtain rfl := at_nil df
        obtain ⟨c,dc,hc⟩ := build_copy ds dt (x+1)
        rw [P]
        exact ⟨c,dc,extend hc _ (e+t+s+x+2) fun _ _ _ _ h =>
          ⟨e,by omega,t,by omega,hn,Or.inr (Or.inl ⟨s,by omega,he,by omega,h⟩)⟩⟩
      · obtain ⟨z,zs,rfl⟩ := nonempty df hf
        obtain ⟨v,dv,hv⟩ := ih (fun h => by subst e; exact no_cell he)
        rw [P]
        exact ⟨consCode v t,.cell (cons_node _ _) dv dt,
          extend hv _ (e+t+f+s+v+1) fun _ _ _ _ h =>
            ⟨e,by omega,t,by omega,hn,Or.inr (Or.inr
              ⟨f,by omega,s,by omega,v,by omega,he,hf,h,cons_node _ _⟩)⟩⟩

theorem build_eval {a : ℕ} {α : CE} (da : Den a α) (x : ℕ) :
    Can (.eval a x (H α x)) := by
  induction ho : val α using WellFoundedLT.induction generalizing α a x with
  | ind o ih =>
    cases da with
    | nil => rw [H_zero]; exact leaf _ (fun _ _ _ => Or.inl ⟨rfl,rfl⟩)
    | @cell a e t β r hn de dt =>
      have hlt : val (P x (mk (β :: r))) < o := ho ▸ val_P_lt x β r
      by_cases he : e = 1
      · subst e
        obtain rfl := at_nil de
        rw [P] at hlt
        rw [H_succ]
        exact extend (ih _ hlt dt (x+1) rfl) _ (t+x+2) fun _ _ _ _ h =>
          Or.inr ⟨1,by omega,t,by omega,hn,Or.inl ⟨rfl,by omega,h⟩⟩
      · obtain ⟨z,zs,rfl⟩ := nonempty de he
        obtain ⟨c,dc,hc⟩ := build_pred (.cell hn de dt) x (fun h => by subst a; exact no_cell hn)
        rw [H_lim]
        exact join hc (ih _ hlt dc x rfl) _ (e+t+c+1) fun _ _ _ _ h g =>
          Or.inr ⟨e,by omega,t,by omega,hn,Or.inr ⟨c,by omega,he,h,g⟩⟩

end MetaGrowth.Hardy.PA.History
