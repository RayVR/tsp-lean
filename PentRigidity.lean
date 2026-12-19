import PentTreePrice
import PentRotate
import FourFeasible

/-!
# Feasibility and rigidity after the replacement

Each proper cut in the new graph has weight two or more.
The selected rotation keeps the tight cuts that enforce rigidity on the squares.
-/

namespace SquareAxes
open Finset FractionalCuts Pent
variable {I T V : Type} [Fintype V] [DecidableEq V]
    {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {p : Fin 5 → V} {x : V → V → ℝ}

/-- A proper cut can be constant on the initial cities only if it separates new vertices. -/
private theorem OnePentagon.expand_cut (h : OnePentagon v t p x) (f : V ⊕ Fin 4 → Bool)
    (hf : PathSubtour.Nonconstant f) : 2 ≤ price (expand p x) f := by
  rw [price_expand]
  let g : V → Bool := fun u => f (.inl u)
  let d : Fin 4 → Bool := fun i => f (.inr i)
  change 2 ≤ price x g + ((tree (g ∘ p) d : ℝ) - (cost (g ∘ p) : ℝ)) / 2
  by_cases hg : PathSubtour.Nonconstant g
  · have hd : (cost (g ∘ p) : ℝ) ≤ tree (g ∘ p) d := by exact_mod_cast dominates _ _
    linarith [h.price_ge hg]
  have hsame (u w : V) : g u = g w := by
    by_contra he
    exact hg ⟨u,w,he⟩
  let c := g (p 0)
  have hd : ∃ i, d i ≠ c := by
    by_contra! hn
    have hconst : ∀ z, f z = c := by
      rintro (u|i)
      · exact hsame u (p 0)
      · exact hn i
    obtain ⟨u,w,hw⟩ := hf
    exact hw ((hconst u).trans (hconst w).symm)
  have he : g ∘ p = fun _ => c := funext fun i => hsame (p i) (p 0)
  have hzero : price x g = 0 := by
    have hg (i : V) : g i = c := hsame i (p 0)
    simp [price,objective,hg]
  have hd' : (4 : ℝ) ≤ tree (fun _ => c) d := by exact_mod_cast extra c d hd
  rw [he,hzero]
  simp only [cost,side,↓reduceIte,sum_const_zero,Nat.cast_zero]
  linarith

theorem OnePentagon.expand_feasible (h : OnePentagon v t p x) :
    SubtourFeasible (expand p x) := by
  refine ⟨h.expand_symm,h.expand_diag,h.expand_nn,
    TightChain.degree_eq_two_of_row_sum h.expand_diag h.expand_rows,?_⟩
  intro S hs hne
  obtain ⟨u,hu⟩ := hs
  obtain ⟨w,hw⟩ := not_forall.mp (mt eq_univ_of_forall hne)
  have hf := h.expand_cut (fun z => decide (z ∈ S)) ⟨u,w,by simp [hu,hw]⟩
  change 2 ≤ objective (CutObjectives.delta S) (expand p x) at hf
  rwa [CutObjectives.objective_delta h.expand_symm] at hf

private theorem preserve_price (x : V → V → ℝ) {f : V → Bool} (he : preserves (f ∘ p)) :
    ∃ g : V ⊕ Fin 4 → Bool, price (expand p x) g = price x f ∧
      ∀ i, view (squares v) g i = view v f i := by
  obtain ⟨d,hd⟩ := he
  refine ⟨Sum.elim f d,?_,fun _ => rfl⟩
  rw [price_expand]
  change price x f + ((tree (f ∘ p) d : ℝ) - (cost (f ∘ p) : ℝ)) / 2 = _
  rw [hd,sub_self,zero_div,add_zero]

private theorem OnePentagon.expand_partner (h : OnePentagon v t p x)
    {i j : I} (he : Partner v x i j) :
    Partner (squares v) (expand p x) i j := by
  classical
  obtain ⟨a,b,hne,f,hf,hi,hj⟩ := he
  have hcost := h.two_cost f hne
  rw [hi.share_eq,hj.share_eq,hf] at hcost
  have hz : cost (f ∘ p) = 0 := by
    have hh : (cost (f ∘ p) : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (cost (f ∘ p))]
    exact_mod_cast hh
  have hs : small (f ∘ p) := ⟨0,f (p 0),fun k _ => cost_zero hz k 0⟩
  obtain ⟨g,hg,hv⟩ := preserve_price (v := v) x (small_preserves hs)
  exact ⟨a,b,hne,g,hg.trans hf,by rwa [hv],by rwa [hv]⟩

theorem OnePentagon.expand_rigid (h : OnePentagon v t p x) (hr : Rigid v x)
    (hp : ∀ i, Pinned v x i → ∃ f, Pins v x i f ∧ preserves (f ∘ p)) :
    Rigid (squares v) (expand p x) := by
  intro i
  rcases hr i with ⟨j,k,hne,hj,hk⟩ | ⟨j,hj,hpin⟩
  · exact .inl ⟨j,k,hne,h.expand_partner hj,h.expand_partner hk⟩
  obtain ⟨f,⟨hf,hj',hk⟩,he⟩ := hp j hpin
  obtain ⟨g,hg,hv⟩ := preserve_price (v := v) x he
  refine .inr ⟨j,hj.imp_right h.expand_partner,g,hg.trans hf,by rwa [hv],?_⟩
  intro k hne
  rw [hv]
  exact hk k hne

#print axioms OnePentagon.expand_feasible
#print axioms OnePentagon.expand_rigid

end SquareAxes
