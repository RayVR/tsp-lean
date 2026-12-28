import ThirdCuts.Tree
import ManyPairs.LiftEven
import RepairTours
import ChosenQuotient
import TightMerges

/-!
# Nine tours for weights in thirds on a binary tree of tight cuts

Each contact copy occurs in exactly four of the nine connected even subgraphs.
One shortcut of each subgraph suffices for all symmetric metrics.
-/

namespace RailBridge.ThirdCuts
open Finset CutParityLaw TreeBalance FractionalCuts TSPRealTours
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x : V → V → ℝ} {o : V}

/-- Each edge copy occurs at most once in each walk and four times in total. -/
theorem nine_walks (hl : ∀ e, (g e).1 ≠ (g e).2)
    (T : BinTree V) (ht : T.DisjointSubtrees) (ho : T.leaves = {o}ᶜ)
    (h : ∀ S ∈ T.subtrees, (rim g S).card = 6) :
    ∃ W : Fin 9 → Finset E, (∀ r, Connected g (W r)) ∧ (∀ r, EvenState g (W r)) ∧
      ∀ e, copies W e = 4 := by
  have hh := tree T ht h
  rw [ho] at hh
  obtain ⟨m,hm⟩ := hh.close
  let W (r : Row) := univ.filter fun e => m e r = true
  have hw (r e) : e ∈ W r ↔ m e r = true := by simp [W]
  refine ⟨W,?_,?_,?_⟩
  · intro r f hf u v
    exact hm.span r f (fun e _ he => hf e ((hw _ _).mpr he)) u (mem_univ _) v (mem_univ _)
  · intro r
    apply Paired.even_of_even_degrees
    intro v
    have he : W r ∩ Paired.star g v = (rim g {v}).filter fun e => m e r = true := by
      ext e
      by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v <;>
        simp [Paired.star,hw,h₁,h₂]
    rw [he,card_filter]
    have hh : (∑ e ∈ rim g {v}, if m e r = true then 1 else (0 : ℕ)) =
      ∑ e ∈ rim g {v}, (m e r).toNat :=
      sum_congr rfl fun e _ => by cases m e r <;> rfl
    rw [hh]
    exact hm.even v (mem_univ _) r
  intro e
  have he : e ∈ rim g {(g e).1} := by simp [Ne.symm (hl e)]
  apply Eq.trans _ (hm.four (g e).1 (mem_univ _) e he)
  unfold copies
  exact sum_congr rfl fun r _ => by simp only [hw]; cases m e r <;> rfl

variable [Nontrivial V]

theorem graph_tours (hl : ∀ e, (g e).1 ≠ (g e).2)
    (T : BinTree V) (ht : T.DisjointSubtrees) (ho : T.leaves = {o}ᶜ)
    (h : ∀ S ∈ T.subtrees, (rim g S).card = 6) (r : V) :
    ∃ l : Fin 9 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ j, pathCost c r (l j) r) ≤ 4 * ∑ e, c (g e).1 (g e).2 := by
  obtain ⟨W,hc,he,hf⟩ := nine_walks hl T ht ho h
  choose l htour hcost using fun j =>
    parity_completion_tour r (F := ∅) (he j) (by simpa using hc j)
  refine ⟨l,htour,fun c hs hz htri => ?_⟩
  calc
    _ ≤ ∑ j, ∑ e ∈ W j, c (g e).1 (g e).2 :=
      sum_le_sum fun j _ => by simpa using hcost j c hs hz htri
    _ = _ := by
      rw [copies_price W (fun e => c (g e).1 (g e).2),mul_sum]
      simp only [hf,Nat.cast_ofNat]

omit [Nontrivial V] in
/-- The tree contains all cities except the single external city. -/
theorem nine_tours (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ k : ℕ, 3 * x i j = (k : ℝ)) (T : BinTree V)
    (ht : T.DisjointSubtrees) (ho : T.leaves = {o}ᶜ)
    (h : ∀ S ∈ T.subtrees, cutWeight x S = 2) (r : V) :
    ∃ l : Fin 9 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ j, pathCost c r (l j) r) ≤ 12 * objective c x := by
  haveI : Nontrivial V := subtourFeasible_nontrivial hx r
  have hscale (i j) : ∃ k : ℕ, ((6 : ℕ) : ℝ) * x i j = 2 * (k : ℝ) := by
    obtain ⟨k,hk⟩ := hh i j
    exact ⟨k,by push_cast; linarith⟩
  obtain ⟨D,_,f,hf,_,_,rfl⟩ := graph_representation hx 6 (by decide) hscale
  classical
  have hd (S) (hs : S ∈ T.subtrees) : (rim f S).card = 6 := by
    have ha := h S hs
    rw [graphPoint_cut,← rim_card] at ha
    push_cast at ha
    exact_mod_cast (show ((rim f S).card : ℝ) = 6 by linarith)
  obtain ⟨l,hl,hw⟩ := graph_tours hf T ht ho hd r
  refine ⟨l,hl,fun c hs hz htri => (hw c hs hz htri).trans_eq ?_⟩
  rw [graphPoint_cost _ _ c hs]
  push_cast
  ring

#print axioms nine_walks
#print axioms nine_tours

omit [Nontrivial V] in
theorem tight_tree (hx : SubtourFeasible x) (h : HasStrictCycleCuts x)
    {S : Finset V} (hs : IsTightCut x S) :
    ∃ T : BinTree V, T.DisjointSubtrees ∧ T.leaves = S ∧
      ∀ A ∈ T.subtrees, cutWeight x A = 2 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hn' : S.card ≤ 1
    · obtain ⟨v,rfl⟩ := card_eq_one.mp (hn'.antisymm (card_pos.mpr hs.1))
      refine ⟨.leaf v,trivial,rfl,?_⟩
      simpa only [BinTree.subtrees,mem_singleton,forall_eq] using hs.2.2
    obtain ⟨U,W,hu,hw,hu',hw',he⟩ := h S hs (by omega)
    obtain ⟨A,B,ha,hb,hd,hc⟩ := exists_disjoint_tight_split hx hu hw hu' hw' he
    have hab := card_union_of_disjoint hd
    rw [hc] at hab
    obtain ⟨L,hl,hl',tl⟩ := ih A.card (by have := card_pos.mpr hb.1; omega) ha rfl
    obtain ⟨R,hr,hr',tr⟩ := ih B.card (by have := card_pos.mpr ha.1; omega) hb rfl
    refine ⟨.node L R,?_,?_,?_⟩
    · rw [BinTree.DisjointSubtrees,hl',hr']
      exact ⟨hd,hl,hr⟩
    · rwa [BinTree.leaves,hl',hr']
    intro F hf
    rw [BinTree.subtrees,hl',hr',hc,mem_insert,mem_union] at hf
    rcases hf with rfl | hF | hF
    · exact hs.2.2
    · exact tl _ hF
    exact tr _ hF

omit [Nontrivial V] in
/-- The strict cycle-cut condition provides such a tree at any root. -/
theorem cycle_nine_tours (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ k : ℕ, 3 * x i j = (k : ℝ)) (h : HasStrictCycleCuts x) (r : V) :
    ∃ l : Fin 9 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ j, pathCost c r (l j) r) ≤ 12 * objective c x := by
  haveI : Nontrivial V := subtourFeasible_nontrivial hx r
  obtain ⟨v,hv⟩ := exists_ne r
  obtain ⟨T,ht,ho,htc⟩ := tight_tree hx h
    (isTightCut_compl hx.symm (isTightCut_singleton hx hv.symm))
  exact nine_tours hx hh T ht ho htc r

omit [Nontrivial V] in
theorem four_thirds (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ k : ℕ, 3 * x i j = (k : ℝ)) (T : BinTree V)
    (ht : T.DisjointSubtrees) (ho : T.leaves = {o}ᶜ)
    (h : ∀ S ∈ T.subtrees, cutWeight x S = 2) (r : V)
    (c : V → V → ℝ) (hs : ∀ u v, c u v = c v u) (hz : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x := by
  obtain ⟨l,hl,hw⟩ := nine_tours hx hh T ht ho h r
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset (Fin 9))
    (fun j => pathCost c r (l j) r) univ_nonempty
  have h₁ := sum_le_sum hi
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  push_cast at h₁
  exact ⟨l i,hl i,by linarith [hw c hs hz htri]⟩

#print axioms four_thirds
#print axioms cycle_nine_tours

end
end RailBridge.ThirdCuts
