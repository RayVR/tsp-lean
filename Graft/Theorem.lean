import Graft.Distribution
import Graft.Counts
import Graft.Walk

/-!
# Four thirds for two orders across a tight cut

Each side consists of two arms of blocks. The order on each arm starts at the cut.
Each suffix of an arm is tight. Each suffix of a block is tight.
The two assignments can use different contacts between the sides.
-/

namespace Graft
open Finset RailBridge TightChain
open RailFold FractionalCuts PairMeanCost Subdivision TSPRealTours
noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I] [BoundedOrder I] [Nontrivial I]
    (L : I → ℕ) {x : BlockCity L → BlockCity L → ℝ} (side arm : I → Bool)
    (full : ∀ s t, ∃ i, side i = s ∧ arm i = t)
    (hx : SubtourFeasible x)
    (blocks : ∀ i (j : Fin (L i + 1)),
      cutWeight x ((univ.filter fun k => j ≤ k).image
        (@Sigma.mk I (fun i : I => Fin (L i + 1)) i)) = 2)
    (tails : ∀ i : I, cutWeight x (armUnion (fun i => Fin (L i + 1))
      (univ.filter fun j => side i = side j ∧ arm i = arm j ∧ i ≤ j)) = 2)
    (shores : ∀ s, cutWeight x (armUnion (fun i => Fin (L i + 1))
      (univ.filter fun j => side j = s)) = 2)

include full hx blocks tails shores

/-- The 3q walks use each edge at most 4q times its input weight. -/
theorem walks {q : ℕ} (hd : NatScaled q x) : WalkBudget x q := by
  classical
  obtain ⟨y,hy,hstep,hcut⟩ := fold_blocks L x hx blocks
  have hb (i : I) : cutWeight y (armUnion (fun i => Fin (L i + 1)) {i}) = 2 := by
    rw [hcut,← cities_blockPath]
    simpa [cities,blockPath] using blocks i 0
  obtain ⟨E,hE,a,b,hlt,hp,he⟩ :=
    Spine.port_contacts L q y hy.feasible hstep hb (hy.grid q hd)
  let D : Layout I E := ⟨side,arm,a,b,hlt,full⟩
  have hw (S) (h : cutWeight x (armUnion (fun i => Fin (L i + 1)) S) = 2) :
      D.width S = 2 * q := by
    apply Nat.cast_injective (R := ℝ)
    have hh := Spine.contact_cut L he S
    rw [hcut,h] at hh
    push_cast
    exact hh.trans (mul_comm _ _)
  have hports (p) : (univ.filter (D.port p)).card = q := by
    have hU : univ.filter (D.port p) =
        (univ.filter fun e => a e = p) ∪ (univ.filter fun e => b e = p) := by
      ext
      simp [Layout.port,D]
    have hd : Disjoint (univ.filter fun e => a e = p) (univ.filter fun e => b e = p) := by
      rw [disjoint_left]
      intro e h1 h2
      exact (hlt e).ne (congrArg Prod.fst ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))
    rw [hU, card_union_of_disjoint hd,hp]
  obtain ⟨N,ht,hc,hpar,hv⟩ := Layout.distribution
    (D.counts hports (fun i => hw _ (tails i)) (fun s => hw _ (shores s)))
  have ht' := walks_of_ports L hy.feasible a b he N ht hc hpar hv
  have hl := hy.lifts (4*q) (3*q) (hd.of_dvd (dvd_mul_left _ _))
  push_cast at hl
  exact hl ht'

/-- The extreme point for a cost preserves the two orders of tight sets. -/
theorem four_thirds (r : BlockCity L) (c : BlockCity L → BlockCity L → ℝ)
    (cs : ∀ i j, c i j = c j i) (cd : ∀ i, c i i = 0)
    (ct : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x := by
  have hn : 3 ≤ Fintype.card (BlockCity L) := by
    let f (u : BlockCity L) := (side u.1,arm u.1)
    have hf : Function.Surjective f := by
      rintro ⟨s,t⟩
      obtain ⟨i,hi,hj⟩ := full s t
      exact ⟨⟨i,0⟩,Prod.ext hi hj⟩
    exact le_trans (by simp) (Fintype.card_le_of_surjective f hf)
  obtain ⟨y,hy,hc,_,hcut⟩ := extreme_on_support hx c
  obtain ⟨q,hq,_,hd⟩ := extreme_subtour_denominator hy
  have hw := walks L side arm full hy.1 (fun i j => hcut _ (blocks i j))
    (fun i => hcut _ (tails i)) (fun s => hcut _ (shores s)) hd
  obtain ⟨l,hl,hcost⟩ := hw.metric hn r hq c cs cd ct
  exact ⟨l,hl,by linarith⟩

/-- One distribution meets the bounds on all edges, also for irrational entries. -/
theorem walk_law :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (f : A → BlockCity L → BlockCity L → ℕ),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      (∀ a u v, f a u v = f a v u) ∧
      (∀ a u, f a u u = 0) ∧
      (∀ a g, PathSubtour.Nonconstant g →
        2 ≤ railCut (f a) g ∧ Even (railCut (f a) g)) ∧
      (∀ u v, (∑ a, p a * f a u v) ≤ 4/3 * x u v) := by
  letI : Nontrivial (BlockCity L) :=
    ⟨⟨⟨⊥,0⟩,⟨⊤,0⟩,fun e => bot_ne_top (congrArg Sigma.fst e)⟩⟩
  obtain ⟨A,hA,p,f,hp,hp1,hs,hd,hc,hb,_⟩ :=
    Spine.walk_law_of_metric_saving hx ⟨⊥,0⟩ 0 (le_refl _)
      (fun c cs cd _ ct _ _ => by
        simpa using four_thirds L side arm full hx blocks tails shores ⟨⊥,0⟩ c cs cd ct)
  exact ⟨A,hA,p,f,hp,hp1,hs,hd,hc,hb⟩

#print axioms walks
#print axioms four_thirds
#print axioms walk_law

end
end Graft
