import Spine.Totals
import Spine.Saving
import FixedLift.Separation
import SupportExtreme

/-!
# Four thirds for an ordered partition into tight chains
-/

namespace Spine
open Finset RailBridge TightChain
noncomputable section

open RailFold FractionalCuts PairMeanCost Subdivision TSPRealTours

variable {I : Type} [Fintype I] [LinearOrder I] [BoundedOrder I] [Nontrivial I]
    (L : I → ℕ) {x : BlockCity L → BlockCity L → ℝ}

variable (hx : SubtourFeasible x)
    (ht : ∀ i (j : Fin (L i + 1)),
      cutWeight x ((univ.filter fun k => j ≤ k).image
        (@Sigma.mk I (fun i : I => Fin (L i + 1)) i)) = 2)
    (hp : ∀ i : I, i ≠ ⊤ →
      cutWeight x (armUnion (fun i => Fin (L i + 1)) (univ.filter fun j => j ≤ i)) = 2)

include hx ht hp

/-- Use a unit path for each tight chain. Assemble three walks for each assignment. -/
theorem on_grid (q : ℕ) (hd : NatScaled q x) :
    ∃ (y : BlockCity L → BlockCity L → ℝ)
      (g : Fin q → I ⊕ I ⊕ Steps L → BlockCity L × BlockCity L)
      (m : Fin q → Fin 3 → I ⊕ I ⊕ Steps L → ℕ) (s : Fin q → BlockCity L × BlockCity L),
      Transfer x y ∧ (∀ r j, Row (g r) (m r j)) ∧ (∀ r, (s r).1 ≠ (s r).2) ∧
      ∀ c : BlockCity L → BlockCity L → ℝ, (∀ u v, c u v = c v u) →
        (∑ r, ∑ j, ∑ e, (m r j e : ℝ) * c (g r e).1 (g r e).2) +
            2 * (∑ r, c (s r).1 (s r).2) = 4 * (q * objective c y) := by
  classical
  obtain ⟨y,hy,hstep,hcut⟩ := fold_blocks L x hx ht
  have hb (i : I) : cutWeight y (armUnion (fun i => Fin (L i + 1)) {i}) = 2 := by
    rw [hcut,← cities_blockPath]
    simpa [cities,blockPath] using ht i 0
  obtain ⟨E,hE,a,b,hlt,ha,hb',htip,he⟩ :=
    integer_contacts L q y hy.feasible hstep (fun i hi => (hcut _).trans (hp i hi)) hb
      (hy.grid q hd)
  obtain ⟨g,m,s,h⟩ := assign_walks L q a b hlt ha hb' htip he
  exact ⟨y,g,m,s,hy,h⟩

/-- A grid with denominator q gives a list of length 3q. -/
theorem walks {q : ℕ} (hd : NatScaled q x) : WalkBudget x q := by
  obtain ⟨y,g,m,s,hy,hw,_,he⟩ := on_grid L hx ht hp q hd
  have h := hy.lifts (4*q) (3*q) (hd.of_dvd (dvd_mul_left _ _))
  push_cast at h
  exact h (budget hw he hy.feasible)

/-- One of the walks saves two thirds of a lower bound for the distances. -/
theorem grid_tour {q : ℕ} (hq : 0 < q) (hd : NatScaled q x)
    (r : BlockCity L) {c : BlockCity L → BlockCity L → ℝ}
    (cs : ∀ i j, c i j = c j i) (cd : ∀ i, c i i = 0) (cn : ∀ i j, 0 ≤ c i j)
    (ct : ∀ i j k, c i k ≤ c i j + c j k) (δ : ℝ)
    (cl : ∀ i j, i ≠ j → δ ≤ c i j) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x - 2/3 * δ := by
  letI : Nontrivial (BlockCity L) :=
    ⟨⟨⟨⊥,0⟩,⟨⊤,0⟩,fun e => bot_ne_top (congrArg Sigma.fst e)⟩⟩
  obtain ⟨y,g,m,s,hy,hw,hs,he⟩ := on_grid L hx ht hp q hd
  obtain ⟨D,ds,dd,_,dt,dl,hle,htour,_⟩ := hy.metric r c cs cd cn ct δ cl
  obtain ⟨l,hl,hb⟩ := Spine.cheap hw he hq hs r ds dd dt δ dl
  obtain ⟨l',hl',hb'⟩ := htour l hl
  exact ⟨l',hl',by linarith⟩

/-- A minimum on the same tight face supplies a denominator for arbitrary real entries. -/
theorem four_thirds (r : BlockCity L) {c : BlockCity L → BlockCity L → ℝ}
    (cs : ∀ i j, c i j = c j i) (cd : ∀ i, c i i = 0) (cn : ∀ i j, 0 ≤ c i j)
    (ct : ∀ i j k, c i k ≤ c i j + c j k) (δ : ℝ)
    (cl : ∀ i j, i ≠ j → δ ≤ c i j) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x - 2/3 * δ := by
  obtain ⟨y,hy,hc,_,hcut⟩ := extreme_on_support hx c
  obtain ⟨q,hq,_,hd⟩ := extreme_subtour_denominator hy
  obtain ⟨l,hl,hb⟩ := grid_tour L hy.1 (fun i j => hcut _ (ht i j))
    (fun i hi => hcut _ (hp i hi)) hq hd r cs cd cn ct δ cl
  exact ⟨l,hl,by linarith⟩

/-- One law applies to all edges, also for irrational entries. -/
theorem walk_law :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (f : A → BlockCity L → BlockCity L → ℕ),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      (∀ a u v, f a u v = f a v u) ∧
      (∀ a u, f a u u = 0) ∧
      (∀ a g, PathSubtour.Nonconstant g →
        2 ≤ railCut (f a) g ∧ Even (railCut (f a) g)) ∧
      (∀ u v, (∑ a, p a * f a u v) ≤ 4/3 * x u v) ∧
      2/3 ≤ 1/2 * ∑ u, ∑ v, (4/3 * x u v - ∑ a, p a * f a u v) := by
  letI : Nontrivial (BlockCity L) :=
    ⟨⟨⟨⊥,0⟩,⟨⊤,0⟩,fun e => bot_ne_top (congrArg Sigma.fst e)⟩⟩
  exact walk_law_of_metric_saving hx ⟨⊥,0⟩ (2/3) (by norm_num) (fun _ => four_thirds L hx ht hp ⟨⊥,0⟩)

#print axioms walks
#print axioms four_thirds
#print axioms walk_law

end
end Spine
