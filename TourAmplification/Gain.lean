import TourAmplification.Heavy
import TourAmplification.Amplify
import CycleMidpoint.Dyadic

/-!
# Selection of an edge with positive gain

At scale two, a unit edge preserves the even cut condition after removal.
For real points an edge of mass two thirds suffices.
-/

namespace TourAmplification
open Finset PathSubtour CutParityLaw
noncomputable section
open RailBridge PairMeanCost FractionalCuts CutObjectives TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V] {x c : V → V → ℝ}
    {s t r : V} {d : ℕ} {G ρ : ℝ}

private theorem entries (hv : 3 ≤ Fintype.card V) (hx : SubtourFeasible x)
    (hd : NatScaled 2 x) : CycleMidpoint.Half x := by
  intro i j
  by_cases h : i = j
  · exact Or.inl (h ▸ hx.diag_zero j)
  obtain ⟨k,hk⟩ := hd i j
  norm_num at hk
  have hb : k ≤ 2 := by
    have hm := HalfCuts.subtour_edge_le_one hv hx h
    exact_mod_cast (show (k : ℝ) ≤ 2 by linarith)
  interval_cases k <;> norm_num at hk <;> first | left; linarith | right; left; linarith |
    right; right; linarith

theorem select (hd : d = 0 ∨ d = 2) (hv : 3 ≤ Fintype.card V)
    (hx : SubtourFeasible x) (hgrid : NatScaled d x) (c : V → V → ℝ) :
    ∃ (y : V → V → ℝ) (i j : V), SubtourFeasible y ∧ NatScaled d y ∧
      objective c y ≤ objective c x ∧ i ≠ j ∧ 2/3 ≤ y i j ∧
      ∃ m : ℕ, Even m ∧ (d : ℝ) * y i j = m := by
  rcases hd with rfl|rfl
  · obtain ⟨y,hy,hcost,hm⟩ := exists_subtour_vertex c hx
    obtain ⟨i,j,hij,he⟩ := heavy hv hy hm
    exact ⟨y,i,j,hy,fun _ _ => ⟨0,by simp⟩,hcost,hij,he,0,Even.zero,by simp⟩
  obtain ⟨y,hy,hhalf,hu,hcost,_⟩ :=
    CycleMidpoint.unit_shores_no_dearer hx (entries hv hx hgrid) c
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne V
  have ht := isTightCut_compl hy.symm (isTightCut_singleton hy hab)
  obtain ⟨i,_,j,_,hij⟩ := hu _ (subset_univ _)
    (by rw [card_compl,card_singleton]; omega)
    (by simp) ht.2.2
  refine ⟨y,i,j,hy,?_,hcost,?_,by norm_num [hij],2,by decide,by simp [hij]⟩
  · intro u v
    rcases hhalf u v with h|h|h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by norm_num [h]⟩
    · exact ⟨2, by simp [h]⟩
  rintro rfl
  simp [hy.diag_zero] at hij

theorem gain (hd : d = 0 ∨ d = 2) (hv : 3 ≤ Fintype.card V)
    (hx : SubtourFeasible x) (hgrid : NatScaled d x)
    (hs : ∀ i j, c i j = c j i) (hz : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hl : ∀ l, IsTour r l → G ≤ pathCost c r l r)
    (hp : ∀ i j, i ≠ j → 0 < c i j) (hρ : 1 < ρ)
    (hgap : ρ * objective c x ≤ G) {k : ℕ} (hk : 2 ≤ k)
    (hsize : (k : ℝ) + 1 < ρ * k) :
    ∃ L M, Realizes d (3*(k*Fintype.card V)+2) L M ∧ ρ*L < M := by
  obtain ⟨y,i,j,hy,hy',hcost,hij,he,hm⟩ := select hd hv hx hgrid c
  have hev : Even d := by rcases hd with rfl|rfl <;> decide
  refine ⟨_,_,amplify hk hv hy hij hy' hev hm hs hz hn ht hl,?_⟩
  have hr : 0 ≤ ρ := by linarith
  have hk' := Nat.cast_nonneg (α := ℝ) k
  have h1 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hcost hr).trans hgap) hk'
  have h2 := mul_lt_mul_of_pos_right hsize (hp i j hij)
  have h3 := mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg hr hk') (hn i j))
  linarith only [h1,h2,h3]

#print axioms gain

end
end TourAmplification
