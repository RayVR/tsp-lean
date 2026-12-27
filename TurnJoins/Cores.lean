import TurnJoins.Law

/-!
# One list before and after deletion of a root

The four spare edges suffice after deletion. Each vertex has the
same four state frequencies relative to its reference split.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

theorem edge_comparison [Nonempty (Coloring g)] {a b : E} (hl : ∀ e, (g e).1 ≠ (g e).2)
    (ha : a ∈ star g v) (hb : b ∈ star g v) (hne : a ≠ b) (X : Finset E) :
    let f (S : Finset E) := (jump (decide (a ∈ S)) (decide (b ∈ S)) : ℝ)
    1/5 * (∑ A, cycleWeight g A * f A) + 1/10 * f X +
      7/10 * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * f (firstPair k.val)) =
        (680 + 120 * f X) / 1200 := by
  intro f
  let k : Coloring g := Classical.arbitrary _
  have he : k.val a ≠ k.val b := fun h => hne (colors_inj k.property v ha hb h)
  obtain ⟨i,hi,hi'⟩ : ∃ i : Duo, k.val a ∈ i.val ∧ k.val b ∉ i.val := by
    by_contra! hn
    have h : (univ.filter fun i : Duo => k.val a ∈ i.val) ⊆
        (univ.filter fun i : Duo => k.val a ∈ i.val ∧ k.val b ∈ i.val) :=
      fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,hn i (mem_filter.mp h).2⟩
    have := card_le_card h
    rw [use_one,use_two he] at this
    omega
  have h₁ := mem_factor.mpr hi
  have h₂ : b ∉ factor k.val i := fun h => hi' (mem_factor.mp h)
  have h := exact_changes (evenState_of_deg_two (factor_two hl k.property i)) ha hb h₁ h₂
  have hu : f (factor k.val i) = 1 := by simp only [f,h₁,h₂]; norm_num [jump]
  dsimp only at h
  unfold f at *
  linarith only [h,hu]

theorem core_lists [Nonempty V] [Nonempty (Coloring g)] (hg : Quartic g)
    (hw : Ten.CutBound g) (hG : Girth g 6) (hX : Two g X) :
    ∃ (J : Type) (_ : Fintype J) (m : ℕ) (x : J → E → Bool), TurnList g X m x ∧
      (∀ P, (∑ j, pairCost g (x j) P) ≤ 199*m*P.card) ∧
      (∀ P : Finset E, 5 ≤ P.card → ∑ j, pairCost g (x j) P ≤ 199*m*(P.card-4)) := by
  let m := (allCycles g).card * Fintype.card (Coloring g)
  let hl := hG.loopless (by decide)
  obtain ⟨J,_,S,hJ,he,ht⟩ := turn_sample hl hX
  let x (j : J) (e : E) := decide (e ∈ S j)
  have hm : 0 < m := Nat.mul_pos (card_allCycles_pos g) Fintype.card_pos
  refine ⟨J,inferInstance,m,x,⟨hm,hJ,fun j => membership_parity (he j),?_⟩,?_⟩
  · intro v a ha b hb hne
    have h := ht (fun A => (jump (decide (a ∈ A)) (decide (b ∈ A)) : ℝ))
    have hh := edge_comparison hl ha hb hne X
    dsimp only at hh
    rw [hh] at h
    apply Nat.cast_injective (R := ℝ)
    unfold x m
    push_cast
    rw [h]
    ring
  have hc (P : Finset E) (t : ℕ)
      (h : 2/5 * (∑ A, cycleWeight g A * (((clusters g (A ∪ Pᶜ) univ).parts.card : ℝ) - 1)) +
        1/10 * pairExcess g Pᶜ X + 7/10 * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
          pairExcess g Pᶜ (firstPair k.val)) ≤ 199/1200 * (t : ℝ)) :
      ∑ j, pairCost g (x j) P ≤ 199*m*t := by
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold x m
    rw [Nat.cast_sum]
    simp_rw [pairCost_eq (connected_of_four_cuts hg.cuts)]
    rw [ht,complementary_mean (CycleMidpoint.quartic_even hg)]
    push_cast
    have hu := mul_le_mul_of_nonneg_left h (show 0 ≤ (1200:ℝ) *
      ((allCycles g).card * (Fintype.card (Coloring g) : ℝ)) by positivity)
    linarith only [hu]
  constructor
  · intro P
    exact hc P _ (by simpa only [show univ \ Pᶜ = P by ext; simp] using turn_price hg hw hG hX Pᶜ)
  intro P hp
  have hu : univ \ Pᶜ = P := by ext; simp
  apply hc
  rw [Nat.cast_sub (by omega : 4 ≤ P.card)]
  simpa only [hu,Nat.cast_ofNat] using turn_reserve hg hw hG hX (D := Pᶜ) (by rwa [hu])

#print axioms core_lists

end
end RailBridge.FactorSwap
