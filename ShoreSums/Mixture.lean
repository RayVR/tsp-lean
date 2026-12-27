import ShoreSums.Level
import FactorSwaps.EightTours

/-!
# A mixture for the boundary sum hypothesis

Two complementary sets in the hypothesis give a cut of size at least six.
For the other applications distribute the cost outside the large sets
among the free parts with at most three vertices.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}
open CycleMixture

omit [DecidableEq E] in
private theorem test_complements (hw : ShoreSum g w r)
    (hA : 4 ≤ A.card) (hB : 4 ≤ Aᶜ.card) : w ≤ 2 * r * (border g A).card := by
  let F : Finset (Finset V) := {A,Aᶜ}
  have hn : A ≠ Aᶜ := by
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < A.card)
    exact fun h => mem_compl.mp (show v ∈ Aᶜ from h ▸ hv) hv
  have hd : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro B hb C hc hne
    simp only [F,mem_coe,mem_insert,mem_singleton] at hb hc
    change Disjoint B C
    rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
    · exact (hne rfl).elim
    · exact disjoint_left.mpr fun _ hu hv => mem_compl.mp hv hu
    · exact disjoint_left.mpr fun _ hu hv => mem_compl.mp hu hv
    exact (hne rfl).elim
  have hu : F.biUnion id = univ := by ext v; simp [F]
  have hh := hw F hd (by
    intro B hb
    simp only [F,mem_insert,mem_singleton] at hb
    rcases hb with rfl|rfl <;> assumption)
  rw [hu,compl_univ,card_empty,add_zero,show F = {A,Aᶜ} from rfl,
    card_pair hn,sum_pair hn,border_compl] at hh
  rw [mul_add] at hh
  rw [mul_assoc]
  omega

theorem ShoreSum.six (hw : ShoreSum g w r) (hw' : 8 * r < w)
    (hg : Quartic g) (hG : Girth g 4)
    (A : Finset V) (ha : 2 ≤ A.card) (hb : 2 ≤ Aᶜ.card) : 6 ≤ (border g A).card := by
  have hl := hG.loopless (by decide)
  by_cases h : A.card < 4
  · have := paid_counts hg hl A
    have := hG A (card_pos.mp (by omega)) h
    omega
  by_cases h' : Aᶜ.card < 4
  · have := paid_counts hg hl Aᶜ
    have := hG Aᶜ (card_pos.mp (by omega)) h'
    rw [← border_compl]
    omega
  have hw₀ := test_complements hw (not_lt.mp h) (not_lt.mp h')
  by_contra! hlt
  obtain ⟨k,hk⟩ := even_border (CycleMidpoint.quartic_even hg) A
  have := Nat.mul_le_mul_left (2*r) (show (border g A).card ≤ 4 by omega)
  rw [mul_right_comm 2 r 4] at this
  omega

variable {a b z : ℝ} {Q : Finset V → ℝ}

/-- Combine an average cost for the color pairs with the uniform cycle estimate. -/
theorem ShoreSum.mixed [Nonempty V] (hw : ShoreSum g w r) (hw' : 8 * r < w)
    (hg : Quartic g) (hG : Girth g 4) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hp : ∀ A : Finset V, A.Nonempty →
      a * ((uniformUnits g w r A : ℝ) + (outsideSize A : ℝ)) / (4*w) +
        (1-a) * (Q A + z * outsideSize A) ≤ b * (border g A).card)
    (hf : ∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ * pairExcess g D (firstPair k.val) ≤
      (∑ A ∈ (clusters g D univ).parts, Q A) + z * (large g D)ᶜ.card) :
    2*a * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-a) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤ 2*b * (univ \ D).card := by
  have hu := hw.uniform (by omega) hg (hw.six hw' hg hG) D
  have hh := sum_le_sum (s := (clusters g D univ).parts) fun A hA =>
    hp A ((clusters g D univ).nonempty_of_mem_parts hA)
  simp only [sum_add_distrib,← sum_div,← mul_sum,← Nat.cast_sum,outside_sum] at hh
  have ht : (∑ A ∈ (clusters g D univ).parts, (border g A).card) ≤ 2 * (univ \ D).card := by
    simpa [show univ \ (univ \ D) = D by ext; simp] using border_sum_le (g := g) (univ \ D)
  have h : (∑ A ∈ (clusters g D univ).parts, ((border g A).card : ℝ)) ≤ 2 * (univ \ D).card := by
    exact_mod_cast ht
  rw [← Nat.cast_sum] at h hu
  rw [mul_div_assoc a] at hh
  rw [mul_comm 2 a,mul_assoc a 2,mul_comm 2 b,mul_assoc b 2]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr ha'))).trans
    (hh.trans (mul_le_mul_of_nonneg_left h hb))

#print axioms ShoreSum.mixed

end
end RailBridge.FactorSwap
