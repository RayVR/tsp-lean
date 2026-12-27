import SixBlocks.Varied
import SixBlocks.TestPairs

/-!
# All six ports of one color

A request with two ports of one color gives eight connected rows.
Use one such row to repair the empty color when all ports agree.
Each edge occurs in at most five of the eight repairs.
-/

namespace RailBridge.SixBlock
open Finset Uniform
noncomputable section

open Branch Paired PairRank

variable {W F : Type} [Fintype F] [DecidableEq F] {d : F → W × W} {t : Hub → W}
    {k m : ℕ} {T : Fin m → Fin 3 → F}

theorem Choices.supplements (hc : Choices d t k T) (hk : 4 ≤ k) :
    ∃ R : Fin 4 × Bool → Finset F, (∀ j, Connected d (R j)) ∧ ∀ e, copies R e ≤ 5 := by
  obtain ⟨y,u,hu,_,hy⟩ := hc (selectPair 0) ⟨true,by decide +kernel⟩
  let a : Fin 4 ↪ Fin k := Fin.castLEEmb hk
  let S (j : Fin 4 × Bool) := color (y (a j.1)) j.2
  let Z (j : Fin 4 × Bool) := fixOne (y (a j.1)) (u (a j.1)) j.2
  refine ⟨fun j => S j ∪ Z j,fun j => ?_,fun e => ?_⟩
  · simpa only [S,Z,color_fixOne] using (hy (a j.1) j.2).2
  have hs : copies S e = 4 := by simpa using pair_count (y ∘ a) e
  have hz : copies Z e ≤ 1 := fixOne_count (y ∘ a) (hu.comp a.injective) e
  refine le_trans (b := copies S e + copies Z e) ?_ (by omega)
  rw [copies,copies,copies,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h : e ∈ S j <;> simp [h]

theorem two_of_mixed {x : Hub → Bool} (he : ∀ b, Even (color x b).card)
    (hm : ¬ ∃ b, ∀ w, x w = b) : ∃ b, (color x b).card = 2 := by
  have hp (b) : 0 < (color x b).card := by
    have hn := not_forall.mp (not_exists.mp hm (!b))
    obtain ⟨w,hw⟩ := hn
    exact card_pos.mpr ⟨w,by cases b <;> simp_all only [color,mem_filter,mem_univ,
      true_and,Bool.not_false,Bool.not_true,Bool.not_eq_true,Bool.not_eq_false]⟩
  have hs : (color x true).card + (color x false).card = 6 := by
    simpa [color,Hub] using filter_card_add_filter_neg_card_eq_card (s := univ)
      (fun j => x j = true)
  obtain ⟨n,hn⟩ := he true
  obtain ⟨l,hl⟩ := he false
  have := hp true
  have := hp false
  by_cases h : (color x true).card = 2
  · exact ⟨true,h⟩
  exact ⟨false,by omega⟩

#print axioms Choices.supplements
#print axioms two_of_mixed

variable [Fintype W] [DecidableEq W]

/-- For a constant request give all edges the port color.
The opposite row uses one of eight supplements. -/
theorem Choices.respond (hc : Choices d t k T) (hk : 8 ≤ k)
    (hr : ∀ v, incidences d t (fun _ => true) (fun _ => true) true v = 4)
    (x : Hub → Bool) (he : ∀ b, Even (color x b).card) :
    ∃ (y : Fin 4 × Bool → F → Bool) (U : (Fin 4 × Bool) × Bool → Finset F),
      (∀ j b, (∀ f : W → ZMod 2,
        (∑ u ∈ color (y j) b, (f (d u).1 + f (d u).2)) +
          (∑ w ∈ color x b, f (t w)) = 0) ∧
        Connected d (color (y j) b ∪ U (j,b))) ∧
      ∀ e, copies U e ≤ 1 + if ∃ b, ∀ w, x w = b then 4 else 0 := by
  by_cases hm : ∃ b, ∀ w, x w = b
  · simp only [if_pos hm]
    obtain ⟨b₀,hx⟩ := hm
    obtain ⟨R,hR,hcR⟩ := hc.supplements (by omega)
    let U (j : (Fin 4 × Bool) × Bool) := if j.2 = b₀ then ∅ else R j.1
    refine ⟨fun _ _ => b₀,U,fun j b => ⟨even_eval ?_,?_⟩,fun e => ?_⟩
    · intro v
      by_cases h : b₀ = b
      · have hv : incidences d t (fun _ => b₀) x b v = 4 := by
          simpa [incidences,color,hx,h] using hr v
        rw [hv]
      simp [incidences,color,hx,h]
    · by_cases h : b = b₀
      · apply connected_mono (hR j)
        intro e _
        exact mem_union_left _ (by simp [color,h])
      simpa [U,h,Ne.symm h,color] using hR j
    have hU : copies U e = copies R e := by
      rw [copies,Fintype.sum_prod_type,copies]
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      cases b₀ <;> simp [U]
    exact hU.le.trans (hcR e)
  simp only [if_neg hm,Nat.add_zero]
  obtain ⟨z,u,hu,_,hz⟩ := hc x (two_of_mixed he hm)
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4 × Bool) ≤ Fintype.card (Fin k) by simpa using hk)
  refine ⟨z ∘ a,_,?_,fixOne_count (z ∘ a) (hu.comp a.injective)⟩
  intro j b
  simpa only [Function.comp_apply,color_fixOne] using hz (a j) b

#print axioms Choices.respond

end
end RailBridge.SixBlock
