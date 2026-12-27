import ShoreSums.Transfer

/-!
# Partitions of whole blocks

Add each omitted block as a singleton in the quotient. Its volume
and its own charge suffice if its degree is at most the local allowance.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}
    {A B : Finset V} {w r : ℕ}

omit [DecidableEq V] [DecidableEq E] in
/-- A partition bound for the quotient suffices if each block has
enough vertices for the excess of its degree above the threshold. -/
theorem QuotientSum.of_partitions
    (hb : ∀ i, 5*r * (border (Prod.map l l ∘ g) {i}).card ≤ 5*w + (block l i).card)
    (hp : ∀ F : Finset (Finset I), (F : Set (Finset I)).PairwiseDisjoint id →
      (∀ Q ∈ F, Q.Nonempty) → F.biUnion id = univ →
      w * F.card ≤ w + r * ∑ Q ∈ F, (border (Prod.map l l ∘ g) Q).card) :
    QuotientSum g l w r := by
  intro F hd hn
  generalize he : (F.biUnion id)ᶜ = S
  induction S using Finset.induction generalizing F with
  | empty =>
    have hu : F.biUnion id = univ := by simpa using congrArg (fun s : Finset I => sᶜ) he
    have hv : (∑ Q ∈ F, volume l Q) = Fintype.card V := by
      refine (sum_biUnion (f := fun i => (block l i).card) hd).symm.trans ?_
      rw [hu]
      simpa [block] using sum_card_fiberwise_eq_card_filter univ univ l
    rw [hv,mul_assoc,mul_assoc]
    have := hp F hd hn hu
    omega
  | @insert i S hi ih =>
    have hni : i ∉ F.biUnion id := mem_compl.mp (he.symm ▸ mem_insert_self i S)
    have hq : ({i} : Finset I) ∉ F := by
      intro hm
      exact hni (mem_biUnion.mpr ⟨{i},hm,mem_singleton_self _⟩)
    let G := insert ({i} : Finset I) F
    have hd' : (G : Set (Finset I)).PairwiseDisjoint id := by
      rw [show G = insert {i} F from rfl,coe_insert,Set.pairwiseDisjoint_insert]
      refine ⟨hd,fun Q hQ _ => ?_⟩
      exact disjoint_singleton_left.mpr fun h => hni (mem_biUnion.mpr ⟨Q,hQ,h⟩)
    have hn' (Q) (hQ : Q ∈ G) : Q.Nonempty := by
      rcases mem_insert.mp hQ with rfl|h
      · exact singleton_nonempty _
      exact hn Q h
    have he' : (G.biUnion id)ᶜ = S := by
      ext j
      have hj := Finset.ext_iff.mp he j
      simp only [mem_compl,mem_insert] at hj
      simp only [G,biUnion_insert,id_eq,mem_compl,mem_union,mem_singleton]
      by_cases h : j = i
      · simp [h,hi]
      tauto
    have h := ih G hd' hn' he'
    unfold G at h
    rw [card_insert_of_not_mem hq,sum_insert hq,sum_insert hq,
      show volume l {i} = (block l i).card from sum_singleton _ _,mul_add,mul_one,mul_add] at h
    have := hb i
    omega

/-- A partition into k parts requires five times k minus five links.
This condition has no bound on the number of disjoint six-edge cuts. -/
theorem ten_sum_of_blocks (hg : Quartic g) (hG : Girth g 5) (hs : LocalCuts g l 1999 200)
    (hb : ∀ i, 1000 * (border (Prod.map l l ∘ g) {i}).card ≤ 9995 + (block l i).card)
    (hp : ∀ F : Finset (Finset I), (F : Set (Finset I)).PairwiseDisjoint id →
      (∀ Q ∈ F, Q.Nonempty) → F.biUnion id = univ →
      10 * F.card ≤ 10 + ∑ Q ∈ F, (border (Prod.map l l ∘ g) Q).card) :
    ShoreSum g 1999 200 := by
  refine hs.transfer (QuotientSum.of_partitions hb ?_) (by decide) hg hG
  intro F hd hn hu
  have := hp F hd hn hu
  rcases eq_empty_or_nonempty F with h|h
  · simp [h]
  have := card_pos.mpr h
  omega

#print axioms QuotientSum.of_partitions
#print axioms ten_sum_of_blocks

end
end RailBridge.FactorSwap
