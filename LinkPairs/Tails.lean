import SixBlocks.Tours

/-!
# Extend specified orientations

Each specified edge already has a tail and a head. The other
edges can supply the residual degrees if each cut has enough
unspecified edges to cover the imbalance.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {M : Finset E} {p q : E → V} {A : Finset V}

/-- Number of specified ends in a vertex set. -/
def endCount (M : Finset E) (p : E → V) (A : Finset V) :=
  (M.filter fun e => p e ∈ A).card

/-- The two functions specify an orientation on the selected edges. -/
def Ends (g : E → V × V) (M : Finset E) (p q : E → V) : Prop :=
  ∀ e ∈ M, (p e = (g e).1 ∧ q e = (g e).2) ∨ (p e = (g e).2 ∧ q e = (g e).1)

omit [Fintype E] [Fintype V] [DecidableEq E] in
theorem endCount_sum (M : Finset E) (p : E → V) (A : Finset V) :
    ∑ v ∈ A, (M.filter fun e => p e = v).card = endCount M p A := by
  simp only [endCount,card_filter]
  rw [sum_comm]
  simp

omit [Fintype V] in
theorem Ends.count_contacts (h : Ends g M p q) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A : Finset V) :
    endCount M p A + endCount M q A + (M ∩ border g A).card =
      2 * (M ∩ contacts g A).card := by
  simp only [endCount,← filter_mem_eq_inter,card_filter,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rcases h e he with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
    by_cases h₁ : (g e).1 ∈ A <;> by_cases h₂ : (g e).2 ∈ A <;>
    simp [hu,hv,h₁,h₂,mem_border,mem_contacts,hl e]

omit [Fintype V] in
theorem Ends.hall (h : Ends g M p q) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (A : Finset V)
    (hb : endCount M q A ≤ endCount M p A + (border g A \ M).card) :
    2 * A.card ≤ (Mᶜ ∩ contacts g A).card + endCount M p A := by
  have hc := quartic_contacts g A (fun v _ => hg.degree v)
  have he := h.count_contacts hl A
  have hi := card_sdiff_add_card_inter (border g A) M
  rw [inter_comm] at hi
  have hk := card_sdiff_add_card_inter (contacts g A) M
  rw [inter_comm] at hk
  rw [show Mᶜ ∩ contacts g A = contacts g A \ M by ext; simp [and_comm]]
  omega

theorem Ends.extend (h : Ends g M p q) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hb : ∀ A, endCount M q A ≤ endCount M p A + (border g A \ M).card) :
    ∃ t : E → V, (∀ e, e ∈ star g (t e)) ∧ (∀ e ∈ M, t e = p e) ∧
      ∀ v, (univ.filter fun e => t e = v).card = 2 := by
  have hc := quartic_contacts g univ (fun w _ => hg.degree w)
  have hu : contacts g univ = univ := by ext e; simp [mem_contacts,hl e]
  have hz : border g univ = ∅ := by ext; simp [mem_border]
  rw [hu,hz,card_empty,card_univ,card_univ,add_zero] at hc
  let d (v) := 2 - (M.filter fun e => p e = v).card
  have hm (v) : (M.filter fun e => p e = v).card ≤ 2 := by
    have hw := h.hall hg hl ({v} : Finset V)ᶜ (hb _)
    have hh : Mᶜ ∩ contacts g ({v} : Finset V)ᶜ ⊆ Mᶜ := inter_subset_left
    have hs := card_le_card hh
    have he := card_sdiff_add_card_eq_card (filter_subset (fun e => p e = v) M)
    rw [show M \ (M.filter fun e => p e = v) = M.filter (fun e => ¬ p e = v)
      by ext; simp; tauto] at he
    simp only [endCount,mem_compl,mem_singleton,card_compl,card_singleton] at hw hs
    have := card_le_univ M
    have := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨v⟩)
    omega
  have hd (A : Finset V) : (∑ v ∈ A, d v) + endCount M p A = 2 * A.card := by
    rw [← endCount_sum,← sum_add_distrib]
    have hu (v) : d v + (M.filter fun e => p e = v).card = 2 := Nat.sub_add_cancel (hm v)
    simp_rw [hu]
    rw [sum_const,smul_eq_mul,mul_comm]
  have he : (∑ v, d v) = Mᶜ.card := by
    have hn := hd univ
    simp [endCount] at hn
    rw [card_compl]
    omega
  obtain ⟨t,ht,hc⟩ := tails g Mᶜ d he (fun A _ => by
    have := h.hall hg hl A (hb A)
    have := hd A
    omega)
  let u (e) := if e ∈ M then p e else t e
  refine ⟨u,fun e => ?_,fun e he => by simp [u,he],fun v => ?_⟩
  · by_cases he : e ∈ M
    · rw [show u e = p e from if_pos he]
      exact star_ends.mpr ⟨hl e,(h e he).imp (fun h => h.1.symm) (fun h => h.1.symm)⟩
    simpa [u,he] using (ht e (mem_compl.mpr he)).2
  have hw : (univ.filter fun e => u e = v) =
      (M.filter fun e => p e = v) ∪ (Mᶜ.filter fun e => t e = v) := by
    ext e
    by_cases he : e ∈ M <;> simp [u,he]
  rw [hw,card_union_of_disjoint (disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)),
    hc v (mem_univ _)]
  exact Nat.add_sub_of_le (hm v)

#print axioms Ends.extend

end
end RailBridge.SixBlock
