import ManyPairs.LiftEven
import CycleMidpoint.DenseSet
import CycleMidpoint.Minority
import CycleTours
import CircuitFactors.Tours
import MarkedAtoms
import TerminalSearch.Expansion

/-!
# The internal circuit of a three-vertex shore
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- The three internal edges of a six-edge triangle shore form one circuit. -/
theorem triangle_inside_circuit (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) {A : Finset V} (hA : A.card = 3)
    (hAc : 2 ≤ Aᶜ.card) (hb : (border g A).card = 6) :
    Circuit g (inside g A) ∧
      ∀ v ∈ A, (inside g A ∩ star g v).card = 2 := by
  have hpaid := paid_counts hg hl A
  have hinside : (inside g A).card = 3 := by omega
  have hlower (v : V) (hv : v ∈ A) :
      2 ≤ (inside g A ∩ star g v).card := by
    let T := A.erase v
    have hT : T.card = 2 := by simp [T, card_erase_of_mem hv, hA]
    have hTc : 2 ≤ Tᶜ.card := by
      apply hAc.trans
      apply card_le_card
      exact compl_subset_compl.mpr (erase_subset v A)
    have hcut := h6 T (by rw [hT]) hTc
    rw [← card_border_eq_boundary] at hcut
    have hcount := paid_counts hg hl T
    have hsmall : (inside g T).card ≤ 1 := by omega
    have hsub : inside g T ⊆ inside g A := by
      intro e he
      exact mem_inside.mpr ⟨erase_subset v A (mem_inside.mp he).1,
        erase_subset v A (mem_inside.mp he).2⟩
    have hset : inside g A \ inside g T = inside g A ∩ star g v := by
      ext e
      constructor
      · intro he
        obtain ⟨heA, heT⟩ := mem_sdiff.mp he
        have hends := mem_inside.mp heA
        have hor : (g e).1 = v ∨ (g e).2 = v := by
          by_contra hn
          push_neg at hn
          exact heT (mem_inside.mpr ⟨mem_erase.mpr ⟨hn.1, hends.1⟩,
            mem_erase.mpr ⟨hn.2, hends.2⟩⟩)
        exact mem_inter.mpr ⟨heA, (star_iff hl).mpr hor⟩
      · intro he
        obtain ⟨heA, heS⟩ := mem_inter.mp he
        refine mem_sdiff.mpr ⟨heA, ?_⟩
        intro heT
        have hends := mem_inside.mp heT
        rcases (star_iff hl).mp heS with h | h
        · exact (mem_erase.mp hends.1).1 h
        · exact (mem_erase.mp hends.2).1 h
    rw [← hset, card_sdiff hsub, hinside]
    omega
  have hsum : ∑ v ∈ A, (inside g A ∩ star g v).card = 6 := by
    have hs := shore_degrees hl (inside g A) A
    have hdis : inside g A ∩ border g A = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨heI, heB⟩ := mem_inter.mp he
      exact mem_border.mp heB (iff_of_true (mem_inside.mp heI).1 (mem_inside.mp heI).2)
    rw [hdis, card_empty, zero_add, inter_self, hinside] at hs
    exact hs
  have hdegree (v : V) (hv : v ∈ A) :
      (inside g A ∩ star g v).card = 2 := by
    have hrest : 2 * (A.erase v).card ≤
        ∑ w ∈ A.erase v, (inside g A ∩ star g w).card := by
      calc
        _ = ∑ _w ∈ A.erase v, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun w hw => hlower w (mem_of_mem_erase hw)
    have hsplit : (∑ w ∈ A.erase v, (inside g A ∩ star g w).card) +
        (inside g A ∩ star g v).card = 6 := by
      rw [sum_erase_add _ _ hv, hsum]
    have herase : (A.erase v).card = 2 := by simp [card_erase_of_mem hv, hA]
    have hvlow := hlower v hv
    omega
  have heven : EvenState g (inside g A) := even_of_even_degrees fun v => by
    by_cases hv : v ∈ A
    · rw [hdegree v hv]
      decide
    · have hz : inside g A ∩ star g v = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨heI, heS⟩ := mem_inter.mp he
        rcases (star_iff hl).mp heS with h | h
        · exact hv (h.symm ▸ (mem_inside.mp heI).1)
        · exact hv (h.symm ▸ (mem_inside.mp heI).2)
      rw [hz, card_empty]
      decide
  have hne : (inside g A).Nonempty := card_pos.mp (by rw [hinside]; decide)
  obtain ⟨C, hC, hc⟩ := contains_circuit hne heven
  have hvertices : vertices g C ⊆ A := by
    intro v hv
    obtain ⟨e, he⟩ := (vertex_iff hl).mp hv
    obtain ⟨heC, heS⟩ := mem_inter.mp he
    have heI := mem_inside.mp (hC heC)
    rcases (star_iff hl).mp heS with h | h
    · exact h.symm ▸ heI.1
    · exact h.symm ▸ heI.2
  have htwo : 2 ≤ (vertices g C).card := by
    obtain ⟨e, he⟩ := hc.ne
    have hm := ends_mem (g := g) he
    rw [← card_pair (hl e)]
    exact card_le_card (by simp [insert_subset_iff, hm.1, hm.2])
  have hthree : (vertices g C).card = 3 := by
    have hle : (vertices g C).card ≤ 3 := by
      rw [← hA]
      exact card_le_card hvertices
    by_cases hne3 : (vertices g C).card = 3
    · exact hne3
    have hlt : (vertices g C).card < 3 := Nat.lt_of_le_of_ne hle hne3
    have hcard : (vertices g C).card = 2 := by omega
    let U := vertices g C
    have hUc : 2 ≤ Uᶜ.card := by
      apply hAc.trans
      apply card_le_card
      exact compl_subset_compl.mpr hvertices
    have hcut := h6 U (by rw [hcard]) hUc
    rw [← card_border_eq_boundary] at hcut
    have hcount := paid_counts hg hl U
    have hUcard : U.card = 2 := hcard
    rw [hUcard] at hcount
    have hsmall : (inside g U).card ≤ 1 := by omega
    have hCU : C ⊆ inside g U := by
      intro e he
      exact mem_inside.mpr (ends_mem (g := g) he)
    have hcCard := hc.card hl
    rw [hcard] at hcCard
    have := card_le_card hCU
    omega
  have hcCard := hc.card hl
  rw [hthree] at hcCard
  have hCI : C = inside g A := eq_of_subset_of_card_le hC (by rw [hinside, hcCard])
  rw [hCI] at hc
  exact ⟨hc, hdegree⟩

/-- A split visit on the internal circuit forces both colors on the cut. -/
theorem triangle_split_border (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {A : Finset V} {X : Finset E} (hc : Circuit g (inside g A))
    (hdeg : ∀ v, (X ∩ star g v).card = 2) {v : V} (hv : v ∈ vertices g (inside g A))
    (hsplit : (X ∩ (inside g A ∩ star g v)).card = 1) :
    (X ∩ border g A).Nonempty ∧ ((univ \ X) ∩ border g A).Nonempty := by
  have hsize := hc.degree hl hv
  have hvA : v ∈ A := by
    obtain ⟨e,he⟩ := (vertex_iff hl).mp hv
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).1
    rcases (star_iff hl).mp (mem_inter.mp he).2 with h|h
    · exact h ▸ h₁
    exact h ▸ h₂
  constructor
  · by_contra h
    have hd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    rw [← inter_assoc, restrict_factor hl hdeg hd v hvA] at hsplit
    contradiction
  · by_contra h
    have hd := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    have he := restrict_factor hl (rest_factor hg hdeg) hd v hvA
    rw [inter_assoc,show (univ \ X) ∩ (inside g A ∩ star g v) =
      (inside g A ∩ star g v) \ X by ext; simp [and_comm]] at he
    have hsum := card_sdiff_add_card_inter (inside g A ∩ star g v) X
    rw [inter_comm X] at hsplit
    omega

#print axioms triangle_inside_circuit
#print axioms triangle_split_border

end
end RailBridge.Paired
