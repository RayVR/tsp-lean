import CycleMidpoint.SelectionConnectivity
import CycleMidpoint.FixedEdge

namespace CycleMidpoint
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {g : V → V → Prop}

private lemma robust_pair_of_order_four
    (hcard : Fintype.card V = 4) (hthree : ThreeConnected g)
    {a b : V} (hab : a ≠ b) : ∀ z, ConnectedAway g {a, b, z} := by
  classical
  intro z
  by_cases hza : z = a
  · subst z
    simpa [insert_comm] using hthree {b, a} card_le_two
  by_cases hzb : z = b
  · subst z
    simpa [insert_comm] using hthree {a, b} card_le_two
  intro f hedge x hx y hy
  have hxy : x = y := by
    by_contra hne
    have hxyne : x ≠ y := hne
    have hsub : ({a, b, z, x, y} : Finset V) ⊆ univ := subset_univ _
    have hfive : ({a, b, z, x, y} : Finset V).card = 5 := by
      have hxa : x ≠ a := by simpa [eq_comm] using fun h ↦ hx (by simp [h])
      have hxb : x ≠ b := by simpa [eq_comm] using fun h ↦ hx (by simp [h])
      have hxz : x ≠ z := by simpa [eq_comm] using fun h ↦ hx (by simp [h])
      have hya : y ≠ a := by simpa [eq_comm] using fun h ↦ hy (by simp [h])
      have hyb : y ≠ b := by simpa [eq_comm] using fun h ↦ hy (by simp [h])
      have hyz : y ≠ z := by simpa [eq_comm] using fun h ↦ hy (by simp [h])
      rw [card_insert_of_not_mem (by simp [hab, Ne.symm hza, Ne.symm hxa, Ne.symm hya]),
        card_insert_of_not_mem (by simp [Ne.symm hzb, Ne.symm hxb, Ne.symm hyb]),
        card_insert_of_not_mem (by simp [Ne.symm hxz, Ne.symm hyz]),
        card_insert_of_not_mem (by simp [hxyne]), card_singleton]
    have := card_le_card hsub
    rw [hfive, card_univ, hcard] at this
    omega
  exact congrArg f hxy

/-- Select an even vertex or an adjacent robust odd pair. -/
theorem select_even_or_robust_pair_complete
    (hsymm : Symmetric g) (hirr : Irreflexive g)
    (hcard : 4 ≤ Fintype.card V) (hthree : ThreeConnected g)
    (S : Finset V) (hScard : S.card ≤ 2) (hSclique : Clique g S)
    (EvenNode : V → Prop)
    (hnbr : ∀ v ∉ S, ∃ a b c,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g v a ∧ g v b ∧ g v c) :
    (∃ a, a ∉ S ∧ EvenNode a) ∨
    (∃ a b, a ∉ S ∧ b ∉ S ∧ ¬EvenNode a ∧ ¬EvenNode b ∧
      g a b ∧ ∀ z, ConnectedAway g {a, b, z}) := by
  classical
  have hpick : 5 ≤ Fintype.card V → ThreeConnected g →
      ∃ x y, x ∉ S ∧ y ∉ S ∧ g x y ∧
        ∀ z, ConnectedAway g {x, y, z} := by
    intro hc ht
    exact exists_adjacent_pair_avoiding_clique hsymm hirr hc ht S hScard hSclique
  rcases select_even_or_robust_pair hcard hthree S EvenNode hpick with h | h | h
  · exact Or.inl h
  · right
    obtain ⟨horder, hodd⟩ := h
    obtain ⟨v, hvS⟩ : ∃ v, v ∉ S := by
      by_contra hall
      push_neg at hall
      have : (univ : Finset V) ⊆ S := fun v _ ↦ hall v
      have hc := card_le_card this
      rw [card_univ, horder] at hc
      omega
    obtain ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc⟩ := hnbr v hvS
    have hout : a ∉ S ∨ b ∉ S ∨ c ∉ S := by
      by_contra h
      push_neg at h
      have hsub : ({a, b, c} : Finset V) ⊆ S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      have hc := card_le_card hsub
      have hthreecard : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
      rw [hthreecard] at hc
      omega
    have hva_ne : v ≠ a := by
      intro h
      subst a
      exact hirr v hva
    have hvb_ne : v ≠ b := by
      intro h
      subst b
      exact hirr v hvb
    have hvc_ne : v ≠ c := by
      intro h
      subst c
      exact hirr v hvc
    rcases hout with haS | hbS | hcS
    · exact ⟨v, a, hvS, haS, hodd v hvS, hodd a haS, hva,
        robust_pair_of_order_four horder hthree hva_ne⟩
    · exact ⟨v, b, hvS, hbS, hodd v hvS, hodd b hbS, hvb,
        robust_pair_of_order_four horder hthree hvb_ne⟩
    · exact ⟨v, c, hvS, hcS, hodd v hvS, hodd c hcS, hvc,
        robust_pair_of_order_four horder hthree hvc_ne⟩
  · right
    obtain ⟨a, b, haS, hbS, hab, hrobust, hodd⟩ := h
    exact ⟨a, b, haS, hbS, hodd a haS, hodd b hbS, hab, hrobust⟩

end CycleMidpoint
