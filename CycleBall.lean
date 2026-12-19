import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
# Ball size bound for a vertex of degree four

Each vertex of the set has two or more neighbors in the set.
Girth six prevents repetitions in the first two levels of the ball.
-/

namespace CyclePorts

open Finset

/-- The graph has no triangle. -/
private theorem no_triangle {V : Type} [DecidableEq V] {N : V → Finset V}
    (hs : ∀ v w, w ∈ N v ↔ v ∈ N w)
    (hn : ∀ v, v ∉ N v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 → ∃ v ∈ T, (T ∩ N v).card ≤ 1)
    {v a b : V} (ha : a ∈ N v) (hb : b ∈ N v) (hab : b ∈ N a) : False := by
  have hva : v ≠ a := fun h => hn v (h ▸ ha)
  have hvb : v ≠ b := fun h => hn v (h ▸ hb)
  have hab_ne : a ≠ b := fun h => hn a (h ▸ hab)
  let T : Finset V := {v, a, b}
  have hTne : T.Nonempty := ⟨v, by simp [T]⟩
  have hTcard : T.card ≤ 5 := by
    have h1 : T.card ≤ ({a, b} : Finset V).card + 1 := card_insert_le v {a, b}
    have h2 : ({a, b} : Finset V).card ≤ ({b} : Finset V).card + 1 := card_insert_le a {b}
    simp only [card_singleton] at h2
    omega
  obtain ⟨x, hxT, hxdeg⟩ := hg T hTne hTcard
  have hge : 2 ≤ (T ∩ N x).card := by
    simp only [T, mem_insert, mem_singleton] at hxT
    rcases hxT with hx | hx | hx
    · rw [hx]
      exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨by simp [T], ha⟩,
        _,mem_inter.mpr ⟨by simp [T], hb⟩,hab_ne⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨by simp [T], (hs v a).mp ha⟩,
        _,mem_inter.mpr ⟨by simp [T], hab⟩,hvb⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨by simp [T], (hs v b).mp hb⟩,
        _,mem_inter.mpr ⟨by simp [T], (hs a b).mp hab⟩,hva⟩
  omega

/-- Two different neighbors of `v` have no common neighbor other than `v`. -/
private theorem no_four_cycle {V : Type} [DecidableEq V] {N : V → Finset V}
    (hs : ∀ v w, w ∈ N v ↔ v ∈ N w)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 → ∃ v ∈ T, (T ∩ N v).card ≤ 1)
    {v a b w : V} (ha : a ∈ N v) (hb : b ∈ N v) (hab : a ≠ b)
    (hwa : w ∈ N a) (hwb : w ∈ N b) (hwv : w ≠ v) : False := by
  let T : Finset V := {v, a, b, w}
  have hTne : T.Nonempty := ⟨v, by simp [T]⟩
  have hTcard : T.card ≤ 5 := by
    have h1 : T.card ≤ ({a, b, w} : Finset V).card + 1 := card_insert_le v {a, b, w}
    have h2 : ({a, b, w} : Finset V).card ≤ ({b, w} : Finset V).card + 1 :=
      card_insert_le a {b, w}
    have h3 : ({b, w} : Finset V).card ≤ ({w} : Finset V).card + 1 := card_insert_le b {w}
    simp only [card_singleton] at h3
    omega
  obtain ⟨x, hxT, hxdeg⟩ := hg T hTne hTcard
  have hge : 2 ≤ (T ∩ N x).card := by
    simp only [T, mem_insert, mem_singleton] at hxT
    rcases hxT with hx | hx | hx | hx
    · rw [hx]
      exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨by simp [T], ha⟩,
        _,mem_inter.mpr ⟨by simp [T], hb⟩,hab⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨by simp [T], (hs v a).mp ha⟩,
        _,mem_inter.mpr ⟨by simp [T], hwa⟩,hwv.symm⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨by simp [T], (hs v b).mp hb⟩,
        _,mem_inter.mpr ⟨by simp [T], hwb⟩,hwv.symm⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_,mem_inter.mpr ⟨by simp [T], (hs a w).mp hwa⟩,
        _,mem_inter.mpr ⟨by simp [T], (hs b w).mp hwb⟩,hab⟩
  omega

/-- A vertex `v` in `S` gives `1 + 2 * (S ∩ N v).card ≤ S.card`. -/
theorem ball_card_ge {V : Type} [DecidableEq V]
    (N : V → Finset V)
    (hs : ∀ v w, w ∈ N v ↔ v ∈ N w)
    (hn : ∀ v, v ∉ N v)
    (hg : ∀ S : Finset V, S.Nonempty → S.card ≤ 5 → ∃ v ∈ S, (S ∩ N v).card ≤ 1)
    (S : Finset V)
    (h2 : ∀ v ∈ S, 2 ≤ (S ∩ N v).card)
    {v : V} (hv : v ∈ S) :
    1 + 2 * (S ∩ N v).card ≤ S.card := by
  let A : Finset V := S ∩ N v
  have hnext : ∀ a ∈ A, ((S ∩ N a).erase v).Nonempty := by
    intro a ha
    have haS : a ∈ S := (mem_inter.mp ha).1
    have haN : a ∈ N v := (mem_inter.mp ha).2
    have hvNa : v ∈ S ∩ N a := mem_inter.mpr ⟨hv, (hs v a).mp haN⟩
    have hdeg := h2 a haS
    have herase := card_erase_add_one hvNa
    exact card_pos.mp (by omega)
  let f : V → V := fun a =>
    if h : ((S ∩ N a).erase v).Nonempty then h.choose else v
  have hf_mem : ∀ a ∈ A, f a ∈ (S ∩ N a).erase v := by
    intro a ha
    have hne := hnext a ha
    simpa only [f, dif_pos hne] using hne.choose_spec
  let B : Finset V := A.image f
  have hA_sub : A ⊆ S := inter_subset_left
  have hB_sub : B ⊆ S := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    exact (mem_inter.mp (mem_erase.mp (hf_mem a ha)).2).1
  have hvA : v ∉ A := fun h => hn v (mem_inter.mp h).2
  have hvB : v ∉ B := by
    intro h
    obtain ⟨a, ha, hfa⟩ := mem_image.mp h
    exact (mem_erase.mp (hf_mem a ha)).1 hfa
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro w hwA hwB
    obtain ⟨a, haA, rfl⟩ := mem_image.mp hwB
    have hf := mem_erase.mp (hf_mem a haA)
    exact no_triangle hs hn hg (mem_inter.mp haA).2 (mem_inter.mp hwA).2 (mem_inter.mp hf.2).2
  have hinj : Set.InjOn f A := by
    intro a ha b hb hfab
    by_contra hab
    have hfa := mem_erase.mp (hf_mem a ha)
    have hfb := mem_erase.mp (hf_mem b hb)
    have hwb : f a ∈ N b := hfab ▸ (mem_inter.mp hfb.2).2
    exact no_four_cycle hs hg (mem_inter.mp ha).2 (mem_inter.mp hb).2 hab
      (mem_inter.mp hfa.2).2 hwb hfa.1
  have hBcard : B.card = A.card := card_image_of_injOn hinj
  have hsub : insert v (A ∪ B) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxAB
    · exact hv
    · rcases mem_union.mp hxAB with hxA | hxB
      · exact hA_sub hxA
      · exact hB_sub hxB
  have hvAB : v ∉ A ∪ B := by
    simp [hvA, hvB]
  have hcard : (insert v (A ∪ B)).card = 1 + A.card + B.card := by
    rw [card_insert_of_not_mem hvAB, card_union_of_disjoint hdisj]
    omega
  have hle : (insert v (A ∪ B)).card ≤ S.card := card_le_card hsub
  change 1 + 2 * A.card ≤ S.card
  omega

#print axioms ball_card_ge

end CyclePorts
