import CycleBall
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Degree bound for a small core

Each vertex of the set `S` has two or more neighbors in `S`.
Let `H` contain the vertices of induced degree three or more.
If `S` has eight or fewer vertices, then a nonempty `S` satisfies `6 + |H| ≤ |S|`.
-/

namespace CyclePorts

open Finset

/-- The graph has no five-cycle. -/
private theorem no_five_cycle {V : Type} [DecidableEq V] {N : V → Finset V}
    (hs : ∀ v w, w ∈ N v ↔ v ∈ N w)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 → ∃ v ∈ T, (T ∩ N v).card ≤ 1)
    {v a b b' a' : V}
    (ha : a ∈ N v) (ha' : a' ∈ N v) (haa' : a ≠ a')
    (hb : b ∈ N a) (hbv : b ≠ v) (hba' : b ≠ a')
    (hb' : b' ∈ N a') (hb'v : b' ≠ v) (hb'a : b' ≠ a)
    (hbb' : b' ∈ N b) : False := by
  let T : Finset V := {v, a, b, b', a'}
  have hTne : T.Nonempty := ⟨v, by simp [T]⟩
  have hTcard : T.card ≤ 5 := by
    have h1 : T.card ≤ ({a, b, b', a'} : Finset V).card + 1 := card_insert_le v {a, b, b', a'}
    have h2 : ({a, b, b', a'} : Finset V).card ≤ ({b, b', a'} : Finset V).card + 1 :=
      card_insert_le a {b, b', a'}
    have h3 : ({b, b', a'} : Finset V).card ≤ ({b', a'} : Finset V).card + 1 :=
      card_insert_le b {b', a'}
    have h4 : ({b', a'} : Finset V).card ≤ ({a'} : Finset V).card + 1 :=
      card_insert_le b' {a'}
    simp only [card_singleton] at h4
    omega
  obtain ⟨x, hxT, hxdeg⟩ := hg T hTne hTcard
  have hge : 2 ≤ (T ∩ N x).card := by
    simp only [T, mem_insert, mem_singleton] at hxT
    rcases hxT with hx | hx | hx | hx | hx
    · rw [hx]
      exact one_lt_card.mpr ⟨_, mem_inter.mpr ⟨by simp [T], ha⟩,
        _, mem_inter.mpr ⟨by simp [T], ha'⟩, haa'⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_, mem_inter.mpr ⟨by simp [T], (hs v a).mp ha⟩,
        _, mem_inter.mpr ⟨by simp [T], hb⟩, hbv.symm⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_, mem_inter.mpr ⟨by simp [T], (hs a b).mp hb⟩,
        _, mem_inter.mpr ⟨by simp [T], hbb'⟩, hb'a.symm⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_, mem_inter.mpr ⟨by simp [T], (hs b b').mp hbb'⟩,
        _, mem_inter.mpr ⟨by simp [T], (hs a' b').mp hb'⟩, hba'⟩
    · rw [hx]
      exact one_lt_card.mpr ⟨_, mem_inter.mpr ⟨by simp [T], (hs v a').mp ha'⟩,
        _, mem_inter.mpr ⟨by simp [T], hb'⟩, hb'v.symm⟩
  omega

/-- Six or more vertices of the core have degree two. -/
theorem small_core {V : Type} [DecidableEq V]
    (N : V → Finset V)
    (hs : ∀ v w, w ∈ N v ↔ v ∈ N w)
    (hn : ∀ v, v ∉ N v)
    (hg : ∀ T : Finset V, T.Nonempty → T.card ≤ 5 → ∃ v ∈ T, (T ∩ N v).card ≤ 1)
    (S : Finset V)
    (hS : S.Nonempty)
    (hu : S.card ≤ 8)
    (h2 : ∀ x ∈ S, 2 ≤ (S ∩ N x).card) :
    6 + (S.filter fun x => 3 ≤ (S ∩ N x).card).card ≤ S.card := by
  let H : Finset V := S.filter fun x => 3 ≤ (S ∩ N x).card
  change 6 + H.card ≤ S.card
  by_cases hH : H.Nonempty
  · obtain ⟨v, hvH⟩ := hH
    have hv : v ∈ S := (mem_filter.mp hvH).1
    have hv3 : 3 ≤ (S ∩ N v).card := (mem_filter.mp hvH).2
    let A : Finset V := S ∩ N v
    have hball : 1 + 2 * A.card ≤ S.card := ball_card_ge N hs hn hg S h2 hv
    have hAcard : A.card = 3 := by
      change 3 ≤ A.card at hv3
      omega
    let C : V → Finset V := fun a => (S ∩ N a).erase v
    let B : Finset V := A.biUnion C
    have hCge : ∀ a ∈ A, 1 ≤ (C a).card := by
      intro a ha
      have haS : a ∈ S := (mem_inter.mp ha).1
      have haN : a ∈ N v := (mem_inter.mp ha).2
      have hvNa : v ∈ S ∩ N a := mem_inter.mpr ⟨hv, (hs v a).mp haN⟩
      have hdeg := h2 a haS
      have herase : (C a).card + 1 = (S ∩ N a).card := card_erase_add_one hvNa
      omega
    have hCdisj : (A : Set V).PairwiseDisjoint C := by
      intro a₁ ha₁ a₂ ha₂ hne
      rw [Function.onFun, disjoint_left]
      intro w hw₁ hw₂
      have hw₁' := mem_erase.mp hw₁
      have hw₂' := mem_erase.mp hw₂
      exact no_four_cycle hs hg (mem_inter.mp ha₁).2 (mem_inter.mp ha₂).2 hne
        (mem_inter.mp hw₁'.2).2 (mem_inter.mp hw₂'.2).2 hw₁'.1
    have hBsum : B.card = ∑ a ∈ A, (C a).card := card_biUnion hCdisj
    have hsum_ge : ∀ T : Finset V, T ⊆ A → T.card ≤ ∑ a ∈ T, (C a).card := by
      intro T hTA
      induction T using Finset.induction with
      | empty => simp
      | @insert a T ha ih =>
        rw [card_insert_of_not_mem ha, sum_insert ha]
        have ha1 := hCge a (hTA (mem_insert_self a T))
        have hih := ih (fun x hx => hTA (mem_insert_of_mem hx))
        omega
    have hBge : 3 ≤ B.card := by
      have hle := hsum_ge A Subset.rfl
      omega
    have hA_sub : A ⊆ S := inter_subset_left
    have hB_sub : B ⊆ S := by
      intro w hw
      obtain ⟨a, _, hwa⟩ := mem_biUnion.mp hw
      exact (mem_inter.mp (mem_erase.mp hwa).2).1
    have hvA : v ∉ A := fun h => hn v (mem_inter.mp h).2
    have hvB : v ∉ B := by
      intro h
      obtain ⟨a, _, hva⟩ := mem_biUnion.mp h
      exact (mem_erase.mp hva).1 rfl
    have hAB : Disjoint A B := by
      rw [disjoint_left]
      intro w hwA hwB
      obtain ⟨a, haA, hwa⟩ := mem_biUnion.mp hwB
      exact no_triangle hs hn hg (mem_inter.mp haA).2 (mem_inter.mp hwA).2
        (mem_inter.mp (mem_erase.mp hwa).2).2
    let U : Finset V := insert v (A ∪ B)
    have hU_sub : U ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxAB
      · exact hv
      · rcases mem_union.mp hxAB with hxA | hxB
        · exact hA_sub hxA
        · exact hB_sub hxB
    have hU_card : U.card = 1 + A.card + B.card := by
      have hvAB : v ∉ A ∪ B := by simp [hvA, hvB]
      rw [card_insert_of_not_mem hvAB, card_union_of_disjoint hAB]
      omega
    have hB_nbr_U : ∀ {a b y : V}, a ∈ A → b ∈ C a → y ∈ S ∩ N b → y ∈ U → y = a := by
      intro a b y haA hba hyNb hyU
      have hb_er := mem_erase.mp hba
      have hbNa : b ∈ N a := (mem_inter.mp hb_er.2).2
      have hbB : b ∈ B := mem_biUnion.mpr ⟨a, haA, hba⟩
      rcases mem_insert.mp hyU with hyv | hyAB
      · exact (no_triangle hs hn hg (mem_inter.mp haA).2
          ((hs b v).mp (hyv ▸ (mem_inter.mp hyNb).2)) hbNa).elim
      · rcases mem_union.mp hyAB with hyA | hyB
        · by_cases hya : y = a
          · exact hya
          · exact (no_four_cycle hs hg (mem_inter.mp haA).2 (mem_inter.mp hyA).2 (Ne.symm hya)
              hbNa ((hs b y).mp (mem_inter.mp hyNb).2) hb_er.1).elim
        · obtain ⟨a', ha'A, hya'⟩ := mem_biUnion.mp hyB
          have hy_er := mem_erase.mp hya'
          have hyNa' : y ∈ N a' := (mem_inter.mp hy_er.2).2
          by_cases haa' : a = a'
          · subst haa'
            exact (no_triangle hs hn hg hbNa hyNa' (mem_inter.mp hyNb).2).elim
          · have hba' : b ≠ a' := fun h => disjoint_left.mp hAB ha'A (h ▸ hbB)
            have hya : y ≠ a := fun h => disjoint_left.mp hAB haA (h ▸ hyB)
            exact (no_five_cycle hs hg (mem_inter.mp haA).2 (mem_inter.mp ha'A).2 haa'
              hbNa hb_er.1 hba' hyNa' hy_er.1 hya (mem_inter.mp hyNb).2).elim
    let R : Finset V := S \ U
    have hRge : 1 ≤ R.card := by
      have hBne : B.Nonempty := card_pos.mp (by omega)
      obtain ⟨b₀, hb₀B⟩ := hBne
      obtain ⟨a₀, ha₀A, hb₀C⟩ := mem_biUnion.mp hb₀B
      have hdeg := h2 b₀ (hB_sub hb₀B)
      have hnot_sub : ¬ (S ∩ N b₀) ⊆ {a₀} := by
        intro hsub
        have := card_le_card hsub
        simp only [card_singleton] at this
        omega
      obtain ⟨w, hwNb₀, hwa₀⟩ := not_subset.mp hnot_sub
      have hwne : w ≠ a₀ := by simpa using hwa₀
      have hwU : w ∉ U := fun hwU => hwne (hB_nbr_U ha₀A hb₀C hwNb₀ hwU)
      exact card_pos.mpr ⟨w, mem_sdiff.mpr ⟨(mem_inter.mp hwNb₀).1, hwU⟩⟩
    have hUR : R.card + U.card = S.card := card_sdiff_add_card_eq_card hU_sub
    have hScard : S.card = 8 := by omega
    have hBcard : B.card = 3 := by omega
    have hRcard : R.card = 1 := by omega
    obtain ⟨z, hzR⟩ := card_eq_one.mp hRcard
    have hH_sub : H ⊆ {v, z} := by
      intro x hxH
      have hxS : x ∈ S := (mem_filter.mp hxH).1
      have hx3 : 3 ≤ (S ∩ N x).card := (mem_filter.mp hxH).2
      by_cases hxU : x ∈ U
      · rcases mem_insert.mp hxU with rfl | hxAB
        · simp
        · rcases mem_union.mp hxAB with hxA | hxB
          · have hvNx : v ∈ S ∩ N x := mem_inter.mpr ⟨hv, (hs v x).mp (mem_inter.mp hxA).2⟩
            have hCx : (C x).card + 1 = (S ∩ N x).card := card_erase_add_one hvNx
            have hsplit : ∑ a ∈ A, (C a).card = (C x).card + ∑ a ∈ A.erase x, (C a).card :=
              (add_sum_erase A (fun a => (C a).card) hxA).symm
            have hrest : (A.erase x).card ≤ ∑ a ∈ A.erase x, (C a).card :=
              hsum_ge (A.erase x) (erase_subset x A)
            have her : (A.erase x).card + 1 = A.card := card_erase_add_one hxA
            omega
          · obtain ⟨a, haA, hxC⟩ := mem_biUnion.mp hxB
            have hsub : S ∩ N x ⊆ {a, z} := by
              intro y hy
              by_cases hyU : y ∈ U
              · simp [hB_nbr_U haA hxC hy hyU]
              · have hyR : y ∈ R := mem_sdiff.mpr ⟨(mem_inter.mp hy).1, hyU⟩
                rw [hzR, mem_singleton] at hyR
                simp [hyR]
            have hle1 : (S ∩ N x).card ≤ ({a, z} : Finset V).card := card_le_card hsub
            have hle2 : ({a, z} : Finset V).card ≤ ({z} : Finset V).card + 1 := card_insert_le a {z}
            simp only [card_singleton] at hle2
            omega
      · have hxR : x ∈ R := mem_sdiff.mpr ⟨hxS, hxU⟩
        rw [hzR, mem_singleton] at hxR
        simp [hxR]
    have hHle1 : H.card ≤ ({v, z} : Finset V).card := card_le_card hH_sub
    have hHle2 : ({v, z} : Finset V).card ≤ ({z} : Finset V).card + 1 := card_insert_le v {z}
    simp only [card_singleton] at hHle2
    omega
  · rw [not_nonempty_iff_eq_empty.mp hH, card_empty]
    by_contra hlt
    obtain ⟨x, hxS, hxdeg⟩ := hg S hS (by omega)
    have := h2 x hxS
    omega

#print axioms small_core

end CyclePorts
