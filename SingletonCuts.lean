import FreeComponents

/-!
# Cut budget for sparse clusters

Each singleton part has a cut of four edges.
If the partition has three or more parts, each larger part has a cut of six or more edges.
If the partition has two parts, a singleton part can reduce the other cut to four edges.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

omit [Fintype V] [DecidableEq E] in
private lemma border_card_of_card_one
    (h4 : ∀ v : V, (border g {v}).card = 4) (hA : A.card = 1) :
    (border g A).card = 4 := by
  obtain ⟨v, rfl⟩ := card_eq_one.mp hA
  exact h4 v

theorem sparse_budget (D : Finset E)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card → 6 ≤ (border g A).card)
    (hm : 2 ≤ (clusters g D univ).parts.card) :
    let C := (clusters g D univ).parts
    let L := C.filter fun A => A.card = 1
    4 * L.card + 6 * (C.card - L.card) ≤ 2 * (univ \ D).card + (if C.card = 2 then 2 else 0) := by
  dsimp only
  set P := clusters g D univ
  set C := P.parts
  set L := C.filter fun A => A.card = 1
  have hsum : ∑ A ∈ C, (border g A).card ≤ 2 * (univ \ D).card := by
    simpa [C, P, show univ \ (univ \ D) = D by ext; simp] using border_sum_le (g := g) (univ \ D)
  rcases eq_or_lt_of_le hm with h2 | h3
  · have h2' : C.card = 2 := h2.symm
    rw [if_pos h2']
    obtain ⟨A₁, A₂, hne, hC⟩ := card_eq_two.mp h2'
    have hA₁ : A₁ ∈ C := hC ▸ mem_insert_self _ _
    have hA₂ : A₂ ∈ C := hC ▸ mem_insert_of_mem (mem_singleton_self _)
    have hne₁ : 1 ≤ A₁.card := card_pos.mpr (P.nonempty_of_mem_parts hA₁)
    have hne₂ : 1 ≤ A₂.card := card_pos.mpr (P.nonempty_of_mem_parts hA₂)
    have hcompl₁ : univ \ A₁ = A₂ := by
      ext v
      simp only [mem_sdiff, mem_univ, true_and]
      constructor
      · intro hv
        have hp : P.part v ∈ ({A₁, A₂} : Finset (Finset V)) := hC ▸ P.part_mem.mpr (mem_univ v)
        rcases mem_insert.mp hp with heq | heq
        · exact (hv (heq ▸ P.mem_part_self.mpr (mem_univ v))).elim
        · exact mem_singleton.mp heq ▸ P.mem_part_self.mpr (mem_univ v)
      · intro hv hv₁
        exact hne (P.eq_of_mem_parts hA₁ hA₂ hv₁ hv)
    have hsum' : (border g A₁).card + (border g A₂).card ≤ 2 * (univ \ D).card := by
      rwa [hC, sum_pair hne] at hsum
    have hbeq : (border g A₂).card = (border g A₁).card := by
      rw [← hcompl₁, compl_border]
    have hL : L.card = (if A₁.card = 1 then 1 else 0) + (if A₂.card = 1 then 1 else 0) := by
      simp only [L, hC, card_filter, sum_pair hne]
    by_cases c₁ : A₁.card = 1 <;> by_cases c₂ : A₂.card = 1
    · have hb₁ := border_card_of_card_one h4 c₁
      simp [hL, h2', c₁, c₂] at *
      omega
    · have hb₁ := border_card_of_card_one h4 c₁
      simp [hL, h2', c₁, c₂] at *
      omega
    · have hb₂ := border_card_of_card_one h4 c₂
      simp [hL, h2', c₁, c₂] at *
      omega
    · have hb₁ : 6 ≤ (border g A₁).card := h6 A₁ (by omega) (by rw [hcompl₁]; omega)
      simp [hL, h2', c₁, c₂] at *
      omega
  · have hne2 : C.card ≠ 2 := by omega
    rw [if_neg hne2, add_zero]
    have hLsub : L ⊆ C := filter_subset _ _
    have hsplit : ∑ A ∈ C, (border g A).card =
        (∑ A ∈ L, (border g A).card) + ∑ A ∈ C \ L, (border g A).card := by
      rw [add_comm, sum_sdiff hLsub]
    have hlowL : 4 * L.card = ∑ A ∈ L, (border g A).card := by
      calc
        4 * L.card = ∑ _ ∈ L, 4 := by simp [mul_comm]
        _ = ∑ A ∈ L, (border g A).card :=
          sum_congr rfl fun A hA => (border_card_of_card_one h4 (mem_filter.mp hA).2).symm
    have hlowR : 6 * (C \ L).card ≤ ∑ A ∈ C \ L, (border g A).card := by
      calc
        6 * (C \ L).card = ∑ _ ∈ C \ L, 6 := by simp [mul_comm]
        _ ≤ ∑ A ∈ C \ L, (border g A).card := sum_le_sum fun A hA => by
          have hAC : A ∈ C := (mem_sdiff.mp hA).1
          have hA1 : A.card ≠ 1 := fun h1 => (mem_sdiff.mp hA).2 (mem_filter.mpr ⟨hAC, h1⟩)
          have hA2 : 2 ≤ A.card := by
            have := card_pos.mpr (P.nonempty_of_mem_parts hAC)
            omega
          have herase : 1 < (C.erase A).card := by
            rw [card_erase_of_mem hAC]
            omega
          obtain ⟨B₁, hB₁, B₂, hB₂, hBne⟩ := one_lt_card.mp herase
          obtain ⟨b₁, hb₁⟩ := P.nonempty_of_mem_parts (mem_of_mem_erase hB₁)
          obtain ⟨b₂, hb₂⟩ := P.nonempty_of_mem_parts (mem_of_mem_erase hB₂)
          have hb₁c : b₁ ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _, fun h =>
            (ne_of_mem_erase hB₁) (P.eq_of_mem_parts (mem_of_mem_erase hB₁) hAC hb₁ h)⟩
          have hb₂c : b₂ ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _, fun h =>
            (ne_of_mem_erase hB₂) (P.eq_of_mem_parts (mem_of_mem_erase hB₂) hAC hb₂ h)⟩
          have hbne : b₁ ≠ b₂ := fun h =>
            hBne (P.eq_of_mem_parts (mem_of_mem_erase hB₁) (mem_of_mem_erase hB₂) hb₁ (h ▸ hb₂))
          exact h6 A hA2 (one_lt_card.mpr ⟨b₁, hb₁c, b₂, hb₂c, hbne⟩)
    have hcard : (C \ L).card = C.card - L.card := card_sdiff hLsub
    omega

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.sparse_budget

/-!
# One-vertex components

If the singleton parts are independent, their cuts are disjoint.
Each cut contains four edges of `univ \ D`.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private lemma border_disjoint_single {D : Finset E} {u v : V}
    (hs : ∀ e : E, (g e).1 ≠ (g e).2 →
      {(g e).1} ∈ (clusters g D univ).parts → {(g e).2} ∉ (clusters g D univ).parts)
    (hu : {u} ∈ (clusters g D univ).parts) (hv : {v} ∈ (clusters g D univ).parts)
    (huv : u ≠ v) :
    Disjoint (border g {u}) (border g {v}) := by
  rw [disjoint_left]
  intro e heu hev
  simp only [mem_border, mem_singleton] at heu hev
  by_cases h1 : (g e).1 = u
  · have h2 : (g e).2 = v := by
      have h1v : (g e).1 ≠ v := by rwa [h1]
      tauto
    have hne : (g e).1 ≠ (g e).2 := by rwa [h1, h2]
    exact hs e hne (h1 ▸ hu) (h2 ▸ hv)
  · have h2 : (g e).2 = u := by tauto
    have h1v : (g e).1 = v := by
      have h2v : (g e).2 ≠ v := by rwa [h2]
      tauto
    have hne : (g e).1 ≠ (g e).2 := by rw [h1v, h2]; exact huv.symm
    exact hs e hne (h1v ▸ hv) (h2 ▸ hu)

theorem single_budget (D : Finset E)
    (h4 : ∀ v : V, (border g {v}).card = 4)
    (hs : ∀ e : E, (g e).1 ≠ (g e).2 →
      {(g e).1} ∈ (clusters g D univ).parts → {(g e).2} ∉ (clusters g D univ).parts) :
    4 * ((clusters g D univ).parts.filter fun A => A.card = 1).card ≤
      (univ \ D).card := by
  set S := (clusters g D univ).parts.filter fun A => A.card = 1
  have hsub : S.biUnion (border g) ⊆ univ \ D :=
    biUnion_subset.mpr fun A hA => component_border (by
      rw [show univ \ (univ \ D) = D by ext; simp]
      exact (mem_filter.mp hA).1)
  have hpw : (S : Set (Finset V)).PairwiseDisjoint (border g) := by
    intro A hA B hB hAB
    obtain ⟨hAp, hAc⟩ := mem_filter.mp hA
    obtain ⟨hBp, hBc⟩ := mem_filter.mp hB
    obtain ⟨u, rfl⟩ := card_eq_one.mp hAc
    obtain ⟨v, rfl⟩ := card_eq_one.mp hBc
    exact border_disjoint_single hs hAp hBp fun h => hAB (by rw [h])
  have hcard : (S.biUnion (border g)).card = 4 * S.card := by
    rw [card_biUnion hpw]
    calc
      ∑ A ∈ S, (border g A).card = ∑ _A ∈ S, 4 := by
        refine sum_congr rfl fun A hA => ?_
        obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
        exact h4 v
      _ = 4 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [← hcard]
  exact card_le_card hsub

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.single_budget

/-!
# Quotient cut levels

Contract the components of an edge set `D`.
Use a part with two or more vertices as the root if one exists.
The cut requirements then allow level three for all larger parts and level two for the singletons.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private lemma small_side_bound
    (D : Finset E) (h4 : ∀ v : V, (border g {v}).card = 4)
    {r : ↥(clusters g D univ).parts}
    (hr : ∀ u : ↥(clusters g D univ).parts, 2 ≤ u.val.card → 2 ≤ r.val.card)
    (S : Finset ↥(clusters g D univ).parts) :
    let P := clusters g D univ
    let π : V → ↥P.parts := fun v => ⟨P.part v, P.part_mem.mpr (mem_univ _)⟩
    let T : Finset V := univ.filter fun v => π v ∈ S
    T.card ≤ 1 →
      2 * demand r (fun u => if u.val.card = 1 then 2 else 3) S ≤ (border g T).card ∧
        Even (border g T).card := by
  intro P π T hT
  have hsub : ∀ u ∈ S, u.val ⊆ T := fun u hu v hv =>
    mem_filter.mpr ⟨mem_univ v, by
      have hp : π v = u := Subtype.ext (P.part_eq_of_mem u.2 hv)
      rwa [hp]⟩
  have hpos : ∀ u : ↥P.parts, 1 ≤ u.val.card := fun u =>
    (P.nonempty_of_mem_parts u.2).card_pos
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with h0 | h1
  · have hT0 : T = ∅ := card_eq_zero.mp h0
    have hS0 : ∀ u : ↥P.parts, u ∉ S := fun u hu => by
      have := card_le_card (hsub u hu)
      have := hpos u
      omega
    have hd : demand r (fun u => if u.val.card = 1 then 2 else 3) S = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun u _ => ?_)
      simp [hS0 u, hS0 r]
    have hb : border g T = ∅ := by
      ext e
      simp [hT0]
    simp [hd, hb]
  · obtain ⟨v, hv⟩ := card_eq_one.mp h1
    have hcard : (border g T).card = 4 := by
      rw [hv]
      exact h4 v
    have hd : demand r (fun u => if u.val.card = 1 then 2 else 3) S ≤ 2 := by
      refine Finset.sup_le fun u _ => ?_
      dsimp only
      split_ifs with hiff h1u
      · omega
      · omega
      · exfalso
        have h2u : 2 ≤ u.val.card := by
          have := hpos u
          omega
        by_cases hu : u ∈ S
        · have := card_le_card (hsub u hu)
          omega
        · have hrS : r ∈ S := by tauto
          have := card_le_card (hsub r hrS)
          have := hr u h2u
          omega
    exact ⟨by omega, by rw [hcard]; exact ⟨2, rfl⟩⟩

theorem quotient_levels [Nonempty V]
    (D : Finset E) (h4 : ∀ v : V, (border g {v}).card = 4)
    (h6 : ∀ A : Finset V, 2 ≤ A.card → 2 ≤ (univ \ A).card →
      6 ≤ (border g A).card ∧ Even (border g A).card) :
    let C := (clusters g D univ).parts
    let π : V → ↥C := fun v => ⟨(clusters g D univ).part v,
      (clusters g D univ).part_mem.mpr (mem_univ _)⟩
    let H : E → ↥C × ↥C := fun e => (π (g e).1, π (g e).2)
    ∃ r : ↥C, supports H r (fun u => if u.val.card = 1 then 2 else 3) := by
  intro C π H
  have hex : ∃ r : ↥C, ∀ u : ↥C, 2 ≤ u.val.card → 2 ≤ r.val.card := by
    by_cases h : ∃ u : ↥C, 2 ≤ u.val.card
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, fun _ _ => hr⟩
    · exact ⟨π (Classical.arbitrary V), fun u hu => False.elim (h ⟨u, hu⟩)⟩
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, fun B => ?_⟩
  let A : Finset V := univ.filter fun v => π v ∈ B
  have hborder : border H B = border g A := by
    ext e
    simp [H, A]
  rw [hborder]
  by_cases hA : 2 ≤ A.card
  · by_cases hAc : 2 ≤ (univ \ A).card
    · have ⟨h6c, h6e⟩ := h6 A hA hAc
      have hd : demand r (fun u => if u.val.card = 1 then 2 else 3) B ≤ 3 :=
        Finset.sup_le fun u _ => by
          dsimp only
          split_ifs <;> omega
      exact ⟨by omega, h6e⟩
    · have hAc1 : (univ \ A).card ≤ 1 := by omega
      have hT : (univ.filter fun v => π v ∈ univ \ B) = univ \ A := by
        ext v
        simp [A]
      have hs := small_side_bound D h4 hr (univ \ B) (by rwa [hT])
      have hEq : demand r (fun u => if u.val.card = 1 then 2 else 3) (univ \ B) =
          demand r (fun u => if u.val.card = 1 then 2 else 3) B := demand_compl _ _ B
      rwa [hT, hEq, compl_border] at hs
  · exact small_side_bound D h4 hr B (show A.card ≤ 1 by omega)

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.quotient_levels
