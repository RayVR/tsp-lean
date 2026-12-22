import CycleMidpoint.Translation
import StrictCuts

/-!
# Lift a rooted midpoint through a minimal tight shore

A minimal tight shore contracts to one rooted atomic point. A rooted midpoint
of that point lifts without changing any edge outside the shore.
-/

namespace FractionalCuts

open Finset
open scoped BigOperators

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Contract the complement of `S` to one root. -/
def shorePoint (x : V → V → ℝ) (S : Finset V) :
    Option ↥S → Option ↥S → ℝ :=
  PairMeanCost.contract (RailBridge.Paired.sideVertex S) x

private theorem sideVertex_surjective {S : Finset V} (hSc : Sᶜ.Nonempty) :
    Function.Surjective (RailBridge.Paired.sideVertex S) := by
  rintro (_ | v)
  · obtain ⟨u, hu⟩ := hSc
    exact ⟨u, RailBridge.Paired.side_none S (mem_compl.mp hu)⟩
  · exact ⟨v, RailBridge.Paired.side_some S v⟩

private theorem shorePoint_feasible {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S : Finset V} (hScne : Sᶜ.Nonempty)
    (ht : cutWeight x S = 2) : SubtourFeasible (shorePoint x S) := by
  let p := RailBridge.Paired.sideVertex S
  have hp : Function.Surjective p := sideVertex_surjective hScne
  have hcut : ∀ T : Finset (Option ↥S), T.Nonempty → T ≠ univ →
      2 ≤ cutWeight (shorePoint x S) T := by
    intro T hT hTu
    exact PairMeanCost.contract_cut_ge hp hx.subtour T hT hTu
  refine ⟨PairMeanCost.contract_symm p hx.symm,
    PairMeanCost.contract_diag p x,
    PairMeanCost.contract_nonneg p hx.nonneg, ?_, hcut⟩
  rintro (_ | v)
  · change cutWeight (PairMeanCost.contract p x) {none} = 2
    rw [PairMeanCost.cutWeight_contract]
    have heq : (univ.filter fun u : V => p u ∈ ({none} : Finset (Option ↥S))) = Sᶜ := by
      ext u
      by_cases hu : u ∈ S
      · simp [p, RailBridge.Paired.sideVertex, hu]
      · simp [p, RailBridge.Paired.sideVertex, hu]
    rw [heq, cutWeight_compl hx.symm, ht]
  · change cutWeight (PairMeanCost.contract p x) {some v} = 2
    rw [PairMeanCost.cutWeight_contract]
    have heq :
        (univ.filter fun u : V => p u ∈ ({some v} : Finset (Option ↥S))) = {v.1} := by
      ext u
      by_cases hu : u ∈ S
      · simp [p, RailBridge.Paired.sideVertex, hu, Subtype.ext_iff]
      · simp [p, RailBridge.Paired.sideVertex, hu]
    rw [heq]
    exact hx.degree_two v

/-- Replace only the entries with both ends in `S`. -/
def shoreLift (x : V → V → ℝ) (S : Finset V)
    (a : Option ↥S → Option ↥S → ℝ) (u v : V) : ℝ :=
  if hu : u ∈ S then
    if hv : v ∈ S then a (some ⟨u, hu⟩) (some ⟨v, hv⟩) else x u v
  else x u v

private theorem shorePoint_some_some (x : V → V → ℝ) (S : Finset V)
    (u v : S) (huv : u ≠ v) : shorePoint x S (some u) (some v) = x u v := by
  classical
  unfold shorePoint PairMeanCost.contract
  simp only [Option.some.injEq, huv, ↓reduceIte]
  have hu :
      (univ.filter fun w : V => RailBridge.Paired.sideVertex S w = some u) = {u.1} := by
    ext w
    by_cases hw : w ∈ S
    · simp [RailBridge.Paired.sideVertex, hw, Subtype.ext_iff]
    · simp [RailBridge.Paired.sideVertex, hw]
  have hv :
      (univ.filter fun w : V => RailBridge.Paired.sideVertex S w = some v) = {v.1} := by
    ext w
    by_cases hw : w ∈ S
    · simp [RailBridge.Paired.sideVertex, hw, Subtype.ext_iff]
    · simp [RailBridge.Paired.sideVertex, hw]
  rw [hu, hv]
  simp

private theorem shorePoint_root_some (x : V → V → ℝ) (S : Finset V)
    (u : S) : shorePoint x S none (some u) = ∑ v ∈ Sᶜ, x v u := by
  classical
  unfold shorePoint PairMeanCost.contract
  rw [if_neg (by simp)]
  have hn :
      (univ.filter fun w : V => RailBridge.Paired.sideVertex S w = none) = Sᶜ := by
    ext w
    by_cases hw : w ∈ S
    · simp [RailBridge.Paired.sideVertex, hw]
    · simp [RailBridge.Paired.sideVertex, hw]
  have hu :
      (univ.filter fun w : V => RailBridge.Paired.sideVertex S w = some u) = {u.1} := by
    ext w
    by_cases hw : w ∈ S
    · simp [RailBridge.Paired.sideVertex, hw, Subtype.ext_iff]
    · simp [RailBridge.Paired.sideVertex, hw]
  rw [hn, hu]
  simp

private theorem three_le_card_of_no_internal_unit {x : V → V → ℝ}
    (hx : SubtourFeasible x) {S : Finset V} (hcard : 2 ≤ S.card)
    (ht : cutWeight x S = 2)
    (hnoUnit : ∀ i ∈ S, ∀ j ∈ S, x i j ≠ 1) : 3 ≤ S.card := by
  by_contra h
  have htwo : S.card = 2 := by omega
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp htwo
  have hp := TourMoments.cut_pair hx huv
  have huvOne : x u v = 1 := by linarith
  exact hnoUnit u (by simp) v (by simp) huvOne

private theorem shorePoint_half_edges {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hhalf : ∀ i j, x i j = 0 ∨ x i j = 1 / 2 ∨ x i j = 1)
    {S : Finset V} (hcard : 3 ≤ S.card) (hScne : Sᶜ.Nonempty)
    (ht : cutWeight x S = 2)
    (hmin : ∀ U : Finset V, U ⊂ S → 2 ≤ U.card → cutWeight x U ≠ 2)
    (hnoUnit : ∀ i ∈ S, ∀ j ∈ S, x i j ≠ 1) :
    ∀ i j, shorePoint x S i j = 0 ∨ shorePoint x S i j = 1 / 2 := by
  have hSne : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hcard)
  have hy := shorePoint_feasible hx hScne ht
  have hxNat (i j : V) : ∃ k : ℕ, 2 * x i j = k := by
    rcases hhalf i j with h | h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨2, by rw [h]; norm_num⟩
  have hrootHalf (v : S) :
      shorePoint x S none (some v) = 0 ∨ shorePoint x S none (some v) = 1 / 2 := by
    obtain ⟨n, hn⟩ := TightChain.exists_nat_two_mul_sum Sᶜ (fun w => x w v) fun w _ => hxNat w v
    rw [← shorePoint_root_some x S v] at hn
    have hne : (none : Option ↥S) ≠ some v := by simp
    have hproper : ({none, some v} : Finset (Option ↥S)) ≠ univ := by
      intro h
      have hc := congrArg card h
      rw [card_pair hne, card_univ, Fintype.card_option, Fintype.card_coe] at hc
      omega
    have hcut := hy.subtour {none, some v} (by simp) hproper
    rw [TourMoments.cut_pair hy hne] at hcut
    have hle : shorePoint x S none (some v) ≤ 1 := by linarith
    have hnn := hy.nonneg none (some v)
    have hnle : n ≤ 2 := by
      have : (n : ℝ) ≤ 2 := by linarith
      exact_mod_cast this
    interval_cases n
    · left
      norm_num at hn
      linarith
    · right
      norm_num at hn
      linarith
    · exfalso
      norm_num at hn
      have hone : shorePoint x S none (some v) = 1 := by linarith
      have hexternal : (∑ w ∈ Sᶜ, x v w) = 1 := by
        calc
          (∑ w ∈ Sᶜ, x v w) = ∑ w ∈ Sᶜ, x w v :=
            sum_congr rfl fun w _ => hx.symm v w
          _ = shorePoint x S none (some v) := (shorePoint_root_some x S v).symm
          _ = 1 := hone
      have hinternal : (∑ w ∈ S, x v w) = 1 := by
        have hsplit := sum_add_sum_compl S (fun w => x v w)
        rw [hx.row_sum, hexternal] at hsplit
        linarith
      have herase := FractionalCuts.cutWeight_erase hx.symm hx.diag_zero v.property
      rw [ht, hinternal, hexternal] at herase
      apply hmin (S.erase v) (erase_ssubset v.property) (by
        rw [card_erase_of_mem v.property]
        omega)
      linarith
  rintro (_ | u) (_ | v)
  · left
    exact PairMeanCost.contract_diag _ _ _
  · exact hrootHalf v
  · rw [hy.symm]
    exact hrootHalf u
  · by_cases huv : u = v
    · subst v
      left
      exact PairMeanCost.contract_diag _ _ _
    · rw [shorePoint_some_some x S u v huv]
      rcases hhalf u v with h | h | h
      · exact .inl h
      · exact .inr h
      · exact (hnoUnit u u.property v v.property h).elim

private theorem preimage_no_root_card {S : Finset V} (B : Finset (Option ↥S))
    (hnone : none ∉ B) :
    (univ.filter fun u : V => RailBridge.Paired.sideVertex S u ∈ B).card = B.card := by
  classical
  let U := univ.filter fun u : V => RailBridge.Paired.sideVertex S u ∈ B
  refine card_bij (fun u _ => RailBridge.Paired.sideVertex S u) (fun u hu => (mem_filter.mp hu).2) ?_ ?_
  · intro u hu v hv h
    have huS : u ∈ S := by
      by_contra huS
      have : none ∈ B := by simpa [RailBridge.Paired.sideVertex, huS] using (mem_filter.mp hu).2
      exact hnone this
    have hvS : v ∈ S := by
      by_contra hvS
      have : none ∈ B := by simpa [RailBridge.Paired.sideVertex, hvS] using (mem_filter.mp hv).2
      exact hnone this
    simpa [RailBridge.Paired.sideVertex, huS, hvS, Subtype.ext_iff] using h
  · intro z hz
    cases z with
    | none => exact (hnone hz).elim
    | some z =>
      refine ⟨z.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa [RailBridge.Paired.sideVertex, z.property] using hz
      · exact RailBridge.Paired.side_some S z

private theorem shorePoint_atomic_cuts {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hhalf : ∀ i j, x i j = 0 ∨ x i j = 1 / 2 ∨ x i j = 1)
    {S : Finset V}
    (hmin : ∀ U : Finset V, U ⊂ S → 2 ≤ U.card → cutWeight x U ≠ 2) :
    ∀ A : Finset (Option ↥S), 2 ≤ A.card → 2 ≤ Aᶜ.card →
      3 ≤ cutWeight (shorePoint x S) A := by
  have hxNat (i j : V) : ∃ k : ℕ, 2 * x i j = k := by
    rcases hhalf i j with h | h | h
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨2, by rw [h]; norm_num⟩
  intro A hA hAc
  let B := if none ∈ A then Aᶜ else A
  have hnone : none ∉ B := by
    by_cases h : none ∈ A <;> simp [B, h]
  have hB : 2 ≤ B.card := by
    unfold B
    split <;> assumption
  have hBc : 2 ≤ Bᶜ.card := by
    unfold B
    split
    · simpa using hA
    · exact hAc
  let U := univ.filter fun u : V => RailBridge.Paired.sideVertex S u ∈ B
  have hUS : U ⊆ S := by
    intro u hu
    by_cases huS : u ∈ S
    · exact huS
    · have : none ∈ B := by
        simpa [U, RailBridge.Paired.sideVertex, huS] using hu
      exact (hnone this).elim
  have hcardU : U.card = B.card := preimage_no_root_card B hnone
  have hproper : U ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hUS, ?_⟩
    intro hUS_eq
    have hBcCard : Bᶜ.card = 1 := by
      have hcardTotal := card_add_card_compl B
      have hSCard : S.card = B.card := by rw [← hcardU, hUS_eq]
      rw [Fintype.card_option, Fintype.card_coe, hSCard] at hcardTotal
      omega
    omega
  have hcutB : cutWeight (shorePoint x S) B = cutWeight x U := by
    exact PairMeanCost.cutWeight_contract _ _ B
  have hcutA : cutWeight (shorePoint x S) A = cutWeight (shorePoint x S) B := by
    unfold B
    split
    · exact (cutWeight_compl (PairMeanCost.contract_symm _ hx.symm) A).symm
    · rfl
  have hge2 : 2 ≤ cutWeight x U := by
    apply hx.subtour U
    · rw [← card_pos, hcardU]
      omega
    · intro hU
      have hS : S = univ := Finset.eq_univ_of_forall fun v =>
        hproper.subset (hU.symm ▸ mem_univ v)
      exact hproper.ne (hU.trans hS.symm)
  obtain ⟨n, hn⟩ := TightChain.cutWeight_nat_of_half_integral hx hxNat U
  have hn2 : n ≠ 2 := by
    intro hn2
    apply hmin U hproper (by rw [hcardU]; omega)
    rw [hn, hn2]
    norm_num
  rw [hcutA, hcutB, hn]
  rw [hn] at hge2
  have : 2 ≤ n := by exact_mod_cast hge2
  exact_mod_cast (show 3 ≤ n by omega)

omit [Fintype V] in
private theorem shoreLift_outside (x : V → V → ℝ) (S : Finset V)
    (a : Option ↥S → Option ↥S → ℝ) {u v : V}
    (h : u ∉ S ∨ v ∉ S) : shoreLift x S a u v = x u v := by
  rcases h with hu | hv
  · simp [shoreLift, hu]
  · by_cases hu : u ∈ S <;> simp [shoreLift, hu, hv]

omit [Fintype V] in
private theorem shoreLift_inside (x : V → V → ℝ) (S : Finset V)
    (a : Option ↥S → Option ↥S → ℝ) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    shoreLift x S a u v = a (some ⟨u, hu⟩) (some ⟨v, hv⟩) := by
  simp [shoreLift, hu, hv]

private theorem shoreLift_row {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S : Finset V} {a : Option ↥S → Option ↥S → ℝ}
    (ha : SubtourFeasible a)
    (hroot : ∀ j, a none j = shorePoint x S none j) (u : V) :
    ∑ v, shoreLift x S a u v = 2 := by
  classical
  by_cases hu : u ∈ S
  · let us : S := ⟨u, hu⟩
    have haRow := ha.row_sum (some us)
    rw [Fintype.sum_option] at haRow
    have hrootEdge : a (some us) none = ∑ v ∈ Sᶜ, x u v := by
      rw [ha.symm, hroot, shorePoint_root_some]
      exact sum_congr rfl fun v _ => hx.symm v u
    have hinternal :
        (∑ v ∈ S, shoreLift x S a u v) = ∑ v : S, a (some us) (some v) := by
      rw [sum_subtype S (fun _ => Iff.rfl)]
      exact sum_congr rfl fun v _ => shoreLift_inside x S a hu v.property
    have hexternal :
        (∑ v ∈ Sᶜ, shoreLift x S a u v) = ∑ v ∈ Sᶜ, x u v := by
      exact sum_congr rfl fun v hv => shoreLift_outside x S a (.inr (mem_compl.mp hv))
    rw [← sum_add_sum_compl S]
    rw [hinternal, hexternal, ← hrootEdge]
    linarith
  · have heq : shoreLift x S a u = x u := by
      funext v
      exact shoreLift_outside x S a (.inl hu)
    rw [heq, hx.row_sum]

private theorem shoreLift_symm {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S : Finset V} {a : Option ↥S → Option ↥S → ℝ}
    (ha : SubtourFeasible a) (u v : V) :
    shoreLift x S a u v = shoreLift x S a v u := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [shoreLift_inside x S a hu hv, shoreLift_inside x S a hv hu]
    exact ha.symm _ _
  · rw [shoreLift_outside x S a (.inr hv), shoreLift_outside x S a (.inl hv)]
    exact hx.symm u v
  · rw [shoreLift_outside x S a (.inl hu), shoreLift_outside x S a (.inr hu)]
    exact hx.symm u v
  · rw [shoreLift_outside x S a (.inl hu), shoreLift_outside x S a (.inl hv)]
    exact hx.symm u v

private def shoreEmbedding {S T : Finset V} (hTS : T ⊆ S) : ↥T ↪ Option ↥S where
  toFun v := some ⟨v.1, hTS v.2⟩
  inj' := by
    intro p q h
    simp only [Option.some.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext h

private theorem shoreLift_cut_inside {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S : Finset V} {a : Option ↥S → Option ↥S → ℝ}
    (ha : SubtourFeasible a)
    (hroot : ∀ j, a none j = shorePoint x S none j)
    (T : Finset V) (hTS : T ⊆ S) :
    cutWeight (shoreLift x S a) T =
      cutWeight a (T.attach.image (shoreEmbedding hTS)) := by
  classical
  rw [cutWeight_eq_two_mul_card_sub (shoreLift_row hx ha hroot),
    cutWeight_eq_two_mul_card_sub ha.row_sum]
  have hcard : (T.attach.image (shoreEmbedding hTS)).card = T.card := by
    rw [card_image_of_injective _ (shoreEmbedding hTS).injective, card_attach]
  rw [hcard]
  congr 1
  unfold crossWeight
  simp_rw [sum_image (fun p _ q _ h => (shoreEmbedding hTS).injective h)]
  rw [sum_subtype T (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro u _
  rw [sum_subtype T (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro v _
  exact shoreLift_inside x S a (hTS u.property) (hTS v.property)

private theorem shoreLift_cut_outside {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S : Finset V} {a : Option ↥S → Option ↥S → ℝ}
    (ha : SubtourFeasible a)
    (hroot : ∀ j, a none j = shorePoint x S none j)
    (T : Finset V) (hTS : T ⊆ Sᶜ) :
    cutWeight (shoreLift x S a) T = cutWeight x T := by
  rw [cutWeight_eq_two_mul_card_sub (shoreLift_row hx ha hroot),
    cutWeight_eq_two_mul_card_sub hx.row_sum]
  congr 1
  unfold crossWeight
  exact sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
    shoreLift_outside x S a (.inl (mem_compl.mp (hTS hu)))

private theorem shoreLift_feasible {x : V → V → ℝ} (hx : SubtourFeasible x)
    {S : Finset V} (hSne : S.Nonempty)
    {a : Option ↥S → Option ↥S → ℝ} (ha : SubtourFeasible a)
    (hroot : ∀ j, a none j = shorePoint x S none j) :
    SubtourFeasible (shoreLift x S a) := by
  classical
  have hrow := shoreLift_row hx ha hroot
  have hScut : cutWeight (shoreLift x S a) S = 2 := by
    have hcut := shoreLift_cut_inside hx ha hroot S Subset.rfl
    rw [hcut]
    have heq :
        S.attach.image (shoreEmbedding (S := S) (T := S) Subset.rfl) = univ.erase none := by
      ext z
      cases z with
      | none => simp [shoreEmbedding]
      | some v => simp [shoreEmbedding]
    rw [heq, ← cutWeight_compl ha.symm]
    simpa using ha.degree_two none
  refine TightChain.subtourFeasible_of_tight_shore
    (shoreLift_symm hx ha)
    (fun v => by
      by_cases hv : v ∈ S
      · rw [shoreLift_inside x S a hv hv]
        exact ha.diag_zero _
      · rw [shoreLift_outside x S a (.inl hv)]
        exact hx.diag_zero v)
    (fun u v => by
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · rw [shoreLift_inside x S a hu hv]
        exact ha.nonneg _ _
      · rw [shoreLift_outside x S a (.inr hv)]
        exact hx.nonneg u v
      · rw [shoreLift_outside x S a (.inl hu)]
        exact hx.nonneg u v
      · rw [shoreLift_outside x S a (.inl hu)]
        exact hx.nonneg u v)
    hrow hScut ?_ ?_
  · intro T hTS hT
    rw [shoreLift_cut_inside hx ha hroot T hTS]
    apply ha.subtour
    · simpa using hT
    · intro h
      have : none ∈
          T.attach.image (shoreEmbedding hTS) := h.symm ▸ mem_univ none
      simp [shoreEmbedding] at this
  · intro T hTS hT
    rw [shoreLift_cut_outside hx ha hroot T hTS]
    apply hx.subtour T hT
    intro h
    obtain ⟨s, hs⟩ := hSne
    have hsT : s ∈ T := h.symm ▸ mem_univ s
    exact (mem_compl.mp (hTS hsT)) hs

/-- A rooted atomic midpoint lifts through a minimal tight shore. -/
theorem midpoint_of_minimal_tight_shore
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hhalf : ∀ i j, x i j = 0 ∨ x i j = 1 / 2 ∨ x i j = 1)
    {S : Finset V} (hcard : 2 ≤ S.card) (hScne : Sᶜ.Nonempty)
    (ht : cutWeight x S = 2)
    (hmin : ∀ U : Finset V, U ⊂ S → 2 ≤ U.card → cutWeight x U ≠ 2)
    (hnoUnit : ∀ i ∈ S, ∀ j ∈ S, x i j ≠ 1) :
    ∃ a b : V → V → ℝ,
      SubtourFeasible a ∧ SubtourFeasible b ∧
      (∀ i j, a i j = 0 ∨ a i j = 1 / 2 ∨ a i j = 1) ∧
      (∀ i j, b i j = 0 ∨ b i j = 1 / 2 ∨ b i j = 1) ∧
      (∀ i j, a i j + b i j = 2 * x i j) ∧
      (∀ i j, i ∉ S ∨ j ∉ S → a i j = x i j ∧ b i j = x i j) ∧ a ≠ b := by
  classical
  have hcard3 := three_le_card_of_no_internal_unit hx hcard ht hnoUnit
  have hSne : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hcard3)
  let y := shorePoint x S
  have hy : SubtourFeasible y := shorePoint_feasible hx hScne ht
  have hyhalf : ∀ i j, y i j = 0 ∨ y i j = 1 / 2 :=
    shorePoint_half_edges hx hhalf hcard3 hScne ht hmin hnoUnit
  have hycuts : ∀ A : Finset (Option ↥S), 2 ≤ A.card → 2 ≤ Aᶜ.card →
      3 ≤ cutWeight y A := shorePoint_atomic_cuts hx hhalf hmin
  obtain ⟨qa, qb, hqa, hqb, hqaHalf, hqbHalf, hmean, hrootA, hne⟩ :=
    CycleMidpoint.rooted_midpoint (Option ↥S) y none hy hyhalf hycuts
  have hrootB (j) : qb none j = y none j := by
    have hm := hmean none j
    rw [hrootA j] at hm
    linarith
  let a := shoreLift x S qa
  let b := shoreLift x S qb
  have ha : SubtourFeasible a := shoreLift_feasible hx hSne hqa hrootA
  have hb : SubtourFeasible b := shoreLift_feasible hx hSne hqb hrootB
  have haHalf (i j : V) : a i j = 0 ∨ a i j = 1 / 2 ∨ a i j = 1 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa [a, shoreLift_inside x S qa hi hj] using hqaHalf (some ⟨i, hi⟩) (some ⟨j, hj⟩)
    · rw [show a i j = x i j by exact shoreLift_outside x S qa (.inr hj)]
      exact hhalf i j
    · rw [show a i j = x i j by exact shoreLift_outside x S qa (.inl hi)]
      exact hhalf i j
    · rw [show a i j = x i j by exact shoreLift_outside x S qa (.inl hi)]
      exact hhalf i j
  have hbHalf (i j : V) : b i j = 0 ∨ b i j = 1 / 2 ∨ b i j = 1 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa [b, shoreLift_inside x S qb hi hj] using hqbHalf (some ⟨i, hi⟩) (some ⟨j, hj⟩)
    · rw [show b i j = x i j by exact shoreLift_outside x S qb (.inr hj)]
      exact hhalf i j
    · rw [show b i j = x i j by exact shoreLift_outside x S qb (.inl hi)]
      exact hhalf i j
    · rw [show b i j = x i j by exact shoreLift_outside x S qb (.inl hi)]
      exact hhalf i j
  have hmeanLift (i j : V) : a i j + b i j = 2 * x i j := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · by_cases hij : i = j
      · subst j
        rw [ha.diag_zero, hb.diag_zero, hx.diag_zero]
        norm_num
      · rw [show a i j = qa (some ⟨i, hi⟩) (some ⟨j, hj⟩) from
          shoreLift_inside x S qa hi hj,
          show b i j = qb (some ⟨i, hi⟩) (some ⟨j, hj⟩) from
            shoreLift_inside x S qb hi hj,
          hmean]
        change 2 * shorePoint x S (some ⟨i, hi⟩) (some ⟨j, hj⟩) = 2 * x i j
        rw [shorePoint_some_some x S ⟨i, hi⟩ ⟨j, hj⟩ (by
            intro h
            apply hij
            exact Subtype.ext_iff.mp h)]
    · rw [show a i j = x i j by exact shoreLift_outside x S qa (.inr hj),
        show b i j = x i j by exact shoreLift_outside x S qb (.inr hj)]
      ring
    · rw [show a i j = x i j by exact shoreLift_outside x S qa (.inl hi),
        show b i j = x i j by exact shoreLift_outside x S qb (.inl hi)]
      ring
    · rw [show a i j = x i j by exact shoreLift_outside x S qa (.inl hi),
        show b i j = x i j by exact shoreLift_outside x S qb (.inl hi)]
      ring
  have houtside (i j : V) (h : i ∉ S ∨ j ∉ S) :
      a i j = x i j ∧ b i j = x i j :=
    ⟨shoreLift_outside x S qa h, shoreLift_outside x S qb h⟩
  have hab : a ≠ b := by
    intro hab
    apply hne
    funext i j
    cases i with
    | none =>
      cases j with
      | none => rw [hqa.diag_zero, hqb.diag_zero]
      | some j => rw [hrootA, hrootB]
    | some i =>
      cases j with
      | none => rw [hqa.symm, hqb.symm, hrootA, hrootB]
      | some j =>
        have hlift := congrFun (congrFun hab i.1) j.1
        simpa [a, b, shoreLift, i.property, j.property] using hlift
  exact ⟨a, b, ha, hb, haHalf, hbHalf, hmeanLift, houtside, hab⟩

/-- Split inside a specified tight shore without an internal unit edge. -/
theorem midpoint_of_tight_shore_without_units
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hhalf : ∀ i j, x i j = 0 ∨ x i j = 1 / 2 ∨ x i j = 1)
    {D : Finset V} (hD : 2 ≤ D.card) (hDc : Dᶜ.Nonempty) (hcut : cutWeight x D = 2)
    (hunit : ∀ i ∈ D, ∀ j ∈ D, x i j ≠ 1) :
    ∃ a b : V → V → ℝ,
      SubtourFeasible a ∧ SubtourFeasible b ∧
      (∀ i j, a i j = 0 ∨ a i j = 1 / 2 ∨ a i j = 1) ∧
      (∀ i j, b i j = 0 ∨ b i j = 1 / 2 ∨ b i j = 1) ∧
      (∀ i j, a i j + b i j = 2 * x i j) ∧
      (∀ i j, i ∉ D ∨ j ∉ D → a i j = x i j ∧ b i j = x i j) ∧
      a ≠ b := by
  classical
  let F : Finset (Finset V) := univ.filter fun S =>
    S ⊆ D ∧ 2 ≤ S.card ∧ Sᶜ.Nonempty ∧ cutWeight x S = 2 ∧
      ∀ i ∈ S, ∀ j ∈ S, x i j ≠ 1
  have hF : F.Nonempty := by
    exact ⟨D, mem_filter.mpr ⟨mem_univ _, Subset.refl _, hD, hDc, hcut, hunit⟩⟩
  obtain ⟨S, hSF, hminimal⟩ := exists_min_image F card hF
  obtain ⟨hSD, hSCard, hScne, htS, hnoUnit⟩ := (mem_filter.mp hSF).2
  have hmin : ∀ U : Finset V, U ⊂ S → 2 ≤ U.card → cutWeight x U ≠ 2 := by
    intro U hUS hUCard hUtight
    have hUcne : Uᶜ.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have hUuniv : U = univ := by rw [← compl_compl U, h, compl_empty]
      have hSuniv : S = univ := Finset.eq_univ_of_forall fun v =>
        hUS.subset (hUuniv.symm ▸ mem_univ v)
      exact hUS.ne (hUuniv.trans hSuniv.symm)
    have hUfree : ∀ i ∈ U, ∀ j ∈ U, x i j ≠ 1 := fun i hi j hj =>
      hnoUnit i (hUS.subset hi) j (hUS.subset hj)
    have hUF : U ∈ F := mem_filter.mpr ⟨mem_univ _, hUS.subset.trans hSD,
      hUCard, hUcne, hUtight, hUfree⟩
    exact (not_le_of_gt (card_lt_card hUS)) (hminimal U hUF)
  obtain ⟨a, b, ha, hb, haHalf, hbHalf, hmean, houtside, hne⟩ :=
    midpoint_of_minimal_tight_shore hx hhalf hSCard hScne htS hmin hnoUnit
  refine ⟨a, b, ha, hb, haHalf, hbHalf, hmean, ?_, hne⟩
  intro i j hout
  exact houtside i j (hout.imp (fun h hi => h (hSD hi)) (fun h hj => h (hSD hj)))

#print axioms midpoint_of_minimal_tight_shore
#print axioms midpoint_of_tight_shore_without_units

end
end FractionalCuts
