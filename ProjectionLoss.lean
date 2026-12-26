import SilentPrices

/-!
# The exact worst loss for a fixed projection

A zero sum hides its whole cut metric, even from arbitrary affine maps.
The lightest such cut determines the worst additive loss for the subtour LP.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open FractionalCuts CutObjectives
variable {V I J : Type} [DecidableEq V] {S : Finset V} {d : V → I → 𝔽}
    {L : AddGroupSeminorm (J → 𝔽)} {X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)}

omit [DecidableEq V] in
private theorem zero_side {U : Finset V} (hn : U.Nonempty) (hu : ∑ v ∈ U, d v = 0)
    (h : ∀ i ∈ U, ∀ j ∈ U, ∀ a, L (X i a + X j a) ≤ 0) :
    L (∑ v ∈ U, (X v).linear (d v)) ≤ 0 := by
  obtain ⟨r,hr⟩ := hn
  have he : (∑ v ∈ U, (X v).linear (d v)) =
      ∑ v ∈ U, ((X v).linear (d v) + (X r).linear (d v)) := by
    rw [sum_add_distrib,← map_sum,hu,map_zero,add_zero]
  rw [he]
  refine sum_induction _ (fun z => L z ≤ 0)
    (fun a b ha hb => (map_add_le_add L _ _).trans (add_nonpos ha hb))
    (by simp) (fun v hv => ?_)
  rw [← difference (X v) (d v) 0,← difference (X r) (d v) 0,add_add_add_comm]
  exact (map_add_le_add L _ _).trans (add_nonpos (h v hv r hr _) (h v hv r hr _))

variable [Fintype V] {x c : V → V → ℝ} {b : ℝ}

/-- No length can charge for a cut that has zero demand on each side. -/
theorem silent_zero (hd : ∑ v, d v = 0)
    (ha : S.Nonempty) (hb : Sᶜ.Nonempty) (he : ∑ v ∈ S, d v = 0)
    (h : Short (delta S) L X) : L (∑ v, (X v).linear (d v)) = 0 := by
  rw [← sum_add_sum_compl S] at hd ⊢
  rw [he,zero_add] at hd
  refine le_antisymm ((map_add_le_add L _ _).trans (add_nonpos ?_ ?_)) (apply_nonneg _ _)
  · exact zero_side ha he fun i hi j hj a => by simpa [delta,hi,hj] using h i j a
  · exact zero_side hb hd fun i hi j hj a => by
      simpa [delta,mem_compl.mp hi,mem_compl.mp hj] using h i j a

variable [Fintype I]

/-- A bound on all costs holds if and only if it holds on the silent cut metrics. -/
theorem hamming_loss_iff [Nontrivial V] (r : V) (hx : SubtourFeasible x)
    (hd : ∑ v, d v = 0) (b : ℝ) :
    (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∀ B : ℝ, 0 ≤ B → (∀ y, SubtourFeasible y → B ≤ objective c y) →
      ∃ H : AddGroupSeminorm (Option I × V → 𝔽), Hamming H ∧ Short c H (block I) ∧
        let A := H (∑ v, (block I v).linear (d v))
        b * (B - A) ≤ 2 * (objective c x - A)) ↔
    ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → (∑ v ∈ S, d v) = 0 → b ≤ cutWeight x S := by
  refine ⟨?_,fun hs _ ha hb hc ht _ => hamming_loss r hx hs ha hb hc ht⟩
  intro h S ha hb he
  have hB (y : V → V → ℝ) (hy : SubtourFeasible y) : 2 ≤ objective (delta S) y := by
    rw [objective_delta hy.symm]
    exact hy.subtour S ha fun hu => hb.ne_empty (by rw [hu,compl_univ])
  obtain ⟨H,_,hs,hc⟩ := h _ (delta_symm S) (by simp [delta]) (delta_nonneg S)
    (delta_triangle S) 2 (by norm_num) hB
  dsimp only at hc
  rw [silent_zero hd ha hb he hs,objective_delta hx.symm] at hc
  linarith only [hc]

#print axioms silent_zero
#print axioms hamming_loss_iff

private theorem collision (r : V) (d : V → I → 𝔽) {F : Finset (Finset V)}
    (hf : ∀ A ∈ F, r ∉ A) (h : 2 ^ Fintype.card I < F.card) :
    ∃ A ∈ F, ∃ B ∈ F, (symmDiff A B).Nonempty ∧ r ∉ symmDiff A B ∧
      (∑ v ∈ symmDiff A B, d v) = 0 := by
  classical
  have hc : (univ : Finset (I → 𝔽)).card < F.card := by
    rwa [card_univ,Fintype.card_fun,ZMod.card]
  obtain ⟨A,hA,B,hB,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    hc (fun A _ => mem_univ (∑ v ∈ A, d v))
  refine ⟨A,hA,B,hB,symmDiff_nonempty.mpr hn,?_,?_⟩
  · simp [mem_symmDiff,hf A hA,hf B hB]
  funext i
  simp only [sum_apply,Pi.zero_apply,sum_symmDiff]
  have h' := congrFun he i
  simp only [sum_apply] at h'
  rw [h',CharTwo.add_self_eq_zero]

/-- Exact recovery for every cut metric on the same cities needs at least n−1 bits. -/
theorem exact_dimension (r : V) (hd : ∑ v, d v = 0)
    (h : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      ∃ L : AddGroupSeminorm (Option I × V → 𝔽), Short (delta S) L (block I) ∧
        0 < L (∑ v, (block I v).linear (d v))) :
    Fintype.card V - 1 ≤ Fintype.card I := by
  by_contra! ht
  have hc : 2 ^ Fintype.card I < ((univ.erase r).powerset).card := by
    rw [card_powerset,card_erase_of_mem (mem_univ r),card_univ]
    exact Nat.pow_lt_pow_right (by decide) ht
  obtain ⟨A,_,B,_,hn,hr,he⟩ := collision r d
    (fun _ hA ha => (not_mem_erase _ _) (mem_powerset.mp hA ha)) hc
  obtain ⟨L,hs,hpos⟩ := h _ hn ⟨r,mem_compl.mpr hr⟩
  exact hpos.ne' (silent_zero hd hn ⟨r,mem_compl.mpr hr⟩ he hs)

/-- Any projection with fewer values than t-subsets has a zero shore of weight at most 4t.
Its cut metric gives lower bound two for every subtour point and zero for every short length. -/
theorem projection_lower (r : V) (hx : SubtourFeasible x) (hd : ∑ v, d v = 0) (t : ℕ)
    (ht : 2 ^ Fintype.card I < (Fintype.card V - 1).choose t) :
    ∃ S : Finset V, S.Nonempty ∧ r ∉ S ∧ objective (delta S) x ≤ 4 * t ∧
      (∀ y, SubtourFeasible y → 2 ≤ objective (delta S) y) ∧
      ∀ L : AddGroupSeminorm (Option I × V → 𝔽), Short (delta S) L (block I) →
        L (∑ v, (block I v).linear (d v)) = 0 := by
  have hc : 2 ^ Fintype.card I < ((univ.erase r).powersetCard t).card := by
    rwa [card_powersetCard,card_erase_of_mem (mem_univ r),card_univ]
  obtain ⟨A,hA,B,hB,hn,hr,he⟩ := collision r d
    (fun _ hA ha => (not_mem_erase _ _) ((mem_powersetCard.mp hA).1 ha)) hc
  refine ⟨_,hn,hr,?_,?_,fun _ h => silent_zero hd hn ⟨r,mem_compl.mpr hr⟩ he h⟩
  · have hsub : symmDiff A B ⊆ A ∪ B := by
      intro v hv
      simp only [mem_symmDiff] at hv
      simp only [mem_union]
      tauto
    have hs := (card_le_card hsub).trans (card_union_le A B)
    rw [(mem_powersetCard.mp hA).2,(mem_powersetCard.mp hB).2] at hs
    have hs' : ((symmDiff A B).card : ℝ) ≤ t + (t:ℝ) := by exact_mod_cast hs
    have hm (U : Finset V) : 0 ≤ crossWeight x U U :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => hx.nonneg i j
    rw [objective_delta hx.symm,cutWeight_eq_two_mul_card_sub hx.row_sum]
    linarith only [hs',hm (symmDiff A B)]
  intro y hy
  rw [objective_delta hy.symm]
  exact hy.subtour _ hn fun hu => hr (hu.symm ▸ mem_univ _)

#print axioms exact_dimension
#print axioms projection_lower

end
end RailBridge.Transport
