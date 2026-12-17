import TwistThirds

/-!
# Cuts of complete node blocks

Each split group contributes four edges of weight 24/36.
The other cuts reduce to a test on six groups.
-/

namespace TwistedPrism

open Finset FractionalCuts

private def rawCut (S : Finset (Fin 18)) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, units (node u) (node v)

private def nodeFiber (u : Fin 18) : Finset (Fin 18) :=
  univ.filter fun v => node v = node u

private def groupSet (T : Finset (Fin 6)) : Finset (Fin 18) :=
  univ.filter fun u => group u ∈ T

private theorem split_group_data :
    ∀ u v : Fin 18, group u = group v → node u ≠ node v →
      units (node u) (node v) = 24 ∧
      (nodeFiber u).card = 2 ∧ (nodeFiber v).card = 2 := by
  decide +kernel

private theorem grouped_raw_cut :
    ∀ T : Finset (Fin 6),
      2 ≤ (groupSet T).card → 2 ≤ (groupSet T)ᶜ.card →
        96 ≤ rawCut (groupSet T) := by
  decide +kernel

private theorem cutWeight_eq_raw (S : Finset (Fin 18)) :
    cutWeight point S = (rawCut S : ℝ) / 36 := by
  unfold cutWeight crossWeight point rawCut
  simp only [Nat.cast_sum, Finset.sum_div]

private theorem split_group_raw
    (S : Finset (Fin 18))
    (hnode : ∀ u v, node u = node v → u ∈ S → v ∈ S)
    {u v : Fin 18} (hg : group u = group v) (hu : u ∈ S) (hv : v ∉ S) :
    96 ≤ rawCut S := by
  have hne : node u ≠ node v := by
    intro h
    exact hv (hnode u v h hu)
  have hdata := split_group_data u v hg hne
  have hleft : nodeFiber u ⊆ S := by
    intro w hw
    have hwu : node w = node u := by simpa [nodeFiber] using hw
    exact hnode u w hwu.symm hu
  have hright : nodeFiber v ⊆ Sᶜ := by
    intro w hw
    simp only [mem_compl]
    intro hwS
    apply hv
    exact hnode w v (by simpa [nodeFiber] using hw) hwS
  calc
    96 = ∑ w ∈ nodeFiber u, ∑ z ∈ nodeFiber v, units (node w) (node z) := by
      have hunit : ∀ w ∈ nodeFiber u, ∀ z ∈ nodeFiber v,
          units (node w) (node z) = 24 := by
        intro w hw z hz
        have hwu : node w = node u := by simpa [nodeFiber] using hw
        have hzv : node z = node v := by simpa [nodeFiber] using hz
        rw [hwu, hzv, hdata.1]
      trans ∑ _ ∈ nodeFiber u, ∑ _ ∈ nodeFiber v, 24
      · norm_num [hdata.2.1, hdata.2.2]
      · exact sum_congr rfl fun w hw => sum_congr rfl fun z hz => (hunit w hw z hz).symm
    _ ≤ ∑ w ∈ nodeFiber u, ∑ z ∈ Sᶜ, units (node w) (node z) :=
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum_of_subset hright
    _ ≤ rawCut S := Finset.sum_le_sum_of_subset hleft

theorem blocks (S : Finset (Fin 18))
    (hS : 2 ≤ S.card) (hp : 2 ≤ Sᶜ.card)
    (hnode : ∀ u v, node u = node v → u ∈ S → v ∈ S) :
    8 / 3 ≤ cutWeight point S := by
  have hraw : 96 ≤ rawCut S := by
    by_cases hg : ∀ u v, group u = group v → u ∈ S → v ∈ S
    · let T := S.image group
      have hset : groupSet T = S := by
        ext u
        constructor
        · intro hu
          rcases Finset.mem_image.mp (by simpa [groupSet, T] using hu) with ⟨v, hv, hvg⟩
          exact hg v u hvg hv
        · intro hu
          simp only [groupSet, mem_filter, mem_univ, true_and]
          exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      rw [← hset]
      exact grouped_raw_cut T (by simpa [hset]) (by simpa [hset])
    · push_neg at hg
      rcases hg with ⟨u, v, huv, hu, hv⟩
      exact split_group_raw S hnode huv hu hv
  rw [cutWeight_eq_raw]
  have hrawR : (96 : ℝ) ≤ rawCut S := by exact_mod_cast hraw
  norm_num at ⊢
  linarith

#print axioms blocks

end TwistedPrism
